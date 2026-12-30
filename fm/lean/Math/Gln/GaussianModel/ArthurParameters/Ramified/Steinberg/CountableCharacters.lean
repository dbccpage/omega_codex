import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.CommonLevi

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Steinberg
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
open GaussianFoundations.Ideles (atFin)
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic Cusp
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place Idele)
open KatoIdentity (step unip orb localRep)
open Norms (component_place_ne)
open scoped AdeleRing Pointwise ENNReal
variable {ι ι' n R E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [Field E] [NumberField E] {C : Cartan ι}
  {C' : Cartan ι'} (G : Chevalley C n) (σ : C'.Embedding C) {v u : Place E} (ℓ : Tame v) (ℓ' : Tame u) (χ η : ι → ℂˣ)

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v

def Linked (x y : Idele E) (c d : ℂ) : Prop := ∃ U ∈ 𝓝 1, ∀ (a b : ℤ) γ, x ^ a * y ^ b * GaussianFoundations.Ideles.diag γ ∈ U → ‖c ^ a * d ^ b - 1‖ ≤ 10⁻¹

theorem eq_one_of_near {r : ℂ} (h : ∀ a : ℕ, ‖r ^ a - 1‖ ≤ 2⁻¹) : r = 1 := by
  have this (k : ℕ) : ∀ a : ℕ, ‖r ^ a - 1‖ ≤ (2 / 3) ^ k := by
    induction k with
    | zero => exact fun a => (h a).trans (by norm_num)
    | succ k ih =>
      intro a
      have := norm_sub_le (r ^ (a * 2) - 1) ((r ^ a - 1) ^ 2)
      rw [show r ^ (a * 2) - 1 - (r ^ a - 1) ^ 2 = 2 * (r ^ a - 1) by ring, norm_mul, norm_pow, Complex.norm_two] at this
      rw [pow_succ]
      nlinarith [ih (a * 2), h a, norm_nonneg (r ^ a - 1)]
  simpa [sub_eq_zero] using ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) (this · 1)

theorem countable_linked (x : Idele E) {y : Idele E} (low : height y < 0) (d) : {c | Linked x y c d}.Countable := by
  obtain ⟨Z, cZ, cover⟩ : ∃ Z : Set (Idele E), IsCompact Z ∧ ∀ g : Idele E, ∃ (b : ℤ) (γ : Eˣ), g * y ^ b * GaussianFoundations.Ideles.diag γ ∈ Z := by
    obtain ⟨T, cT, unit⟩ := GaussianFoundations.Ideles.exists_compact («K» := E)
    refine ⟨_, ((isCompact_Icc (a := 0) (b := -height y)).image (continuous_dilate (E := E))).mul cT, fun g => ?_⟩
    obtain ⟨b, m, -⟩ := existsUnique_sub_zsmul_mem_Ico (neg_pos.2 low) (height g) 0
    have : height (y ^ b) = b • height y := by simp only [height, map_zpow, Real.log_zpow, zsmul_eq_mul, mul_div_assoc]
    obtain ⟨γ, h⟩ := unit ((dilate E (height (g * y ^ b)))⁻¹ * (g * y ^ b)) (by rw [inorm_height, height_mul, height_inv, height_dilate, neg_add_cancel]; simp)
    rw [mul_assoc] at h
    exact ⟨b, γ, Set.mem_of_eq_of_mem (mul_inv_cancel_left ..).symm (Set.mul_mem_mul (Set.mem_image_of_mem _ (by simpa [this] using Set.Ico_subset_Icc_self m)) h)⟩
  have : FirstCountableTopology (Idele E) :=
    have := (MulOpposite.opHomeomorph (M := 𝔸[E])).symm.secondCountableTopology
    Units.isEmbedding_embedProduct.firstCountableTopology
  obtain ⟨U, basis⟩ := (𝓝 (1 : Idele E)).exists_antitone_basis
  refine Set.Countable.mono (s₂ := insert 0 (⋃ k, {c | c ≠ 0 ∧ ∀ (a b : ℤ) γ, x ^ a * y ^ b * GaussianFoundations.Ideles.diag γ ∈ U k → ‖c ^ a * d ^ b - 1‖ ≤ 10⁻¹}))
    (fun c ⟨V, m, h⟩ => (eq_or_ne c 0).imp_right fun ne => Set.mem_iUnion.2 ((basis.mem_iff.1 m).imp fun k le => ⟨ne, fun a b γ m => h a b γ (le m)⟩))
    (.insert _ (Set.countable_iUnion fun k => (TopologicalSpace.countable_cover_nhdsWithin (f := fun c => {c}) fun c hc => ?_).elim fun t h => h.2.1.mono (by simpa using h.2.2)))
  choose b γ mem using fun a : ℕ => cover (x ^ a)
  obtain ⟨A, sub⟩ := (cZ.closure_of_subset (Set.range_subset_iff.2 mem)).elim_finite_subcover (fun a => (· / (x ^ a * y ^ b a * GaussianFoundations.Ideles.diag (γ a))) ⁻¹' interior (U k))
    (fun _ => isOpen_interior.preimage (by fun_prop)) fun z m => by
      obtain ⟨_, h, a, rfl⟩ := mem_closure_iff.1 m ((z / ·) ⁻¹' interior (U k)) (isOpen_interior.preimage (by fun_prop)) (by simpa [mem_interior_iff_mem_nhds] using basis.mem k)
      exact Set.mem_iUnion.2 ⟨a, h⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (A.eventually_all.2 fun a _ =>
    (Continuous.tendsto' (f := fun e => ‖(e / c) ^ a - 1‖) (by fun_prop) c 0 (by simp [hc.1])).eventually_le_const (u := 5⁻¹) (by simp))] with e he near
  refine eq_of_div_eq_one (eq_one_of_near fun a => ?_)
  obtain ⟨o, ho, m⟩ := Set.mem_iUnion₂.1 (sub (subset_closure ⟨a, rfl⟩))
  replace m : x ^ (a - o : ℤ) * y ^ (b a - b o) * GaussianFoundations.Ideles.diag (γ a / γ o) ∈ U k := by
    simpa only [Set.mem_preimage, mul_div_mul_comm, _root_.zpow_sub, ← div_eq_mul_inv, zpow_natCast, map_div] using interior_subset m
  have p : ‖(e / c) ^ (a - o : ℤ) - 1‖ ≤ 4⁻¹ := by
    have p := norm_sub_le_of_le (he.2 _ _ _ m) (hc.2 _ _ _ m)
    have q := (norm_sub_norm_le _ _).trans ((norm_sub_rev ..).trans_le (hc.2 _ _ _ m))
    rw [show _ - 1 - _ = ((e / c) ^ (a - o : ℤ) - 1) * (c ^ (a - o : ℤ) * d ^ (b a - b o)) by rw [div_zpow]; field [zpow_ne_zero _ hc.1], norm_mul] at p
    rw [norm_one] at q
    nlinarith
  rw [show (e / c) ^ a - 1 = ((e / c) ^ (a - o : ℤ) - 1) * ((e / c) ^ o - 1) + (((e / c) ^ (a - o : ℤ) - 1) + ((e / c) ^ o - 1)) by
    rw [zpow_natCast_sub_natCast₀ (div_ne_zero he.1 hc.1)]; field [div_ne_zero he.1 hc.1]]
  exact (norm_add_le_of_le (norm_mul_le_of_le p (near o ho)) (norm_add_le_of_le p (near o ho))).trans (by norm_num)

theorem exists_gap {X : Type} [MeasurableSpace X] {m : Measure X} {Y} (mY : MeasurableSet Y) {f b : ℕ → X → ℝ≥0∞} (bounded : ∃ c ≠ ⊤, ∀ k, ∫⁻ x, b k x ^ 2 ∂m ≤ c)
    (mass : ¬Tendsto (fun k => ∫⁻ x in Y, f k x ^ 2 ∂m) atTop (𝓝 0)) : ∃ ε > 0, ∀ e, TendstoZeroL2 m e → ¬∀ᶠ k in atTop, ∀ x ∈ Y, f k x ≤ e k x + ε * b k x := by
  by_contra! no
  refine mass (ENNReal.tendsto_nhds_zero.2 fun δ pos => ?_)
  obtain ⟨c, fin, le⟩ := bounded
  obtain ⟨ε, p, small⟩ := ENNReal.exists_nnreal_pos_mul_lt fin (ENNReal.half_pos pos.ne').ne'
  obtain ⟨e, fades, h⟩ := no (NNReal.sqrt ε / 2) (by simp [p.ne'])
  obtain ⟨g, above, mg, lim⟩ := fades.mul (c := 2) (by simp)
  filter_upwards [h, lim.eventually_le_const (ENNReal.half_pos pos.ne')] with k h low
  refine ((setLIntegral_mono' (g := fun x => g k x ^ 2 + ε * b k x ^ 2) mY fun x m => ?_).trans (setLIntegral_le_lintegral _ _)).trans ?_
  · grw [h x m]
    obtain l | l := le_total (e k x) (NNReal.sqrt ε / 2 * b k x)
    · grw [l]; rw [← add_mul, ENNReal.add_halves, mul_pow, ← ENNReal.coe_pow]; simp
    · exact le_add_right (pow_le_pow_left' (le_trans ((add_le_add_right l _).trans (two_mul _).ge) (above k x)) 2)
  rw [lintegral_add_left ((mg k).pow_const 2), lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  grw [low, le, small, δ.add_halves]

def centre : Rˣ →* G.points R := (toral G).comp (MonoidHom.pi fun i => zpowGroupHom (face σ i))

def slope : ℂ := char (face σ) χ / scale ℓ (face σ)

theorem coe_centre (t : Rˣ) : (centre G σ t).1 = G.cochar (face σ) t := (cochar_eq ..).symm

theorem map_centre {S : Type} [CommRing S] (f : R →+* S) (t) : G.mapPoints f (centre G σ t) = centre G σ (Units.map f t) := by simp [centre, map_toral]; rfl

theorem centre_atFin (t) : centre G σ (atFin v t) = G.place v (centre G σ t) := Norms.ext_at v
  (((map_centre ..).trans ((congrArg _ (Units.ext (InfiniteAdeleRing.ringEquiv_mixedSpace E).map_one)).trans (map_one _))).trans (Norms.toReal_place ..).symm)
  (((map_centre ..).trans (congrArg _ (GaussianFoundations.Ideles.fin_self t))).trans (component_place ..).symm) fun _ ne =>
    ((map_centre ..).trans ((congrArg _ (GaussianFoundations.Ideles.fin_ne ne t)).trans (map_one _))).trans (component_place_ne G v ne _).symm

variable {G σ ℓ ℓ' χ η} {Ψ : ℕ → Horn E G σ → ℂ} {b : ℕ → Horn E G σ → ℝ≥0∞}

theorem Mild.comm (M : Mild G σ Ψ b) {p} (m : p ∈ par 𝔸[E] G (face σ)) (t : Idele E) (k g) : Ψ k ↑(g * centre G σ t * p) = Ψ k ↑(g * p * centre G σ t) := by
  have c : centre G σ t ∈ par _ G (face σ) := toral_mem ..
  have mul {p q} (a : p ∈ par 𝔸[E] G (face σ)) (b : q ∈ par _ G (face σ)) : block G σ (p * q).1.1 = _ := block_mul ((mem_par ..).1 a) ((mem_par ..).1 b)
  rw [← M.inv k (g * p * _) _ (toLevi_eq_one (ρ := ⟨_, commutator_mem (inv_mem c) (inv_mem m)⟩) |>.1 (Subtype.ext (Units.ext ?_)))]
  · simp [mul_assoc]
  have : block G σ (centre G σ t * p).1.1 = block G σ (p * centre G σ t).1.1 := Matrix.ext fun a b => by
    simp +contextual [block_apply, coe_centre, cochar, sub_eq_zero, mul_comm]
  change block G σ (_ * _ * (centre G σ t)⁻¹⁻¹ * p⁻¹⁻¹).1.1 = 1
  rw [inv_inv, inv_inv, mul_assoc, ← _root_.mul_inv_rev, mul (inv_mem (mul_mem m c)) (mul_mem c m), this, ← mul (inv_mem (mul_mem m c)) (mul_mem m c), inv_mul_cancel]
  exact block_one

theorem Mild.right (M : Mild G σ Ψ b) {g} (m : G.component v g ∈ par K G (face σ)) (t k x) :
    Ψ k ↑(x * G.place v (centre G σ t) * g) = Ψ k ↑(x * g * G.place v (centre G σ t)) := by
  have p : G.place v (G.component v g) ∈ par _ G (face σ) := (mem_par ..).2 fun a b lt => by
    have := (mem_par ..).1 m a b lt
    have : a ≠ b := by rintro rfl; simp at lt
    simp_all [coe_place, matrixAt_apply]
  have := M.comm p (atFin v t) k (x * (g * (G.place v (G.component v g))⁻¹))
  rw [centre_atFin, mul_assoc x, G.commute_place v (g := g * (G.place v (G.component v g))⁻¹) (by simp)] at this
  simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using this

theorem Sliced.central (h : Sliced G σ u ℓ χ Ψ) (M : Mild G σ Ψ b) (a : ℤ) : ∃ e, TendstoZeroL2 (horn E G σ) e ∧ ∀ k g, G.component v g ∈ par K G (face σ) → ↑g ∈ parabolicProductLocus G σ u →
    ∀ j ∈ first G v, ‖Ψ k ↑(G.place v (centre G σ (ℓ.ϖ ^ a))⁻¹ * g) - slope σ ℓ χ ^ a * Ψ k g‖ₑ ≤ e k ↑(G.place v j * g) := by
  obtain ⟨O, x, ne, e, fades, le⟩ := h.rel (a • face σ) fun j => by rw [dotProduct_smul, face_zero, smul_zero]
  refine ⟨_, fades.mul (enorm_ne_top (x := (O.card : ℂ)⁻¹)), fun k g p q j m => le_trans (le_of_eq ?_) (mul_le_mul_right (le k g p q j m) _)⟩
  have this (x : unip G v C.reg) : Ψ k ↑((G.place v (x * step G ℓ (a • face σ)))⁻¹ * g) = Ψ k ↑(G.place v (centre G σ (ℓ.ϖ ^ a))⁻¹ * g) := by
    let ρ : horo K G σ := ⟨x, mem_horo_of_U x.2.1⟩
    have r : (ofLevi G σ (toLevi K G σ ρ)).1 * x.1⁻¹ ∈ rad K G (face σ) := toLevi_eq_one (ρ := ofLevi G σ (toLevi K G σ ρ) * ρ⁻¹) |>.1 (by simp)
    have c : Commute (centre G σ (ℓ.ϖ ^ a)) (ofLevi G σ (toLevi K G σ ρ)).1 := Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_centre]; exact levi_commute (face_zero σ) (toLevi K G σ ρ).2 _)
    rw [← h.levi (KatoIdentity.radical_le _ ℓ (toLevi_mem_radical G σ (u := ρ) x.2)), ← M.inv k (_ * g) _ (place_mem_rad G (conj_mem_rad G (inv_mem p) r)), mul_assoc _ g, mul_place,
      show step G ℓ (a • face σ) = centre G σ (ℓ.ϖ ^ a) from congrArg (toral G) (funext fun _ => _root_.zpow_mul ..)]
    simp only [mul_assoc, inv_inv, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    simp only [← map_inv, ← mul_assoc, ← map_mul (G.place v), _root_.mul_inv_rev]
    rw [map_inv, c.inv_left.eq]
  have e : scale ℓ (a • face σ) = scale ℓ (face σ) ^ a := by simp [scale, ← Finset.mul_sum, ← _root_.zpow_mul']
  rw [← enorm_mul, show char (a • face σ) χ = char (face σ) χ ^ a from map_zsmul (charHom χ) _ _]
  simp only [this, e, Finset.sum_const, nsmul_eq_mul, mul_assoc, ← mul_sub, inv_mul_cancel_left₀ ne, slope, div_zpow, Units.val_zpow_eq_zpow_val]

theorem Mild.linked (M : Mild G σ Ψ b) (p : Sliced G σ u ℓ χ Ψ) (q : Sliced G σ v ℓ' η Ψ) (ne : v ≠ u)
    (mass : ¬Tendsto (fun k => ∫⁻ x in parabolicProductLocus G σ v ∩ parabolicProductLocus G σ u, ‖Ψ k x‖ₑ ^ 2 ∂horn E G σ) atTop (𝓝 0)) : Linked (atFin v ℓ.ϖ) (atFin u ℓ'.ϖ) (slope σ ℓ χ) (slope σ ℓ' η) := by
  obtain ⟨ε, pos, gap⟩ := exists_gap (commonLevi_measurableSet_slab.inter commonLevi_measurableSet_slab) M.bounded mass
  obtain ⟨V, hV, late, hl, smooth⟩ := eventually_prod_iff.1 (M.smooth (10⁻¹ * ε) (by simpa))
  have cont : Continuous fun t : Idele E => centre G σ t⁻¹ := Continuous.comp (g := toral G) (G.isClosedEmbedding_points.continuous_iff.2 (continuous_torus G))
    (continuous_pi fun i => continuous_inv.zpow (face σ i))
  refine ⟨_, cont.tendsto' 1 1 (by simp) (eventually_conj (isCompact_maximalCompact₂ G) hV), fun a a' γ near => not_lt.1 fun far => ?_⟩
  obtain ⟨⟨e, fades, le⟩, e', fades', le'⟩ := And.intro (p.central M a) (q.central M a')
  have eq : centre G σ (atFin v ℓ.ϖ ^ a * atFin u ℓ'.ϖ ^ a')⁻¹ = G.place v (centre G σ (ℓ.ϖ ^ a))⁻¹ * G.place u (centre G σ (ℓ'.ϖ ^ a'))⁻¹ := by
    simp only [mul_inv, map_mul, map_inv, map_zpow, centre_atFin]
  have right {g} (p : G.component v g ∈ par K G (face σ)) (q : G.component u g ∈ par _ G (face σ)) (k) :
      Ψ k ↑(g * centre G σ (atFin v ℓ.ϖ ^ a * atFin u ℓ'.ϖ ^ a')⁻¹) = Ψ k ↑(G.place v (centre G σ (ℓ.ϖ ^ a))⁻¹ * (G.place u (centre G σ (ℓ'.ϖ ^ a'))⁻¹ * g)) := by
    rw [eq, commute_places G ne, ← map_inv, ← map_inv, ← mul_assoc _ _ g, M.right q]
    simpa only [one_mul, mul_assoc] using (M.right (v := v) (g := g * G.place u (centre G σ (ℓ'.ϖ ^ a')⁻¹)) (by rwa [map_mul, component_place_ne G u ne, mul_one]) _ k 1).symm
  have mem : (centre G σ (ℓ'.ϖ ^ a'))⁻¹ ∈ par _ G (face σ) := inv_mem (toral_mem ..)
  generalize (centre G σ (ℓ.ϖ ^ a))⁻¹ = s, (centre G σ (ℓ'.ϖ ^ a'))⁻¹ = s', slope σ ℓ χ ^ a = c, slope σ ℓ' η ^ a' = c', atFin v ℓ.ϖ ^ a * atFin u ℓ'.ϖ ^ a' = t at *
  obtain ⟨A, cover⟩ := (isCompact_first G u).elim_finite_subcover (fun y => (s' * y * · * s'⁻¹) ⁻¹' first G u)
    (fun y => (isOpen_first G u).preimage ((continuous_const_mul (s' * y)).mul_const s'⁻¹))
    fun j _ => Set.mem_iUnion.2 ⟨j⁻¹, by simp⟩
  refine gap _ (((TendstoZeroL2.sum (s := A) fun y _ => fades.smul (G.place u (s' * y))).add (fades'.mul (enorm_ne_top (x := c)))).mul (c := 10) (by simp))
    (hl.mono fun k hk => QuotientGroup.forall_mk.2 fun g m => ?_)
  have small : ‖Ψ k ↑(g * centre G σ t⁻¹) - Ψ k g‖ₑ ≤ 10⁻¹ * ε * b k g := by
    obtain ⟨z, hz, y, r, hr, rfl⟩ := exists_iwasawa G g
    refine le_of_eq_of_le (congrArg (‖· - _‖ₑ) ?_) (smooth (near z hz) hk _)
    have := M.comm (mul_mem (toral_mem _ _ y) (horo_le G σ (mem_horo_of_U (u := r) hr))) (t * GaussianFoundations.Ideles.diag γ)⁻¹ k z
    have rat : centre G σ (GaussianFoundations.Ideles.diag γ)⁻¹ ∈ rationalParabolic E G σ := by simpa only [map_zpow, map_inv GaussianFoundations.Ideles.diag] using! toral_mem_rationalParabolic G σ (γ⁻¹ ^ face σ ·)
    rw [← QuotientGroup.mk_mul_of_mem _ rat]
    simpa only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv, map_mul, mul_assoc, inv_mul_cancel_left] using this.symm
  have close : ‖Ψ k ↑(g * centre G σ t⁻¹) - c * c' * Ψ k g‖ₑ ≤ ∑ y ∈ A, e k (G.place u (s' * y) • ↑g) + ‖c‖ₑ * e' k g := by
    obtain ⟨⟨j, hj, r, hr, f⟩, j', hj', r', hr', f'⟩ := And.intro (mem_parabolicProductLocus.1 m.1) (mem_parabolicProductLocus.1 m.2)
    obtain ⟨g, rfl⟩ : ∃ h, G.place v j * (G.place u j' * h) = g := (mul_left_surjective _).comp (mul_left_surjective _) g
    obtain ⟨rfl, rfl⟩ : r = G.component v g ∧ r' = G.component u g := by simpa [component_place_ne, ne, ne.symm] using And.intro f f'
    obtain ⟨y, hy, d⟩ := Set.mem_iUnion₂.1 (cover hj')
    have swap (x y g) := ((commute_places G ne x y).left_comm g).symm
    have a := le k (G.place u (s' * y * j' * s'⁻¹) * (G.place u s' * g)) (by simpa [component_place_ne, ne])
      (mem_parabolicProductLocus.2 ⟨_, d, _, mul_mem mem hr', by simp⟩) j hj
    rw [← swap s, q.level d, q.level d] at a
    rw [mul_assoc, mul_assoc, p.level hj, p.level hj, q.level hj', q.level hj', right hr hr', ← sub_add_sub_cancel _ (c * Ψ k ↑(G.place u s' * g)), mul_assoc, ← mul_sub]
    refine (enorm_add_le _ _).trans (add_le_add (a.trans (.trans (le_of_eq ?_) (Finset.single_le_sum_of_canonicallyOrdered hy))) ((enorm_mul _ _).trans_le (mul_le_mul_right ?_ _)))
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul, swap]; simp [mul_assoc]
    simpa only [swap, p.level hj] using le' k (G.place v j * g) (by simpa [component_place_ne, ne.symm]) (mem_parabolicProductLocus.2 ⟨j, hj, _, hr, by simp⟩) j' hj'
  have : 10⁻¹ * ‖Ψ k g‖ₑ ≤ _ := le_trans (by
    rw [sub_sub_sub_cancel_left, ← one_sub_mul, enorm_mul, enorm_sub_rev, ← ofReal_norm (_ - 1)]
    exact mul_le_mul_left (by simpa [ENNReal.ofReal_inv_of_pos] using ENNReal.ofReal_le_ofReal far.le) _) (enorm_sub_le.trans (add_le_add close small))
  rwa [ENNReal.inv_mul_le_iff (by simp) (by simp), mul_add, mul_assoc 10⁻¹, ENNReal.mul_inv_cancel_left (by simp) (by simp)] at this

variable (ℓ) in
theorem height_neg : height (atFin v ℓ.ϖ) < 0 := by
  have : GaussianFoundations.Ideles.inorm (atFin v ℓ.ϖ) = ‖ℓ.ϖ.1‖ := by
    change _ * ∏ᶠ u, ‖(GaussianFoundations.Ideles.fin u (atFin v ℓ.ϖ)).1‖ = _
    rw [finprod_eq_single _ v fun u ne => by simp [GaussianFoundations.Ideles.fin_ne ne], GaussianFoundations.Ideles.fin_self]
    simp [GaussianFoundations.Ideles.inf_atFin]
  exact div_neg_of_neg_of_pos (this ▸ Real.log_neg (by simp) (Valued.toNormedField.norm_lt_one_iff.2 (ℓ.val.trans_lt (WithZero.exp_lt_exp (b := 0) |>.2 (by simp [ℓ.pos])))))
    (Nat.cast_pos.2 Module.finrank_pos)

variable (C ℓ) in
theorem countable_extensions (i) {A : Set ({j // j ≠ i} → ℂˣ)} {B : Set ℂ} (a : A.Countable) (b : B.Countable) :
    {χ : ι → ℂˣ | (χ ·.1) ∈ A ∧ slope (node C i) ℓ χ ∈ B}.Countable := by
  have nonneg := nonneg_of_dominant (face_dominant (node C i))
  obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (nonneg i)
  have pos : 0 < k := Nat.pos_of_ne_zero fun z => (face_pos C i).not_ge (Finset.sum_nonpos fun j _ =>
    (eq_or_ne i j).elim (fun f => by simp [← f, e, z]) fun ne => mul_nonpos_of_nonpos_of_nonneg (C.finite.offDiag_nonpos i j ne) (nonneg j))
  refine Set.MapsTo.countable_of_injOn (f := fun χ : ι → ℂˣ => (fun j : {j // j ≠ i} => χ j, (χ i).1)) (fun χ m => ?_) (fun χ _ η _ h => funext fun j => ?_)
    (a.biUnion fun x _ => b.biUnion fun c _ => (Polynomial.nthRoots k (c * scale ℓ (face (node C i)) / (∏ j, x j ^ face (node C i) j).1)).finite_toSet.countable.image (x, ·))
  · refine Set.mem_biUnion m.1 (Set.mem_biUnion m.2 ⟨_, (Polynomial.mem_nthRoots pos).2 (eq_div_of_mul_eq (Units.ne_zero _) ?_), rfl⟩)
    rw [slope, div_mul_cancel₀ _ (scale_ne _ _), char, MonoidHom.mk'_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i, e]; simp
  obtain rfl | ne := eq_or_ne j i
  exacts [Units.ext congr($(h).2), congr($(h).1 ⟨j, ne⟩)]

variable (G ℓ ℓ' η) in
theorem countable_joint (ne : v ≠ u) : {χ | ∃ φ, Joint G ℓ ℓ' χ η φ}.Countable := by
  induction e : Fintype.card ι using Nat.strong_induction_on generalizing ι with | _ r ih
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  refine ((countable_characters G ℓ (localRep G v)).union (Set.countable_iUnion fun i => Set.countable_iUnion fun w : C.Weyl × C.Weyl =>
    (countable_extensions C ℓ i (ih _ (e ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (by simp)) (omitNode G i) (turn η w.2 ·) rfl)
      (countable_linked (atFin v ℓ.ϖ) (height_neg ℓ') (slope (node C i) ℓ' (turn η w.2)))).preimage (f := (turn · w.1)) fun χ χ' h => funext fun j => ?_)).mono fun χ ⟨φ, h⟩ => ?_
  · simpa [Cusp.char_turn] using congr(char (w.1⁻¹.co (Pi.single j 1)) $h)
  refine (em' (IsNull φ)).imp (fun no => (exists_exact h.2.1.1 no).imp fun x k => ⟨k.1, fun μ p => k.2 _ _ (h.2.1.2 μ p)⟩) fun null => ?_
  obtain ⟨i, W, W', same, inv, no⟩ := h.exists_constant null ne
  obtain ⟨w, w', Ψ, b, M, p, q, mass⟩ := exists_not_tendsto_lintegral_parabolicProductLocus_inter W W' same inv no ne
  exact Set.mem_iUnion₂.2 ⟨i, (w, w'), M.joint p q ne mass, M.linked p q ne mass⟩

end ArthurParameters.Change.Steinberg
