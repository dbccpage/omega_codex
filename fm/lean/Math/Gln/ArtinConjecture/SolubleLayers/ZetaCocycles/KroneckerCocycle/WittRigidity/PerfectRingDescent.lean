import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.GaloisRationality
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.FourierTrigonometricPolynomials
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Tower.UniformLimits
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.WittRigidity
open Good CMTypeData.TowerAvatar
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]
local notation "𝐋" => stdLat (CMTypeData.Φ X) n

theorem norm_le_of_eq_of_le {x y : ℂ_[p]} {r : ℝ} (h : ‖y‖ ≤ r) (e : x = y) : ‖x‖ ≤ r := e ▸ h

theorem norm_int {E : Type} [NormedField E] [IsUltrametricDist E] (σ : k →+* E) (a : 𝓞 k) : ‖σ a‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := E))).mem_of_integral (a.2.map σ.toIntAlgHom).tower_top

theorem tendsto_smul_approxFilter (a : k) (x : n → Af k) : Tendsto (a • ·) (fl X x) (fl X (algebraMap k (Af k) a • x)) :=
  tendsto_approxFilter_of_continuous (continuous_const_smul (algebraMap k (Af k) a)) (fun y => funext fun i => by
    show X.b⁻¹.val * algebraMap k _ (a * y i) = algebraMap k (Af k) a * (X.b⁻¹.val * algebraMap k _ (y i))
    rw [map_mul, mul_left_comm]) x

variable (n) in
theorem exists_levelProj (m : ℕ) : ∃ π : (n → Af k) →+ Tor k n, ∀ x, ∀ᶠ y in fl X x, cl ((m : k)⁻¹ • y) = π x := by
  have h (x : n → Af k) : ∃ q, ∀ᶠ y in fl X x, cl y = q :=
    let ⟨y, h⟩ := (cauchy X.isLevel_std.tors x).exists
    ⟨cl y, h.mono fun _ h => by rwa [emb_mem, map_sub, sub_eq_zero] at h⟩
  choose π h using fun x => (h _).imp fun _ h => (tendsto_smul_approxFilter X (m : k)⁻¹ x).eventually h
  refine ⟨.mk' π fun x t => ?_, h⟩
  obtain ⟨y, s, a, b, c⟩ := exists_add_of_frequently_approxFilter (h x) (h t).frequently (h _)
  rw [← a, ← b, ← c, smul_add, map_add]

def pr (m : ℕ) : (n → Af k) →+ Tor k n := (exists_levelProj X n m).choose

theorem levelProj_spec (m : ℕ) (x : n → Af k) : ∀ᶠ y in fl X x, cl ((m : k)⁻¹ • y) = pr X m x := (exists_levelProj X n m).choose_spec x

theorem isLocallyConstant_levelProj (m : ℕ) : IsLocallyConstant (pr X (n := n) m) := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
  (near (levelProj_spec X m x)).mono fun x' h => let ⟨_, a, b⟩ := (h.and (levelProj_spec X m x')).exists; b.symm.trans a

variable {m m' j : ℕ} {U : Set (n → Af k)} {F : (n → Af k) → ℂ_[p]} {x : n → Af k}

theorem levelProj_surjective (h : m ≠ 0) : Function.Surjective (pr X (n := n) m) := fun q =>
  ⟨X.co ((m : k) • rep q), by rw [← at_co (levelProj_spec X m _), inv_smul_smul₀ (by simpa), cl_rep]⟩

theorem rep_nsmul_levelProj_mul (h : m' ≠ 0) (m) (x : n → Af k) : Rep X (m' • pt X (pr X (m * m') x)) (pr X m x) := by
  obtain ⟨y, a, b⟩ := ((levelProj_spec X (m * m') x).and (levelProj_spec X m x)).exists
  convert (rep_pt X (pr X (m * m') x)).nsmul m' using 1
  rw [← a, ← b, ← map_nsmul, ← smul_assoc]; simp [h]

theorem eventually_exists_rep_levelProj (h : m ≠ 0) (x : n → Af k) : ∀ᶠ y in fl X x, ∃ z, Rep X z (pr X m x) ∧ m • z = emb X.Φ y :=
  (levelProj_spec X m x).mono fun y e => ⟨_, ⟨_, rfl, e⟩, by rw [← map_nsmul, ← smul_assoc]; simp [h]⟩

theorem val_alg (a : k) (w : Pl k) : Valued.v (algebraMap k (Af k) a w) = w.valuation k a :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w a

variable (n) in
theorem exists_filter (S : Set (Pl k)) (m : ℕ) : ∃ l : Filter (𝓞 k), l.NeBot ∧ (∀ w ∈ S, ∀ᶠ a in l, a ∉ w.asIdeal) ∧
    ∀ x : n → Af k, x ∈ zeroAt S → ∀ᶠ a in l, a • pr X m x = 0 := by
  classical
  have ie (w) : idem S w = if w ∈ S then 1 else 0 := rfl
  have nb {c : k} (h : c ≠ 0) : ∀ᶠ y : Af k in 𝓝 (idem S), ∀ w, Valued.v (y w - idem S w) ≤ w.valuation k c :=
    mem_of_superset (((isClopen_box .univ (fun _ : Unit => idem S) h).2.preimage (f := fun y _ => y) (by fun_prop)).mem_nhds
      fun _ _ _ => by simp) fun _ h w => h () w trivial
  refine ⟨(𝓝 (idem S)).comap fun a : 𝓞 k => algebraMap k (Af k) a, comap_neBot fun s hs => ?_, fun w hw => ?_, fun x hx => ?_⟩
  · obtain ⟨y, h, l⟩ := denseRange_algebraMap.mem_nhds (inter_mem hs (nb one_ne_zero))
    obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 k) k y fun w => by
      have := Valuation.map_add_le _ (l w) (y := idem S w) (by rw [ie]; split_ifs <;> simp)
      rwa [sub_add_cancel, val_alg, map_one] at this
    exact ⟨a, h⟩
  · obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    filter_upwards [(nb (c := c) (by simpa)).comap _] with a h ha
    have := Valuation.map_sub_lt _ ((val_alg (a : k) w).trans_lt ((w.valuation_lt_one_iff_mem a).2 ha))
      ((h w).trans_lt ((w.valuation_lt_one_iff_mem c).2 hc))
    rw [sub_sub_cancel, ie, if_pos hw] at this; simp at this
  have z : idem S • x = 0 := funext fun i => DFunLike.ext _ _ fun w => show idem S w * x i w = 0 by
    rw [ie]; split_ifs with h; exacts [by rw [hx i w h, mul_zero], zero_mul _]
  filter_upwards [(((isLocallyConstant_levelProj X m).comp_continuous (f := fun y : Af k => y • x) (by fun_prop)).eventually_eq (idem S)).comap _] with a h
  obtain ⟨y, b, c⟩ := ((levelProj_spec X m x).and ((tendsto_smul_approxFilter X (a : k) x).eventually (levelProj_spec X m _))).exists
  rw [Function.comp, Function.comp, z, map_zero, ← c, smul_comm] at h
  rw [← b, ← map_smul]; exact h

theorem levelProj_mem_off_of_mem_zeroAt {S} (h : x ∈ zeroAt S) (m) : pr X m x ∈ Off n S := fun w hw =>
  let ⟨_, _, a, b⟩ := exists_filter X n S m; ((a w hw).and (b x h)).exists

structure Mult {A : Type} [AddCommGroup A] (h : A →+ n → Af k) : Prop where
  mem : ∀ t, h t ∈ zeroAt (X.connᶜ ∪ X.mixed)
  fin : ∀ m, (Set.range fun t => pr X m (h t)).Finite

def HasWittExpansion (U : Set (n → Af k)) (ϖ : ℂ_[p]) (F : (n → Af k) → ℂ_[p]) : Prop :=
  ∀ x ∈ U ∩ zeroAt X.conn, ∀ (A : Type) [AddCommGroup A] (h : A →+ n → Af k), Mult X h → HasWittCoeffsMod ϖ fun t => F (x + h t)

def RegAt (m : ℕ) (U : Set (n → Af k)) (F : (n → Af k) → ℂ_[p]) : Prop :=
  ∃ H, IsPol 𝐋 H ∧ ∃ f ∈ N 𝐋 H, ∃ g ∈ IntegralNormalisedThetaSet 𝐋 H X.ι, ∀ x ∈ U, IsUnitAtTorsionPoint g (pr X m x) ∧ F x = X.ι (rat f g (pr X m x))

variable {X} {H H' : Matrix (n × X.Φ) (n × X.Φ) ℂ} {f g θ : (n × X.Φ → ℂ) → ℂ} {L : Submodule ℤ (n × X.Φ → ℂ)}

theorem Mult.exists_ker {A : Type} [AddCommGroup A] {h : A →+ n → Af k} (M : Mult X h) (m) :
    ∃ a, IsMul X a ∧ ∃ (_ : Fintype (Ker X n a)) (φ : A →+ Ker X n a), ∀ t, pr X m (h t) = φ t := by
  obtain ⟨l, _, l1, l2⟩ := exists_filter X n (X.connᶜ ∪ X.mixed) m
  have : ∀ᶠ a in l, IsMul X a := eventually_all.2 fun σ => eventually_imp_distrib_left.2 fun hσ => by
    obtain ⟨w, hw, -⟩ := existsUnique_induces X.ι σ
    filter_upwards [l1 w ((em' _).imp_right fun c => ⟨c, σ, hσ, hw⟩)] with a ha
    exact le_antisymm (norm_int (X.ι.comp σ) a) (not_lt.1 (mt (hw a).2 ha))
  obtain ⟨a, ha, z⟩ := (this.and (((M.fin m).eventually_all (p := fun q (a : 𝓞 k) => a • q = 0)).2
    (Set.forall_mem_range.2 fun t => l2 _ (M.mem t)))).exists
  exact ⟨a, ha, @Fintype.ofFinite _ (ha.finite n), ((pr X m).comp h).codRestrict _ fun t =>
    ⟨levelProj_mem_off_of_mem_zeroAt X (fun i w hw => M.mem t i w (.inl hw)) m, z _ ⟨t, rfl⟩⟩, fun _ => rfl⟩

theorem tube_iff (hL : tors L = X.M n) (c : Chart X.ι L) (hm : m ≠ 0) (o : IsPol 𝐋 H) (hg : g ∈ N 𝐋 H)
    (e : ∀ z, normalisedValue c.H c.θ (m • z) = g z) : x ∈ X.tube c ↔ IsUnitAtTorsionPoint g (pr X m x) := by
  rw [ev_tube hL, ← eventually_const (f := fl X x) (p := IsUnitAtTorsionPoint g _)]
  refine eventually_congr ((eventually_exists_rep_levelProj X hm x).mono fun y ⟨z, r, h⟩ => ?_)
  rw [IsUnitAtTorsionPoint, ← r.norm o hg, ← e, h]; exact and_iff_right (hL.ge ⟨y, rfl⟩)

theorem down (hL : tors L = X.M n) (c : Chart X.ι L) : ∃ m : ℕ, m ≠ 0 ∧ ∃ H, IsPol 𝐋 H ∧ (fun z => normalisedValue c.H c.θ (m • z)) ∈ IntegralNormalisedThetaSet 𝐋 H X.ι ∧
    ∀ j : ℕ, ∀ θ ∈ theta L (j • c.H), (fun z => normalisedValue (j • c.H) θ (m • z)) ∈ N 𝐋 (j • H) := by
  classical
  obtain ⟨m, hm, h⟩ := X.isLevel_std.lat.exists_nsmul (X.isLevel_std.tors.trans hL.symm)
  obtain ⟨A, hA⟩ : ∃ A : Matrix (n × X.Φ) (n × X.Φ) ℂ, ∀ z, m • z = A *ᵥ z := ⟨m • 1, fun z => by rw [smul_mulVec, one_mulVec]⟩
  refine ⟨m, hm, ?_⟩
  simp only [hA, ← normalizedValue_comp_mulVec] at h ⊢
  let d := c.comap A (fun a b e => nsmul_right_injective hm (by simpa only [hA])) X.isLevel_std.lat h
  refine ⟨_, d.pol, normalizedValue_mem_NI d.int, fun j θ hθ => ?_⟩
  rw [show j • d.H = pullbackHermitianForm A (j • c.H) by rw [pullbackHermitianForm, Matrix.mul_smul, Matrix.smul_mul]; rfl]
  exact ⟨_, comp_mem_theta hθ A h, rfl⟩

theorem tube_eq (h : X.IsTube U) : ∃ m, m ≠ 0 ∧ ∃ H, IsPol 𝐋 H ∧ ∃ θ ∈ IntegralNormalisedThetaSet 𝐋 H X.ι,
    ∀ m' : ℕ, m' ≠ 0 → ∀ x, x ∈ U ↔ IsUnitAtTorsionPoint (fun z => θ (m' • z)) (pr X (m * m') x) := by
  obtain ⟨L, hL, c, rfl⟩ := h
  obtain ⟨m, hm, H, o, h, -⟩ := down hL c
  exact ⟨m, hm, H, o, _, h, fun m' h' x => (tube_iff hL c hm o h.1 fun _ => rfl).trans ((rep_nsmul_levelProj_mul X h' m x).norm o h.1).congr_left.symm⟩

theorem exists_regAt (h : Alg X U F) : ∃ m, m ≠ 0 ∧ RegAt X m U F := by
  obtain ⟨L, hL, c, G, r, s, e⟩ := h
  obtain ⟨m, hm, H, o, hg, h⟩ := down hL c
  obtain ⟨j, θ, hθ, q⟩ := (c.pol.isReg_iff c.int.1).1 r
  have o' : IsPol 𝐋 (j • H + H) := by rw [← succ_nsmul]; exact o.nsmul j.succ_ne_zero
  have f1 := N_mul (h j θ hθ) hg.1
  have g1 := mul_mem_NI (pow_mem_NI hg j) hg
  refine ⟨m, hm, _, o', _, f1, _, g1, fun x hx => ⟨?_, ?_⟩⟩
  · have u := (tube_iff hL c hm o hg.1 fun _ => rfl).1 (s hx)
    rw [IsUnitAtTorsionPoint, ← pow_succ, Pi.pow_apply, map_pow, norm_pow, u, one_pow]
  obtain ⟨y, ⟨t, e'⟩, z, hz, ez⟩ := ((Reg.ev ⟨L, hL, r⟩ hL (s hx)).and (eventually_exists_rep_levelProj X hm x)).exists
  have t := c.tube_subset_gen t
  rw [e x hx, e', ← hz.ratio o' f1 g1.1, q _ t]
  simp only [Pi.mul_apply, Pi.pow_apply, ez, mul_div_mul_right _ _ (mt (normalizedValue_eq_zero_iff_apply (H := c.H)).1 t), ← normalisedValue_pow, normalizedValue_div]

theorem up (hm : m ≠ 0) (o : IsPol 𝐋 H) (hf : f ∈ N 𝐋 H) (hg : g ∈ IntegralNormalisedThetaSet 𝐋 H X.ι)
    (h : ∀ x ∈ U, IsUnitAtTorsionPoint g (pr X m x) ∧ F x = X.ι (rat f g (pr X m x))) : X.IsTube {x | IsUnitAtTorsionPoint g (pr X m x)} ∧ Alg X U F := by
  classical
  obtain ⟨θ₁, h1, rfl⟩ := id hf
  obtain ⟨θ, h0, rfl⟩ := hg.1
  obtain ⟨L, lat, -, hL, dv⟩ := exists_mul o.lat hm
  have hL := hL.trans X.isLevel_std.tors
  obtain ⟨A, inj, hA⟩ : ∃ A : Matrix (n × X.Φ) (n × X.Φ) ℂ, Function.Injective A.mulVec ∧ ∀ z, A *ᵥ (m • z) = z :=
    ⟨(m : ℂ)⁻¹ • 1, fun a b e => by simpa [smul_mulVec, hm] using e, fun z => by
      rw [smul_mulVec, one_mulVec, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by simpa)]⟩
  have into (a) (h : a ∈ L) : A *ᵥ a ∈ 𝐋 := by obtain ⟨b, hb, rfl⟩ := dv a h; rwa [hA]
  let c := (Chart.mk (ι := X.ι) H θ o ⟨h0, hg.2⟩).comap A inj lat into
  have tb (x) := tube_iff (x := x) hL c hm o hg.1 fun z => (normalizedValue_comp_mulVec A _).trans (by rw [hA]; rfl)
  refine ⟨⟨L, hL, c, (Set.ext tb).symm⟩, ?_⟩
  refine Reg.alg (c := c) (G := fun z => θ₁ (A *ᵥ z) / θ (A *ᵥ z))
    ⟨L, hL, _, c.pol, _, c.int.1, _, comp_mem_theta h1 A into, fun z hz => ⟨hz, rfl⟩⟩ hL
    (fun x hx => (tb x).2 (h x hx).1)
    fun x hx => (eventually_exists_rep_levelProj X hm x).mono fun y ⟨z, r, e⟩ => ?_
  rw [(h x hx).2, ← r.ratio o hf hg.1, ← e, hA]; exact congrArg _ normalizedValue_div

theorem RegAt.alg (h : RegAt X m U F) (hm : m ≠ 0) : Alg X U F := let ⟨_, o, _, hf, _, hg, h⟩ := h; (up hm o hf hg h).2

theorem RegAt.mono (h : RegAt X m U F) (d : m ∣ m') (h0 : m' ≠ 0) : RegAt X m' U F := by
  obtain ⟨j, rfl⟩ := d
  have j0 := right_ne_zero_of_mul h0
  obtain ⟨H, o, f, hf, g, hg, h⟩ := h
  exact ⟨_, o.nsmul (pow_ne_zero 2 j0), _, N_sc hf j, _, comp_nsmul_mem_NI hg j, fun x hx =>
    ⟨((rep_nsmul_levelProj_mul X j0 m x).norm o hg.1).trans (h x hx).1, (h x hx).2.trans (congrArg _ ((rep_nsmul_levelProj_mul X j0 m x).ratio o hf hg.1).symm)⟩⟩

theorem IsUnitAtTorsionPoint.norm_rat {q} (u : IsUnitAtTorsionPoint g q) (f) : ‖X.ι (rat f g q)‖ = ‖X.ι (f (pt X q))‖ := by rw [rat, map_div₀, norm_div, u, div_one]
theorem IsUnitAtTorsionPoint.ne {q} (u : IsUnitAtTorsionPoint g q) : g (pt X q) ≠ 0 := fun h => by simp [IsUnitAtTorsionPoint, h] at u
theorem IsUnitAtTorsionPoint.pow {q} (u : IsUnitAtTorsionPoint g q) (j : ℕ) : IsUnitAtTorsionPoint (g ^ j) q := by rw [IsUnitAtTorsionPoint, Pi.pow_apply, map_pow, norm_pow, u, one_pow]

theorem bound (o : IsPol 𝐋 H) (o' : IsPol 𝐋 H') (hθ : θ ∈ IntegralNormalisedThetaSet 𝐋 H X.ι) (hf : f ∈ N 𝐋 H') {q} (u : IsUnitAtTorsionPoint θ q) {r : ℝ}
    (h : ∀ q, IsUnitAtTorsionPoint θ q → ‖X.ι (f (pt X q))‖ ≤ r) : ∀ z ∈ tor 𝐋, ‖X.ι (f z)‖ ≤ r := by
  obtain ⟨x, hx, le⟩ := (hyp X n).exists_max o' hf
  refine fun z hz => (le z hz).trans ?_
  by_cases h0 : f x = 0
  · simpa [h0] using (norm_nonneg _).trans (h q u)
  obtain ⟨z, hz, a, b⟩ := (hyp X n).meet o rfl o' hθ ⟨Submodule.smul_mem _ (f x)⁻¹ hf, fun z hz => by
    simpa using inv_mul_le_one_of_le₀ (le z hz) (norm_nonneg _)⟩ (rep_pt X q).tor (two_le hx) u (by simp [h0]) (zero_mem _)
  obtain ⟨q, R⟩ := exists_rep hz
  rw [eq_of_inv_mul_eq_one (by simpa using b : ‖X.ι (f x)‖⁻¹ * ‖X.ι (f z)‖ = 1), R.norm o' hf]
  exact h q ((R.norm o hθ.1).symm.trans a)

theorem unit_tube (hU : X.IsTube U) (hF : Alg X U F) (le : ∀ x ∈ U, ‖F x‖ ≤ 1) : X.IsTube {x | x ∈ U ∧ ‖F x‖ = 1} := by
  obtain rfl | ⟨x₀, hx₀⟩ := U.eq_empty_or_nonempty
  · simpa
  obtain ⟨m₀, h₀, H, o, θ, hθ, eU⟩ := tube_eq hU
  obtain ⟨m, hm, hF⟩ := exists_regAt hF
  have m0 := mul_ne_zero h₀ hm
  obtain ⟨H', o', f, hf, g, hg, e⟩ := hF.mono (dvd_mul_left m m₀) m0
  have eU := eU m hm
  have nm (x hx) := (congrArg norm (e x hx).2).trans ((e x hx).1.norm_rat _)
  have := bound (o.nsmul (pow_ne_zero 2 hm)) o' (comp_nsmul_mem_NI hθ m) hf ((eU _).1 hx₀)
    ((levelProj_surjective X m0).forall.2 fun x u => (nm x ((eU x).2 u)).ge.trans (le x ((eU x).2 u)))
  convert hU.inter (up (U := ∅) (F := 0) m0 o' hf ⟨hf, this⟩ (by simp)).1 using 1
  exact Set.ext fun x => and_congr_right fun hx => (nm x hx).congr_left

theorem null (o : IsPol 𝐋 H) (hθ : θ ∈ IntegralNormalisedThetaSet 𝐋 H X.ι) {I : Type} [Fintype I] {H' : I → _} {f : I → _} (o' : ∀ i, IsPol 𝐋 (H' i))
    (hf : ∀ i, f i ∈ IntegralNormalisedThetaSet 𝐋 (H' i) X.ι) (c : ∀ q, IsUnitAtTorsionPoint θ q → ∃ i, IsUnitAtTorsionPoint (f i) q) : ∃ j : ℕ, j ≠ 0 ∧ ∃ h : I → _,
    (∀ i, h i ∈ IntegralNormalisedThetaSet 𝐋 ((4 * j) • H - H' i) X.ι) ∧ ∀ q, IsUnitAtTorsionPoint θ q → ‖X.ι (1 - ∑ i, rat (h i * f i) (θ ^ (4 * j)) q)‖ ≤ ‖(p : ℂ_[p])‖ := by
  classical
  obtain ⟨θ, h0, rfl⟩ := hθ.1
  choose η h1 e using fun i => (hf i).1
  obtain rfl : (fun i => nv (H' i) (η i)) = f := funext e
  let C (i : Option I) : Chart X.ι 𝐋 := i.elim ⟨H, (p : ℂ) • θ, o, .smul ⟨h0, hθ.2⟩ (natCast_mem (complexPadicIntegers X.ι) p)⟩
    fun i => ⟨_, η i, o' i, h1 i, (hf i).2⟩
  obtain ⟨m, s, g, hg, e⟩ := X.nullstellensatz X.isLevel_std.tors ⟨H, θ, o, h0, hθ.2⟩ C
    (fun z hz => Set.mem_iUnion.2 ⟨none, mul_ne_zero (NeZero.ne (p : ℂ)) hz⟩) fun z hz => by
      obtain ⟨q, R⟩ := exists_rep hz.1
      obtain ⟨i, u⟩ := c q ((R.norm o hθ.1).symm.trans hz.2)
      exact Set.mem_iUnion.2 ⟨some i, hz.1, (R.norm (o' i) (hf i).1).trans u⟩
  dsimp only at e hg
  obtain ⟨G, hG, e⟩ : ∃ G : Option I → _, (∀ i, G i ∈ IntegralNormalisedThetaSet 𝐋 (m • H - (C i).H) X.ι) ∧ ∀ z, normalisedValue H θ z ^ m = ∑ i, G i z * normalisedValue (C i).H (C i).θ z := by
    refine ⟨fun i => normalisedValue (m • H - (C i).H) (if i ∈ s then g i else 0), fun i => normalizedValue_mem_NI (by split_ifs; exacts [hg i, Model.isInt_zero]), fun z => ?_⟩
    simp only [← normalisedValue_mul, sub_add_cancel, ← normalisedValue_pow, e]
    simp [normalisedValue, Finset.mul_sum, ite_apply]
  refine ⟨m + 1, by simp, fun i => G (some i) * nv H θ ^ (3 * m + 4), fun i => ?_, fun q u => ?_⟩
  · convert mul_mem_NI (hG (some i)) (pow_mem_NI hθ (3 * m + 4)) using 2; dsimp only [C, Option.elim]; module
  have e := e (pt X q)
  simp only [Fintype.sum_option, C, Option.elim, normalisedValue_smul] at e
  refine norm_le_of_eq_of_le (nmul (le_refl ‖(p : ℂ_[p])‖) (((u.pow m).norm_rat (G none * nv H θ)).trans_le ((mul_mem_NI (hG _) hθ).2 _ (rep_pt X q).tor))) ?_
  rw [← map_natCast X.ι, ← map_mul]; congr 1
  have ne : normalisedValue H θ (pt X q) ≠ 0 := u.ne
  simp only [rat, Pi.mul_apply, Pi.pow_apply, normalisedValueMap_apply, mul_right_comm _ (_ ^ _), ← Finset.sum_div, ← Finset.sum_mul, eq_sub_of_add_eq' e.symm]
  field_simp; ring

variable {K : Subfield ℂ} {ϖ : ℂ_[p]}

variable (H K) in
def IntegralThetaFunctions : Set ((n × X.Φ → ℂ) → ℂ) := {f | f ∈ IntegralNormalisedThetaSet 𝐋 H X.ι ∧ ∀ x ∈ two 𝐋, f x ∈ K}

theorem IsDef.digit (D : IsDef H K ϖ) {c} (hc : c ∈ K) (h : ‖X.ι c‖ ≤ 1) : ∃ t, Per p t ∧ ‖X.ι c - X.ι t‖ ≤ ‖ϖ‖ :=
  (exists_per' X h).imp fun t ⟨a, b⟩ => ⟨a, by rw [← map_sub] at b ⊢; exact D.disc _ (sub_mem hc (D.per t a)) b⟩

theorem IsDef.comb (D : IsDef H K ϖ) (B : Bas (j • H)) {d : Fin B.r → ℂ} (h : ∀ i, Per p (d i)) : ∑ i, d i • B.b i ∈ IntegralThetaFunctions (j • H) K := by
  refine ⟨⟨sum_mem fun i _ => Submodule.smul_mem _ _ (B.mem i).1, fun z hz => ?_⟩, fun z hz => ?_⟩ <;> rw [Finset.sum_apply]
  · exact (complexPadicIntegers X.ι).sum_mem fun i _ => (complexPadicIntegers X.ι).mul_mem ((h i).map X.ι).norm_le ((B.mem i).2 z hz)
  · exact sum_mem fun i _ => mul_mem (D.per _ (h i)) (D.bas j B i z hz)

theorem IsDef.root (D : IsDef H K ϖ) (o : IsPol 𝐋 H) (j0 : j ≠ 0) (hf : f ∈ IntegralThetaFunctions ((4 * j) • H) K) :
    ∃ h ∈ IntegralThetaFunctions ((4 * (j * p)) • H) K, ∀ q, ‖X.ι (f (p • pt X q)) - X.ι (h (pt X q)) ^ p‖ ≤ ‖ϖ‖ := by
  obtain ⟨B⟩ := nonempty_bas (o.nsmul (m := 4 * (j * p)) (by simp [j0, hp.out.ne_zero]))
  obtain ⟨g, hg, g0⟩ := exists_eq_one (hyp X n) (o.nsmul j0) (zero_mem _)
  choose t ht l using fun i => D.digit (hf.2 _ (nsmul_mem (B.two i) p)) (hf.1.2 _ (two_le (nsmul_mem (B.two i) p)))
  choose d hd e using fun i => (ht i).root
  refine ⟨_, D.comb B hd, fun q => ?_⟩
  have b1 (i) := (B.mem i).2 _ (rep_pt X q).tor
  refine ntr ((perf (o.nsmul j0 |>.nsmul two_ne_zero) hg g0 (f := f) (by convert hf.1 using 2; module) (fun i => two_le (B.two i)) b1
    fun F hF => B.eq F (by convert hF using 2; module) _).trans D.small.le) ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  refine ntr ?_ (norm_sub_le_symm₂ ((frob_sum _ fun i => nmul ((hd i).map X.ι).norm_le (b1 i)).trans D.small.le))
  rw [← Finset.sum_sub_distrib]
  exact padicComplex_norm_sum_le₂ (norm_nonneg _) fun i => by rw [mul_pow, ← sub_mul, ← map_pow, e]; exact nmul (l i) (npow (b1 i) _)

theorem IsDef.wg (D : IsDef H K ϖ) (o : IsPol 𝐋 (j • H)) (hU : X.IsTube U) (hf : f ∈ IntegralThetaFunctions (j • H) K) (hg : g ∈ IntegralThetaFunctions (j • H) K)
    (e : ∀ x ∈ U, IsUnitAtTorsionPoint g (pr X m x) ∧ F x = X.ι (rat f g (pr X m x))) : HasWittExpansion X U ϖ F := fun x hx A _ h M => by
  obtain ⟨a, ha, _, φ, hφ⟩ := M.exists_ker m
  convert (hasWittCoeffsMod_of_character_sum X.ι D.small.ne (φ := fun t : Ker X n a => X.ι (rat f g (pr X m x + t))) fun χ => ?_).comp φ using 2 with t
  · rw [(e _ (hU.add_mem hx.1 fun i w hw => M.mem t i w (.inl hw))).2, map_add, hφ]; rfl
  obtain ⟨z, hz, le⟩ := trace_max ha o hf.1.1 hg.1 (e x hx.1).1 χ
  obtain ⟨t, ht, l⟩ := D.digit (div_mem (D.sum j f hf.1.1 g hg.1.1 hf.2 hg.2 _ (levelProj_mem_off_of_mem_zeroAt X hx.2 m) a ha χ) (natCast_mem K _))
    (le.trans (hf.1.2 z (two_le hz)))
  exact ⟨_, (ht.map X.ι).mem_witt, by simpa using l⟩

theorem descent (hU : X.IsTube U) : ∃ ϖ, Small ϖ ∧ ∃ R : Set ((n → Af k) → ℂ_[p]),
    (∀ F ∈ R, Alg X U F ∧ HasWittExpansion X U ϖ F ∧ (∀ x ∈ U, ‖F x‖ ≤ 1) ∧ ∃ G ∈ R, ∀ x ∈ U, ‖G x ^ p - F x‖ ≤ ‖ϖ‖) ∧
    ∀ F r, Alg X U F → (∀ x ∈ U, ‖F x‖ ≤ r) → ∃ (m : ℕ) (c : Fin m → ℂ_[p]) (G : Fin m → _ → ℂ_[p]), (∀ i, ‖c i‖ ≤ r) ∧
      (∀ d : Fin m → ℂ, (∀ i, Per p (d i)) → (fun x => ∑ i, X.ι (d i) * G i x) ∈ R) ∧ ∀ x ∈ U, ‖F x - ∑ i, c i * G i x‖ ≤ r * ‖ϖ‖ := by
  obtain ⟨m₀, h₀, H, o, θ, hθ, eU⟩ := tube_eq hU
  obtain ⟨K, ϖ, D, kθ⟩ := exists_def o hθ.1
  refine ⟨ϖ, D.small, {F | ∃ m ≠ 0, ∃ j : ℕ, j ≠ 0 ∧ ∃ f ∈ IntegralThetaFunctions ((4 * j) • H) K, ∃ g ∈ IntegralThetaFunctions ((4 * j) • H) K,
    ∀ x ∈ U, IsUnitAtTorsionPoint g (pr X m x) ∧ F x = X.ι (rat f g (pr X m x))}, ?_, fun F r hF le => ?_⟩
  · rintro F ⟨m, hm, j, j0, f, hf, g, hg, e⟩
    have o' := o.nsmul (m := 4 * j) (by omega)
    have p0 := hp.out.ne_zero
    obtain ⟨f', hf', ef⟩ := D.root o j0 hf
    obtain ⟨g', hg', eg⟩ := D.root o j0 hg
    have u (x hx) := ((rep_nsmul_levelProj_mul X p0 m x).norm o' hg.1.1).trans (e x hx).1
    have u' (x hx) := norm_eq_one_of_norm_sub_lt_one ((eg _).trans_lt D.small.lt) (u x hx)
    refine ⟨RegAt.alg ⟨_, o', f, hf.1.1, g, hg.1, e⟩ hm, D.wg o' hU hf hg e, fun x hx => ?_, fun x => X.ι (rat f' g' (pr X (m * p) x)),
      ⟨m * p, mul_ne_zero hm p0, _, mul_ne_zero j0 p0, f', hf', g', hg', fun x hx =>
        ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) p0).1 ((norm_pow _ _).symm.trans (u' x hx)), rfl⟩⟩, fun x hx => ?_⟩
    · rw [(e x hx).2, (e x hx).1.norm_rat]; exact hf.1.2 _ (rep_pt X _).tor
    dsimp only
    rw [(e x hx).2, ← (rep_nsmul_levelProj_mul X p0 m x).ratio o' hf.1.1 hg.1.1, rat, map_div₀, map_div₀, div_pow,
      div_sub_div _ _ (norm_ne_zero_iff.1 ((u' x hx).trans_ne one_ne_zero)) (norm_ne_zero_iff.1 ((u x hx).trans_ne one_ne_zero)),
      norm_div, norm_mul, u x hx, u' x hx, mul_one, div_one]
    refine norm_le_of_eq_of_le (padicComplex_norm_sub_le₂ (nmul (eg (pr X (m * p) x)) (hf.1.2 _ (rep_nsmul_levelProj_mul X p0 m x).tor)) (nmul (ef (pr X (m * p) x)) (u x hx).le)) ?_
    ring
  obtain ⟨m, hm, hF⟩ := exists_regAt hF
  have m0 := mul_ne_zero h₀ hm
  obtain ⟨H', o', f, hf, g, hg, e⟩ := hF.mono (dvd_mul_left m m₀) m0
  have eU := eU m hm
  have o₁ := o.nsmul (pow_ne_zero 2 hm)
  obtain ⟨j, j0, h, hh, one⟩ := null o₁ (comp_nsmul_mem_NI hθ m) (fun _ : Unit => o') (fun _ => hg)
    ((levelProj_surjective X m0).forall.2 fun x u => ⟨(), (e x ((eU x).2 u)).1⟩)
  have f1 := N_mul (hh ()).1 hf
  have t1 := pow_mem_NI (comp_nsmul_mem_NI hθ m) (4 * j)
  rw [sub_add_cancel] at f1
  rw [smul_smul, mul_assoc] at f1 t1
  have j1 := mul_ne_zero j0 (pow_ne_zero 2 hm)
  have o₂ := o.nsmul (mul_ne_zero four_ne_zero j1)
  have t2 : _ ∈ IntegralThetaFunctions _ K := ⟨t1, fun x hx => pow_mem (kθ _ (nsmul_mem hx m)) _⟩
  obtain rfl | ⟨x₀, hx₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, 0, by simp, fun _ _ => ⟨_, m0, _, j1, _, t2, _, t2, by simp⟩, by simp⟩
  obtain ⟨B⟩ := nonempty_bas o₂
  refine ⟨B.r, fun i => X.ι ((h () * f) (B.x i)), fun i x => X.ι (rat (B.b i) ((fun z => θ (m • z)) ^ (4 * j)) (pr X (m₀ * m) x)), fun i => ?_,
    fun d hd => ⟨_, m0, _, j1, _, D.comb B hd, _, t2, fun x hx => ⟨((eU x).1 hx).pow _, ?_⟩⟩, fun x hx => ?_⟩
  · refine bound o₁ o₂ (comp_nsmul_mem_NI hθ m) f1 ((eU _).1 hx₀) ((levelProj_surjective X m0).forall.2 fun x u => ?_) _ (two_le (B.two i))
    have hx := (eU x).2 u
    rw [Pi.mul_apply, mul_comm, map_mul]
    exact nmul (by rw [← (e x hx).1.norm_rat, ← (e x hx).2]; exact le x hx) ((hh _).2 _ (rep_pt X _).tor)
  · simp only [rat, Finset.sum_apply, Finset.sum_div, map_sum, Pi.smul_apply, smul_eq_mul, mul_div_assoc, map_mul]
  refine norm_le_of_eq_of_le (norm_mul_le_of_le (le x hx) ((one _ ((eU x).1 hx)).trans D.small.le)) ?_
  simp only [(e x hx).2, ← map_mul, ← map_sum, ← map_sub, rat, ← mul_div_assoc, ← Finset.sum_div, ← B.eq _ f1]
  have := (e x hx).1.ne
  congr 1; simp only [Fintype.sum_unique, Pi.mul_apply]; field_simp

theorem partition (hU : X.IsTube U) {I : Type} [Fintype I] {a : I → (n → Af k) → ℂ_[p]} (ha : ∀ i, Alg X U (a i))
    (le : ∀ i, ∀ x ∈ U, ‖a i x‖ ≤ 1) (c : ∀ x ∈ U, ∃ i, ‖a i x‖ = 1) :
    ∃ t : I → _, (∀ i, Alg X U (t i) ∧ ∀ x ∈ U, ‖t i x‖ ≤ 1) ∧ ∀ x ∈ U, ‖1 - ∑ i, t i x * a i x‖ ≤ ‖(p : ℂ_[p])‖ := by
  obtain rfl | ⟨x₀, hx₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨a, fun i => ⟨ha i, le i⟩, by simp⟩
  obtain ⟨m₀, h₀, H, o, θ, hθ, eU⟩ := tube_eq hU
  choose l hl ha using fun i => exists_regAt (ha i)
  obtain ⟨m, hm, d⟩ : ∃ m, m ≠ 0 ∧ ∀ i, l i ∣ m :=
    ⟨∏ i, l i, Finset.prod_ne_zero_iff.2 fun i _ => hl i, fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩
  have m0 := mul_ne_zero h₀ hm
  choose H' o' f hf g hg u e using fun i => (ha i).mono ((d i).mul_left m₀) m0
  have eU := eU m hm
  have o₁ := o.nsmul (pow_ne_zero 2 hm)
  have nm (i x hx) := ((congrArg norm (e i x hx)).trans ((u i x hx).norm_rat _)).symm
  obtain ⟨j, j0, h, hh, one⟩ := null o₁ (comp_nsmul_mem_NI hθ m) o' (fun i => ⟨hf i, bound o₁ (o' i) (comp_nsmul_mem_NI hθ m) (hf i) ((eU _).1 hx₀)
    ((levelProj_surjective X m0).forall.2 fun x u => (nm i x ((eU x).2 u)).trans_le (le i x ((eU x).2 u)))⟩)
    ((levelProj_surjective X m0).forall.2 fun x u => (c x ((eU x).2 u)).imp fun i => (nm i x ((eU x).2 u)).trans)
  have t1 (i) := mul_mem_NI (hh i) (hg i)
  simp only [sub_add_cancel] at t1
  refine ⟨fun i x => X.ι (rat (h i * g i) ((fun z => θ (m • z)) ^ (4 * j)) (pr X (m₀ * m) x)), fun i =>
    ⟨RegAt.alg ⟨_, o₁.nsmul (mul_ne_zero four_ne_zero j0), _, (t1 i).1, _, pow_mem_NI (comp_nsmul_mem_NI hθ m) _, fun x hx => ⟨((eU x).1 hx).pow _, rfl⟩⟩ m0,
      fun x hx => ((((eU x).1 hx).pow _).norm_rat _).trans_le ((t1 i).2 _ (rep_pt X _).tor)⟩, fun x hx => ?_⟩
  have := one _ ((eU x).1 hx)
  rw [map_sub, map_one, map_sum] at this
  convert this using 4 with i
  have := (u i x hx).ne
  rw [e i x hx, ← map_mul]; congr 1; simp only [rat, Pi.mul_apply]; field_simp

end ArtinSoluble.Z.K.WittRigidity
