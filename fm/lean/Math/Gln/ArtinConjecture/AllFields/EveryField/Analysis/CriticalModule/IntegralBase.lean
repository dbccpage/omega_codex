import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Overconvergence
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology Circ
open Vec.OverconvergentVectorExistence (compactSubgroupGL)
variable {p N h e : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {x v : GL (Fin N) K}

theorem dvd_iff {a : NormalClosureIntegers K} : (p : NormalClosureIntegers K) ^ e ∣ a ↔ ‖algebraMap _ ℂ_[p] a‖ ≤ (p : ℝ)⁻¹ ^ e := by rw [NormalClosureIntegers.dvd_iff, WeightCharacter.norm_p_pow, WeightCharacter.norm_alg]

theorem emb_mem (σ : Emb p K) {z : K} (h : ‖z‖ ≤ 1) : embIn ℂ_[p] σ z ∈ (algebraMap (NormalClosureIntegers K) ℂ_[p]).range := ⟨⟨_, WeightCharacter.emb_mem σ h⟩, rfl⟩

theorem det_mem {R J : Type} [CommRing R] [Fintype J] [DecidableEq J] {S : Subring R} {A : Matrix J J R} (h : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [Matrix.det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)

variable (K e) in
def cong : Subring (ℂ_[p] × ℂ_[p]) := (RingHom.eqLocus ((Ideal.Quotient.mk (.span {(p : NormalClosureIntegers K) ^ e})).comp (.fst (NormalClosureIntegers K) (NormalClosureIntegers K)))
  ((Ideal.Quotient.mk _).comp (.snd _ _))).map ((algebraMap (NormalClosureIntegers K) ℂ_[p]).prodMap (algebraMap (NormalClosureIntegers K) ℂ_[p]))

theorem mem_cong {z} : z ∈ cong e K ↔ z.1 ∈ (algebraMap (NormalClosureIntegers K) ℂ_[p]).range ∧ z.2 ∈ (algebraMap (NormalClosureIntegers K) ℂ_[p]).range ∧ ‖z.1 - z.2‖ ≤ (p : ℝ)⁻¹ ^ e := by
  have k (a b : NormalClosureIntegers K) : Ideal.Quotient.mk (.span {(p : NormalClosureIntegers K) ^ e}) a = Ideal.Quotient.mk _ b ↔ ‖algebraMap _ ℂ_[p] a - algebraMap _ ℂ_[p] b‖ ≤ (p : ℝ)⁻¹ ^ e := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, dvd_iff, map_sub]
  constructor
  · rintro ⟨⟨a, b⟩, m, rfl⟩; exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩, (k a b).1 m⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, m⟩; exact ⟨(a, b), (k a b).2 (by rwa [ha, hb]), Prod.ext ha hb⟩

theorem monom_cong (hx : x ∈ compactSubgroupGL K N) (hv : v ∈ lev K N e) (m D) :
    monom m D x ∈ (algebraMap (NormalClosureIntegers K) ℂ_[p]).range ∧ ‖monom m D (x * v) - monom m D x‖ ≤ (p : ℝ)⁻¹ ^ e := by
  have key {x v : GL (Fin N) K} (hx : x ∈ compactSubgroupGL K N) (hv : v ∈ lev K N e) (σ : Emb p K) :
      (∀ i j, (embIn ℂ_[p] σ ((x * v) i j), embIn ℂ_[p] σ (x i j)) ∈ cong e K) ∧ (embIn ℂ_[p] σ (x * v).det, embIn ℂ_[p] σ x.det) ∈ cong e K := by
    have a (i j) : (embIn ℂ_[p] σ ((x * v) i j), embIn ℂ_[p] σ (x i j)) ∈ cong e K := by
      refine mem_cong.2 ⟨emb_mem σ ((mul_mem hx (iw_le_cptG (lev_le hv))).1 i j), emb_mem σ (hx.1 i j), ?_⟩
      have := Bd.mul (A := x.val) (B := v.val - 1) hx.1 (mem_lev.1 hv) i j
      rw [mul_sub, mul_one, one_mul] at this
      rw [← map_sub, Vec.FarTwistSite.norm_embIn]
      exact this.trans (qle (by omega))
    refine ⟨a, ?_⟩
    convert det_mem (A := .of fun i j => (embIn ℂ_[p] σ ((x * v) i j), embIn ℂ_[p] σ (x i j))) a using 1
    ext <;> simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_apply', Matrix.of_apply, map_sum, RingHom.map_mul, map_prod, map_intCast,
      Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul, Prod.fst_prod, Prod.snd_prod, Prod.fst_intCast, Prod.snd_intCast]
  have inv := key (inv_mem hx) (conj_lev hx (inv_mem hv))
  rw [show x⁻¹ * (x * v⁻¹ * x⁻¹) = (x * v)⁻¹ by group] at inv
  have d (σ : Emb p K) : (embIn ℂ_[p] σ (x * v).det ^ D σ, embIn ℂ_[p] σ x.det ^ D σ) ∈ cong e K := by
    obtain ⟨n, h | h⟩ := (D σ).eq_nat_or_neg <;> rw [h]
    · simpa only [zpow_natCast, Prod.pow_mk] using pow_mem (key hx hv σ).2 n
    · simpa only [zpow_neg, zpow_natCast, Prod.pow_mk, map_inv, Units.val_inv_eq_inv_val, map_inv₀, inv_pow] using pow_mem (inv σ).2 n
  have := (mem_cong.1 (mul_mem (prod_mem (t := .univ) fun σ _ => d σ)
    (prod_mem (t := .univ) fun σ _ => prod_mem (t := .univ) fun i _ => prod_mem (t := .univ) fun j _ => pow_mem ((inv σ).1 i j) (m σ i j)))).2
  simpa only [monom, algHom_apply, Prod.fst_mul, Prod.snd_mul, Prod.fst_prod, Prod.snd_prod, Prod.pow_mk] using this

theorem alg_cong (hx : x ∈ compactSubgroupGL K N) (hv : v ∈ lev K N e) (D) :
    (algHom D x.det : ℂ_[p]) ∈ (algebraMap (NormalClosureIntegers K) ℂ_[p]).range ∧ ‖(algHom D (x * v).det : ℂ_[p]) - algHom D x.det‖ ≤ (p : ℝ)⁻¹ ^ e := by
  simpa only [monom, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] using monom_cong hx hv 0 D

variable {g : GL (Fin N) K × GL (Fin N) K → ℂ_[p]}

theorem base_zero (hg : g ∈ base N F h) {k} (n : k ∉ Vec.cpt K N ×ˢ Vec.cpt K N) : g k = 0 := by
  obtain ⟨W, m, D, g, hg, b, rfl⟩ := hg
  exact Set.indicator_of_notMem (fun m => n (b.le m)) _

theorem base_int (hg : g ∈ base N F h) : ∃ f : _ → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ f = g := by
  suffices ∀ k, g k ∈ (algebraMap (NormalClosureIntegers K) ℂ_[p]).range by choose f e using this; exact ⟨f, funext e⟩
  obtain ⟨W, m, D, g, hg, b, rfl⟩ := hg
  intro k
  rw [Set.indicator_apply]; split_ifs with w
  exacts [(monom_cong (e := 0) ((compactSubgroupGL K N).mul_mem ((compactSubgroupGL K N).mul_mem (b.le w).1 hg) (b.le w).2) (one_mem _) m D).1, zero_mem _]

theorem base_cong (hg : g ∈ base N F h) (k : GL (Fin N) K × GL (Fin N) K) {u} (hu : u ∈ lev K N (h + e)) (hv : v ∈ lev K N (h + e)) :
    ‖g (k.1 * u, k.2 * v) - g k‖ ≤ (p : ℝ)⁻¹ ^ e := by
  obtain ⟨W, m, D, g, hg, b, rfl⟩ := hg
  have le : lev K N (h + e) ≤ lev K N h := basis_lev.antitone (Nat.le_add_right h e)
  have : (k.1 * u, k.2 * v) ∈ W ↔ k ∈ W := ⟨fun m => by simpa using b.mem _ m 1 _ (le (inv_mem hu)) _ (le (inv_mem hv)), fun m => by simpa using b.mem _ m 1 _ (le hu) _ (le hv)⟩
  simp only [Set.indicator_apply, this]; split_ifs with w
  swap; · simp
  rw [show k.1 * u * g * (k.2 * v) = k.1 * g * k.2 * ((g * k.2)⁻¹ * u * (g * k.2)⁻¹⁻¹ * v) by group]
  exact (monom_cong ((compactSubgroupGL K N).mul_mem ((compactSubgroupGL K N).mul_mem (b.le w).1 hg) (b.le w).2)
    (mul_mem (conj_lev (inv_mem ((compactSubgroupGL K N).mul_mem hg (b.le w).2)) hu) hv) m D).2.trans (qle (by omega))

theorem ev_lev (x : GL (Fin N) K) (e : ℕ) : ∀ᶠ y in 𝓝 x, ∃ u ∈ lev K N e, x * u = y := by
  rw [← map_mul_left_nhds_one x]; exact image_mem_map (basis_lev.mem e)

variable (N F) in
theorem base_net (h e : ℕ) : ∃ T : Finset (GL (Fin N) K × GL (Fin N) K), ∀ k, ∃ t ∈ T, ∀ g ∈ base N F h, ‖g k - g t‖ ≤ (p : ℝ)⁻¹ ^ e := by
  obtain ⟨T, -, hT⟩ := (Vec.OverconvergentVectorExistence.isCompact_sq (K := K) (N := N)).elim_nhds_subcover (fun t => {k | ∀ g ∈ base N F h, ‖g k - g t‖ ≤ (p : ℝ)⁻¹ ^ e}) fun t _ =>
    ((ev_lev t.1 (h + e)).prod_nhds (ev_lev t.2 (h + e))).mono <| by
      rintro ⟨_, _⟩ ⟨⟨u, hu, rfl⟩, v, hv, rfl⟩ g hg; exact base_cong hg t hu hv
  refine ⟨insert (Classical.epsilon (· ∉ Vec.cpt K N ×ˢ Vec.cpt K N)) T, fun k => ?_⟩
  by_cases m : k ∈ Vec.cpt K N ×ˢ Vec.cpt K N
  · obtain ⟨t, a, b⟩ := Set.mem_iUnion₂.1 (hT m)
    exact ⟨t, Finset.mem_insert_of_mem a, b⟩
  exact ⟨_, Finset.mem_insert_self _ _, fun g hg => by
    rw [base_zero hg m, base_zero hg (Classical.epsilon_spec (p := (· ∉ Vec.cpt K N ×ˢ Vec.cpt K N)) ⟨k, m⟩)]; simp⟩

theorem base_conj {f f' : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K} (hf : algebraMap _ ℂ_[p] ∘ f ∈ base N F h) (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (e : ∀ k, (f' k).1 = τ (f k).1) : algebraMap _ ℂ_[p] ∘ f' ∈ base N F h := by
  obtain ⟨W, m, D, g, hg, b, eq⟩ := hf
  let c : Emb p K ≃ Emb p K := AlgEquiv.arrowCongr .refl τ
  have up (a : NormalClosureIntegers K) : algebraMap _ ℂ_[p] a = algebraMap (PadicAlgCl p) _ a.1 := rfl
  have mo (m D) (x : GL (Fin N) K) : monom m D x = algebraMap (PadicAlgCl p) _ (∏ σ : Emb p K, σ x.det ^ D σ * ∏ i, ∏ j, σ (x⁻¹ i j) ^ m σ i j) := by
    simp only [monom, algHom_apply, map_prod, RingHom.map_mul, map_pow, map_zpow₀, Finset.prod_mul_distrib]; rfl
  refine ⟨W, m ∘ c.symm, D ∘ c.symm, g, hg, b, funext fun k => ?_⟩
  have := congrFun eq k
  rw [Function.comp_apply, up, Set.indicator_apply] at this ⊢
  split_ifs at this ⊢
  swap; · rw [e, (map_eq_zero _).1 this, map_zero, map_zero]
  generalize k.1 * g * k.2 = x at *
  rw [mo, (RingHom.injective _).eq_iff] at this ⊢
  rw [e, this, map_prod]
  refine Fintype.prod_equiv c _ _ fun σ => ?_
  simp only [map_prod, map_mul, map_pow, map_zpow₀, Function.comp_apply, Equiv.symm_apply_apply]; rfl

theorem coords (k L : Type) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L] : ∃ (n : ℕ) (b : Fin n → L) (t : Fin n → (L ≃ₐ[k] L) → L),
    ∀ x, x = ∑ i, b i * ∑ τ, t i τ * τ x ∧ ∀ i, ∃ a : k, algebraMap k L a = ∑ τ, t i τ * τ x := by
  let b := Module.finBasis k L
  have e (x i) : algebraMap k L (b.traceDual.repr x i) = ∑ τ : L ≃ₐ[k] L, τ (b i) * τ x := by simp [trace_eq_sum_automorphisms, mul_comm]
  refine ⟨_, b.traceDual, fun i τ => τ (b i), fun x => ⟨?_, fun i => ⟨_, e x i⟩⟩⟩
  simp only [← e, mul_comm (b.traceDual _), ← Algebra.smul_def, b.traceDual.sum_repr]

theorem coords_int (L : PField p) [FiniteDimensional ℚ_[p] L] [IsGalois ℚ_[p] L] (O : Subring (PadicAlgCl p)) (hO : ∀ {a}, a ∈ O ↔ a ∈ L ∧ ‖a‖ ≤ 1) :
    ∃ (c n : ℕ) (J : Type) (_ : Fintype J) (b : Fin n → O) (t : Fin n → J → O) (τ : J → PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), ∀ x : O, ∃ y : J → O,
      (∀ j, (y j).1 = τ j x.1) ∧ (p : O) ^ c * x = ∑ i, b i * ∑ j, t i j * y j ∧ ∀ i, ∃ a : ℚ_[p], algebraMap _ _ a = (∑ j, t i j * y j).1 := by
  obtain ⟨n, b, t, H⟩ := coords ℚ_[p] L
  have ev (a : L) : ∀ᶠ c : ℕ in atTop, (p : PadicAlgCl p) ^ c * a.1 ∈ O :=
    ((((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((LocalModelProperties.norm_p (p := p) (PadicAlgCl p)).trans_lt q1)).mul_const a.1).norm).eventually_le_const (u := 1) (by simp)).mono
      fun c h => hO.2 ⟨mul_mem (pow_mem (natCast_mem _ _) _) a.2, h⟩
  obtain ⟨c, hc⟩ := (eventually_all.2 fun i => (ev (b i)).and (eventually_all.2 fun τ => ev (t i τ))).exists
  refine ⟨c + c, n, L ≃ₐ[ℚ_[p]] L, inferInstance, fun i => ⟨_, (hc i).1⟩, fun i τ => ⟨_, (hc i).2 τ⟩, fun τ => τ.liftNormal _, fun ⟨x, hx⟩ => ?_⟩
  lift x to L using (hO.1 hx).1
  have e (τ : L ≃ₐ[ℚ_[p]] L) : (τ x).1 = τ.liftNormal (PadicAlgCl p) x.1 := (τ.liftNormal_commutes (PadicAlgCl p) x).symm
  refine ⟨fun τ => ⟨τ x, hO.2 ⟨(τ x).2, by rw [e]; exact (spectralNorm_eq_of_equiv _ x.1).symm.trans_le (hO.1 hx).2⟩⟩, e, Subtype.ext ?_, fun i => ?_⟩
  · have := congrArg Subtype.val (H x).1
    push_cast at this ⊢
    rw [this]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨a, h⟩ := (H x).2 i
  refine ⟨p ^ c * a, ?_⟩
  rw [map_mul, show algebraMap _ (PadicAlgCl p) a = _ from congrArg Subtype.val h]
  simp [Finset.mul_sum, mul_assoc]

variable (N F) in
theorem base_rat (h : ℕ) : ∃ (c n : ℕ) (b : Fin n → NormalClosureIntegers K), ∀ f : _ → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ f ∈ base N F h → ∃ g : Fin n → _ → NormalClosureIntegers K,
    (∀ i, g i ∈ Submodule.span (NormalClosureIntegers K) {g : _ → NormalClosureIntegers K | algebraMap _ ℂ_[p] ∘ g ∈ base N F h}) ∧ (∀ k, (p : NormalClosureIntegers K) ^ c * f k = ∑ i, b i * g i k) ∧
    ∀ (e : ℕ) i k, ∃ m : ℤ, (p : NormalClosureIntegers K) ^ e ∣ m - g i k := by
  obtain ⟨c, n, J, _, b, t, τ, H⟩ := coords_int (IntermediateField.normalClosure ℚ_[p] K (PadicAlgCl p)) (NormalClosureIntegers K) WeightCharacter.mem_OK_iff
  choose y y1 y2 y3 using H
  refine ⟨c, n, b, fun f hf => ⟨fun i => ∑ j, t i j • fun k => y (f k) j,
    fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (base_conj hf (τ j) fun k => y1 _ j)), ?_⟩⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun k => y2 _, fun e i k => ?_⟩
  obtain ⟨a, ha⟩ := y3 (f k) i
  generalize ∑ j, t i j * y (f k) j = z at *
  obtain ⟨a, rfl⟩ : ∃ b : ℤ_[p], (b : ℚ_[p]) = a := ⟨⟨a, by rw [← norm_algebraMap' (PadicAlgCl p), ha]; exact (WeightCharacter.mem_OK_iff.1 z.2).2⟩, rfl⟩
  obtain ⟨m, hm⟩ := PadicInt.denseRange_intCast.exists_dist_lt a (qe (p := p) e)
  rw [dist_eq_norm', PadicInt.norm_def, ← norm_algebraMap' (PadicAlgCl p), PadicInt.coe_sub, map_sub, ha, PadicInt.coe_intCast, map_intCast] at hm
  exact ⟨m, by rw [NormalClosureIntegers.dvd_iff, WeightCharacter.norm_p_pow]; exact hm.le⟩

end ArtinAllFields.EF.An.Overconvergence
