import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.RankBound
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.MonodromyRootsOfUnity
open ComplexPowerSumRoots FrobeniusMeanData MonodromyRankBound
variable {E : Type} [NormedField E] {G : Type} [Group G] [TopologicalSpace G] (T : FrobeniusMeanData₂ E G)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def HasFrobeniusDegree₄ (n : ℕ) (g : G) : Prop := ∃ h ∈ T.N, g = T.F ^ n * h
def ContinuityAndFrobeniusDensity : Prop := (∀ f ∈ T.Al, Continuous f) ∧ Dense {g | ∃ n, HasFrobeniusDegree₄ T n g}
def SpansMatrixAlgebra (Φ : G →* Matrix ι ι E) : Prop := Nonempty ι ∧ Submodule.span E (Set.range Φ) = ⊤
variable {T}
omit [TopologicalSpace G] in
theorem HasFrobeniusDegree₄.pow [hN : T.N.Normal] {n g} (h : HasFrobeniusDegree₄ T n g) (m : ℕ) : HasFrobeniusDegree₄ T (n * m) (g ^ m) := by
  induction m with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ m ih =>
    obtain ⟨x, hx, e⟩ := ih
    obtain ⟨y, hy, e'⟩ := h
    exact ⟨(T.F ^ n)⁻¹ * x * T.F ^ n * y, mul_mem (hN.conj_mem' _ hx _) hy, by rw [pow_succ, e, e', mul_add, mul_one, pow_add]; group⟩
theorem zero_of (hT : ContinuityAndFrobeniusDensity T) {Φ : G →* Matrix ι ι E} (hΦ : T.Good Φ) (hs : SpansMatrixAlgebra Φ) {μ ν : Type} (A : Matrix μ ι E) (B : Matrix ι ν E)
    (h : ∀ n g, HasFrobeniusDegree₄ T n g → A * Φ g * B = 0) : A = 0 ∨ B = 0 := by
  have h1 : ∀ g, A * Φ g * B = 0 := fun g => by
    ext a b
    exact congrFun (Continuous.ext_on hT.2 (hT.1 _ (mul_mul_apply_mem_symmetricFunctionAlgebra _ hΦ.1 A B a b)) (continuous_const (y := 0)) fun g ⟨n, hg⟩ => by simp [h n g hg]) g
  have h2 : ∀ Y ∈ Submodule.span E (Set.range Φ), A * Y * B = 0 := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact h1 g
    | zero => simp
    | add x y _ _ hx hy => simp [Matrix.mul_add, Matrix.add_mul, hx, hy]
    | smul a x _ hx => simp [hx]
  rw [or_iff_not_imp_left]
  intro hA
  obtain ⟨a, x, hx⟩ : ∃ a x, A a x ≠ 0 := by by_contra hn; push Not at hn; exact hA (Matrix.ext hn)
  ext y b
  have := congrFun (congrFun (h2 (single x y 1) (hs.2 ▸ trivial)) a) b
  simpa [Matrix.mul_apply, single, ite_and, hx] using this
omit [TopologicalSpace G] in
theorem intertwiner_eq_pow_smul_of_hasFrobeniusDegree {Φ : G →* Matrix ι ι E} {Ψ : G →* Matrix κ κ E} {X μ} (hX : X ∈ SubgroupIntertwiners T.N Φ Ψ) (hF : Ψ T.F * X = μ • (X * Φ T.F)) {n g} (h : HasFrobeniusDegree₄ T n g) :
    Ψ g * X = (μ : E) ^ n • (X * Φ g) := by
  obtain ⟨h, hh, rfl⟩ := h
  induction n with
  | zero => simpa using hX h hh
  | succ n ih => rw [pow_succ', mul_assoc, map_mul, map_mul Φ, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, hF, Matrix.smul_mul, smul_smul, pow_succ, Matrix.mul_assoc]
theorem schur (hT : ContinuityAndFrobeniusDensity T) {Φ : G →* Matrix ι ι E} {Ψ : G →* Matrix κ κ E} (hΦ : T.Good Φ) (hs : SpansMatrixAlgebra Φ) (hΨ : T.Good Ψ) (hs' : SpansMatrixAlgebra Ψ) {X} {μ : E} (hX : X ∈ SubgroupIntertwiners T.N Φ Ψ)
    (h0 : X ≠ 0) (hμ : μ ≠ 0) (hF : Ψ T.F * X = μ • (X * Φ T.F)) : ∃ X' : Matrix ι κ E, X' * X = 1 ∧ X * X' = 1 := by
  obtain ⟨f, hf⟩ := (Matrix.toLin' X).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v hv => by
    have hv' : X * replicateCol Unit v = 0 := by rw [← replicateCol_mulVec, show X *ᵥ v = 0 from hv]; rfl
    have := (zero_of hT hΦ hs X (replicateCol Unit v) fun n g hg => by
      have := congrArg (· * replicateCol Unit v) (intertwiner_eq_pow_smul_of_hasFrobeniusDegree hX hF hg)
      simp only [Matrix.mul_assoc (Ψ g), hv', Matrix.mul_zero, Matrix.smul_mul] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hμ)).resolve_left h0
    exact funext fun i => congrFun (congrFun this i) ())
  have h1 : LinearMap.toMatrix' f * X = 1 := by simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hf
  refine ⟨_, h1, sub_eq_zero.1 ((zero_of hT hΨ hs' _ X fun n g hg => ?_).resolve_right h0)⟩
  rw [Matrix.mul_assoc, intertwiner_eq_pow_smul_of_hasFrobeniusDegree hX hF hg, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc X, h1]; simp
theorem tr_eq (hT : ContinuityAndFrobeniusDensity T) {Φ : G →* Matrix ι ι E} {Ψ : G →* Matrix κ κ E} (hΦ : T.Good Φ) (hs : SpansMatrixAlgebra Φ) (hΨ : T.Good Ψ) (hs' : SpansMatrixAlgebra Ψ) {X} {μ : E} (hX : X ∈ SubgroupIntertwiners T.N Φ Ψ)
    (h0 : X ≠ 0) (hμ : μ ≠ 0) (hF : Ψ T.F * X = μ • (X * Φ T.F)) {n g} (hg : HasFrobeniusDegree₄ T n g) : (Ψ g).trace = μ ^ n * (Φ g).trace := by
  obtain ⟨X', h1, h2⟩ := schur hT hΦ hs hΨ hs' hX h0 hμ hF
  rw [← Matrix.mul_one (Ψ g), ← h2, ← Matrix.mul_assoc, intertwiner_eq_pow_smul_of_hasFrobeniusDegree hX hF hg, Matrix.smul_mul, trace_smul, trace_mul_cycle, h1, Matrix.one_mul, smul_eq_mul]
theorem exJ [IsAlgClosed E] [IsTopologicalGroup G] (hT : ContinuityAndFrobeniusDensity T) {Φ : G →* Matrix ι ι E} (hΦ : T.Good Φ) (hs : SpansMatrixAlgebra Φ) {X} {ζ : E} {c : ℕ} (hc : 1 ≤ c) (hζ : ζ ^ c = 1) (hX : X ∈ SubgroupIntertwiners T.N Φ Φ)
    (h0 : X ≠ 0) (hF : Φ T.F * X = ζ • (X * Φ T.F)) : ∃ J, J ^ c = 1 ∧ T.N ≤ CommutingStabilizer Φ J ∧ IsOpen (CommutingStabilizer Φ J : Set G) ∧ CommutesUpToScalar Φ J T.F ζ := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp [zero_pow (by omega : c ≠ 0)] at hζ
  have := hs.1
  obtain ⟨X', h1, h2⟩ := schur hT hΦ hs hΦ hs hX h0 hζ0 hF
  obtain ⟨a, ha⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional E (X ^ c)
  have hN : ∀ h ∈ T.N, CommutesUpToScalar Φ X h 1 := fun h hh => by simpa [CommutesUpToScalar] using hX h hh
  have e : algebraMap E _ a - X ^ c = 0 := by
    by_contra hne
    obtain ⟨Y, y1, y2⟩ := schur hT hΦ hs hΦ hs (X := algebraMap E _ a - X ^ c) (μ := 1)
      (fun h hh => by rw [mul_sub, sub_mul, (hN h hh).mul_pow_eq_pow_smul_pow_mul, Algebra.commutes]; simp) hne one_ne_zero
      (by rw [mul_sub, sub_mul, CommutesUpToScalar.mul_pow_eq_pow_smul_pow_mul hF, Algebra.commutes, hζ]; simp)
    exact ha ⟨⟨_, Y, y2, y1⟩, rfl⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ((IsUnit.pow c ⟨⟨X, X', h2, h1⟩, rfl⟩).ne_zero) (by simpa using e)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ hc
  have hm : ∀ g η, CommutesUpToScalar Φ X g η → CommutesUpToScalar Φ (x • X) g η := fun g η h => by rw [CommutesUpToScalar, Matrix.mul_smul, h, smul_comm, Matrix.smul_mul]
  have hF' := hm _ _ hF
  have hN' : T.N ≤ CommutingStabilizer Φ (x • X) := fun h hh => hm _ _ (hN h hh)
  refine ⟨x • X, by rw [smul_pow, hx, ← sub_eq_zero.1 e, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ ha0, one_smul], hN', ?_, hF'⟩
  have hΦc : Continuous Φ := continuous_matrix fun a b => hT.1 _ (hΦ.1 a b)
  have hcl : IsClosed (CommutingStabilizer Φ (x • X) : Set G) := isClosed_eq (hΦc.matrix_mul continuous_const) ((continuous_const.matrix_mul hΦc).const_smul (1 : E))
  have hcov : ∀ g, g ∈ ⋃ i : Fin c, {g | (T.F ^ (i : ℕ))⁻¹ * g ∈ CommutingStabilizer Φ (x • X)} := by
    intro g
    refine (isClosed_iUnion_of_finite fun i => hcl.preimage (by fun_prop)).closure_subset_iff.2 ?_ (hT.2 g)
    rintro _ ⟨n, h, hh, rfl⟩
    refine Set.mem_iUnion.2 ⟨⟨n % c, Nat.mod_lt _ hc⟩, ?_⟩
    have : (T.F ^ (n % c))⁻¹ * (T.F ^ n * h) = (T.F ^ c) ^ (n / c) * h := by
      conv_lhs => rw [show T.F ^ n = T.F ^ (n % c) * (T.F ^ c) ^ (n / c) by rw [← pow_mul, ← pow_add, Nat.mod_add_div]]
      group
    show (T.F ^ (n % c))⁻¹ * (T.F ^ n * h) ∈ CommutingStabilizer Φ (x • X)
    rw [this]
    exact mul_mem (pow_mem (show CommutesUpToScalar Φ (x • X) (T.F ^ c) 1 from hζ ▸ hF'.pow c) _) (hN' hh)
  have : Finite (G ⧸ CommutingStabilizer Φ (x • X)) := Finite.of_surjective (fun i : Fin c => QuotientGroup.mk (T.F ^ (i : ℕ))) fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov g)
    exact ⟨i, QuotientGroup.eq.2 hi⟩
  have := Subgroup.finiteIndex_of_finite_quotient (H := CommutingStabilizer Φ (x • X))
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl

theorem merge {I X : Type} [Fintype I] [AddCommGroup X] (m : I → ℤ) (φ : I → X) : ∃ (S : Finset I) (m' : I → ℤ), Set.InjOn φ S ∧ (∀ t ∈ S, m' t ≠ 0) ∧
    ∑ t, m t • φ t = ∑ t ∈ S, m' t • φ t := by
  obtain ⟨S, -, h1, h2⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := φ) Set.univ (Finset.univ.image φ) (by simp [Set.SurjOn])
  let m' : I → ℤ := fun t => ∑ t' with φ t' = φ t, m t'
  refine ⟨S.filter (m' · ≠ 0), m', h1.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)), fun t ht => (Finset.mem_filter.1 ht).2, ?_⟩
  rw [Finset.sum_filter_of_ne (p := (m' · ≠ 0)) fun t _ h e => h (by rw [e, zero_smul]), ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := S.image φ) (fun t _ => by rw [h2]; simp),
    Finset.sum_image h1]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun t' ht => by rw [(Finset.mem_filter.1 ht).2]
theorem roots {c : ℕ} (hc : 1 ≤ c) : ∃ (R : Multiset ℂ) (ζ : ℂ), IsPrimitiveRoot ζ c ∧ R.count 1 = 1 ∧ R.count ζ = 1 ∧ (∀ a ∈ R, ‖a‖ = 1) ∧ ∀ n, psm R n = if c ∣ n then (c : ℂ) else 0 := by
  have h := Complex.isPrimitiveRoot_exp c (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / c)
  have : NeZero c := ⟨by omega⟩
  have hn : ((Finset.range c).val.map (ζ ^ ·)).Nodup := (Finset.range c).nodup.map_on fun x hx y hy e => h.injOn_pow hx hy e
  have hm : ∀ x, x ^ c = 1 → ((Finset.range c).val.map (ζ ^ ·)).count x = 1 := fun x hx => by
    obtain ⟨i, hi, e⟩ := h.eq_pow_of_pow_eq_one hx
    exact Multiset.count_eq_one_of_mem hn (Multiset.mem_map.2 ⟨i, by simpa using hi, e⟩)
  refine ⟨_, ζ, h, hm 1 (one_pow c), hm ζ h.pow_eq_one, fun a ha => ?_, fun n => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    rw [norm_pow, h.norm'_eq_one (by omega), one_pow]
  · rw [psm, Multiset.map_map]
    show ∑ i ∈ Finset.range c, (ζ ^ i) ^ n = _
    simp only [← pow_mul, mul_comm _ n]
    simp only [pow_mul]
    split_ifs with e
    · simp [(h.pow_eq_one_iff_dvd n).2 e]
    · rw [geom_sum_eq fun e' => e ((h.pow_eq_one_iff_dvd n).1 e'), ← pow_mul, mul_comm, pow_mul, h.pow_eq_one]; simp
end PadicSections.G.FunctionFieldLanglands.MonodromyRootsOfUnity
