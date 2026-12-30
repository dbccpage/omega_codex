import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.Density
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.UniformLevel
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.Part01
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.MonodromyRankBound
open ComplexPowerSumRoots FrobeniusMeanData BaseChangeForAll
variable {E : Type} [Field E] {G : Type} [Group G]
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Φ : G →* Matrix ι ι E) (J : Matrix ι ι E)
def CommutesUpToScalar (g : G) (η : E) : Prop := Φ g * J = η • (J * Φ g)
variable {Φ J}
theorem CommutesUpToScalar.mul {g g' η η'} (h : CommutesUpToScalar Φ J g η) (h' : CommutesUpToScalar Φ J g' η') : CommutesUpToScalar Φ J (g * g') (η * η') := by
  rw [CommutesUpToScalar, map_mul, Matrix.mul_assoc, h', Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.smul_mul, smul_smul, mul_comm η, Matrix.mul_assoc]
theorem CommutesUpToScalar.pow {g η} (h : CommutesUpToScalar Φ J g η) (n : ℕ) : CommutesUpToScalar Φ J (g ^ n) (η ^ n) := by
  induction n with
  | zero => simp [CommutesUpToScalar]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem CommutesUpToScalar.inv {g η} (h : CommutesUpToScalar Φ J g η) (h0 : η ≠ 0) : CommutesUpToScalar Φ J g⁻¹ η⁻¹ := by
  have := congrArg (fun X => η⁻¹ • (Φ g⁻¹ * X * Φ g⁻¹)) h
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ h0, one_smul] at this
  rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one] at this
  exact this.symm
theorem CommutesUpToScalar.mul_pow_eq_pow_smul_pow_mul {g η} (h : CommutesUpToScalar Φ J g η) (n : ℕ) : Φ g * J ^ n = η ^ n • (J ^ n * Φ g) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_smul, smul_smul, pow_succ, Matrix.mul_assoc]
variable (Φ J) in
def CommutingStabilizer : Subgroup G where
  carrier := {g | CommutesUpToScalar Φ J g 1}
  one_mem' := by simp [CommutesUpToScalar]
  mul_mem' := fun h h' => by simpa using CommutesUpToScalar.mul h h'
  inv_mem' := fun h => by simpa using CommutesUpToScalar.inv h one_ne_zero
variable (Φ) in
theorem blk [CharZero E] {c : ℕ} (hc : 1 ≤ c) (hJ : J ^ c = 1) : ∃ (D : ℕ) (P : Matrix ι (Fin D) E) (P' : Matrix (Fin D) ι E), P' * P = 1 ∧
    (∀ x η, CommutesUpToScalar Φ J x η → η ≠ 1 → P' * Φ x * P = 0) ∧ (∀ x ∈ CommutingStabilizer Φ J, Φ x * P = P * (P' * Φ x * P) ∧ P' * Φ x = P' * Φ x * P * P') ∧
    ∀ g ζ, CommutesUpToScalar Φ J g ζ → IsPrimitiveRoot ζ c → ∀ m, (Φ (g ^ m)).trace = c * (P' * Φ (g ^ m) * P).trace := by
  have hc0 : (c : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set π : Matrix ι ι E := (c : E)⁻¹ • ∑ i ∈ Finset.range c, J ^ i with hπ
  have j1 : π * J = π := by
    have := geom_sum_mul J c
    rw [hJ, sub_self, mul_sub, mul_one, sub_eq_zero] at this
    rw [hπ, Matrix.smul_mul, this]
  have j2 : J * π = π := by
    have := mul_geom_sum J c
    rw [hJ, sub_self, sub_mul, one_mul, sub_eq_zero] at this
    rw [hπ, Matrix.mul_smul, this]
  have j3 : π * π = π := by
    have : ∀ i, π * J ^ i = π := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, ← Matrix.mul_assoc, ih, j1]
    conv_lhs => rw [hπ, Matrix.mul_smul, Matrix.mul_sum, ← hπ]
    simp only [this, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  obtain ⟨D, b, P, P', Q, Q', h1, -, h3, h4, h5⟩ := split (LinearMap.range π.mulVecLin)
  have p1 : π * P = P := by
    apply Matrix.mulVec_injective; ext1 x
    obtain ⟨y, hy : π *ᵥ y = _⟩ := h5 x
    rw [← mulVec_mulVec, ← hy, mulVec_mulVec, j3]
  have p2 : P * (P' * π) = π := by
    have : Q' * π = 0 := by
      apply Matrix.mulVec_injective; ext1 x
      rw [← mulVec_mulVec, (h4 (π *ᵥ x)).1 ⟨x, rfl⟩]; simp
    conv_rhs => rw [← Matrix.one_mul π, ← h3, Matrix.add_mul, Matrix.mul_assoc Q, this]
    simp [Matrix.mul_assoc]
  refine ⟨D, P, P' * π, by rw [Matrix.mul_assoc, p1, h1], fun x η hx hη => ?_, fun x hx => ?_, fun g ζ hg hζ m => ?_⟩
  · have e : P' * π * Φ x * P = η • (P' * π * Φ x * P) := by
      conv_lhs => rw [← p1, ← j2, Matrix.mul_assoc J π P, p1, j2, Matrix.mul_assoc _ (Φ x), ← Matrix.mul_assoc (Φ x), hx, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc P' π J, j1]
    have : (1 - η) • (P' * π * Φ x * P) = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hη.symm)
  · have e : Φ x * π = π * Φ x := by
      simp only [hπ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, CommutesUpToScalar.mul_pow_eq_pow_smul_pow_mul hx, one_pow, one_smul]
    constructor
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, p2, ← e, Matrix.mul_assoc, p1]
    · rw [Matrix.mul_assoc _ P, p2, Matrix.mul_assoc _ (Φ x), e, ← Matrix.mul_assoc, Matrix.mul_assoc P' π π, j3]
  · rw [trace_mul_cycle, p2, hπ, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_inv_cancel_left₀ hc0, Matrix.sum_mul, trace_sum,
      Finset.sum_eq_single 0 _ (by simp; omega), pow_zero, Matrix.one_mul]
    intro i hi h0
    have e : (J ^ i * Φ (g ^ m)).trace = ζ ^ i * (J ^ i * Φ (g ^ m)).trace := by
      have : g ^ m = g ^ m * g⁻¹ * g := by simp
      conv_lhs => rw [this, map_mul, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hg.mul_pow_eq_pow_smul_pow_mul, Matrix.smul_mul, trace_smul, Matrix.mul_assoc, ← map_mul]
      rw [show g * (g ^ m * g⁻¹) = g ^ m by group]; rfl
    have h1 := hζ.pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.1 hi)
    exact (mul_eq_zero.1 (by linear_combination e : (1 - ζ ^ i) * (J ^ i * Φ (g ^ m)).trace = 0)).resolve_left (sub_ne_zero.2 h1.symm)
end

section
variable {F L : Type} [Field F] [Field L] [Algebra F L]
def LiesInExtensionOfDegreeLe (F : Type) [Field F] [Algebra F L] (m : ℕ) (x : L) : Prop := ∃ K : IntermediateField F L, FiniteDimensional F K ∧ Module.finrank F K ≤ m ∧ x ∈ K
theorem LiesInExtensionOfDegreeLe.prod {ι : Type} (s : Finset ι) {m : ι → ℕ} {x : ι → L} (h : ∀ i, LiesInExtensionOfDegreeLe F (m i) (x i)) : LiesInExtensionOfDegreeLe F (∏ i ∈ s, m i) (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp, one_mem _⟩
  | insert a s ha ih =>
    obtain ⟨K, _, h1, h2⟩ := ih
    obtain ⟨K', _, h3, h4⟩ := h a
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨K' ⊔ K, inferInstance, (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul h3 h1), mul_mem (le_sup_left (a := K') h4) (le_sup_right (a := K') h2)⟩
theorem LiesInExtensionOfDegreeLe.le {m : ℕ} {x : L} (h : LiesInExtensionOfDegreeLe F m x) : (minpoly F x).natDegree ≤ m := by
  obtain ⟨K, _, h1, h2⟩ := h
  exact (IntermediateField.minpoly_eq (⟨x, h2⟩ : K) ▸ minpoly.natDegree_le (⟨x, h2⟩ : K)).trans h1
theorem LiesInExtensionOfDegreeLe.aux (K : Type) [Field K] [Algebra F K] [Algebra K L] [IsScalarTower F K L] [FiniteDimensional F K] (P : Polynomial K) (hP : P.Monic) {x : L}
    (h0 : Polynomial.aeval x P = 0) (u : ℤ) : LiesInExtensionOfDegreeLe F (Module.finrank F K * P.natDegree) (x ^ u) := by
  have hi : IsIntegral K x := ⟨_, hP, h0⟩
  have := IntermediateField.adjoin.finiteDimensional hi
  have h1 : FiniteDimensional F (IntermediateField.adjoin K {x}) := Module.Finite.trans K _
  refine ⟨(IntermediateField.adjoin K {x}).restrictScalars F, h1, ?_, zpow_mem (IntermediateField.mem_adjoin_simple_self K x) u⟩
  refine (Module.finrank_mul_finrank F K (IntermediateField.adjoin K {x})).symm.le.trans (Nat.mul_le_mul_left _ ?_)
  rw [IntermediateField.adjoin.finrank hi]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K x h0) hP.ne_zero
theorem LiesInExtensionOfDegreeLe.root (K : IntermediateField F L) [FiniteDimensional F K] {n : ℕ} (M : Matrix (Fin n) (Fin n) L) (hM : ∀ a b, M a b ∈ K) {x : L} (hx : x ∈ M.charpoly.roots) (u : ℤ) :
    LiesInExtensionOfDegreeLe F (Module.finrank F K * n) (x ^ u) := by
  let M₀ : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => ⟨M a b, hM a b⟩
  have h0 : Polynomial.aeval x M₀.charpoly = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← charpoly_map]; exact Polynomial.isRoot_of_mem_roots hx
  simpa using LiesInExtensionOfDegreeLe.aux (F := F) K _ (charpoly_monic M₀) h0 u
theorem common {ι X : Type} [Finite ι] (f : ι → X → L) (h : ∀ i, ∃ K : IntermediateField F L, FiniteDimensional F K ∧ ∀ x, f i x ∈ K) :
    ∃ K : IntermediateField F L, FiniteDimensional F K ∧ ∀ i x, f i x ∈ K := by
  choose K h1 h2 using h
  exact ⟨⨆ i, K i, inferInstance, fun i x => le_iSup K i (h2 i x)⟩
end

theorem slots {Y : Type} {M : ℕ} (Ψ : (Fin M → Y) → Prop) (S₁ S₂ : Set Y) (h : ∀ k y, y k ∈ S₁ → Ψ y → ∃ y' ∈ S₂, Ψ (Function.update y k y'))
    (y : Fin M → Y) (hy : ∀ k, y k ∈ S₁) (h0 : Ψ y) : ∃ y, (∀ k, y k ∈ S₂) ∧ Ψ y := by
  have : ∀ t : Finset (Fin M), ∃ y, (∀ k ∈ t, y k ∈ S₂) ∧ (∀ k ∉ t, y k ∈ S₁) ∧ Ψ y := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨y, by simp, fun k _ => hy k, h0⟩
    | insert a t ha ih =>
      obtain ⟨y, h1, h2, h3⟩ := ih
      obtain ⟨y', h4, h5⟩ := h a y (h2 a ha) h3
      refine ⟨_, fun k hk => ?_, fun k hk => ?_, h5⟩
      · by_cases e : k = a
        · subst e; simpa using h4
        · rw [Function.update_of_ne e]; exact h1 k ((Finset.mem_insert.1 hk).resolve_left e)
      · rw [Finset.mem_insert, not_or] at hk
        rw [Function.update_of_ne hk.1]; exact h2 k hk.2
  obtain ⟨y, h1, -, h3⟩ := this Finset.univ
  exact ⟨y, fun k => h1 k (Finset.mem_univ k), h3⟩
theorem enum [IsAlgClosed E] {n : ℕ} {M M' : Matrix (Fin n) (Fin n) E} (h : M * M' = 1) : ∃ α : Fin n → Eˣ, M.charpoly.roots = Finset.univ.val.map fun a => (α a : E) := by
  have hc : M.charpoly.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree]; simp
  have h0 := zero_notMem h
  generalize M.charpoly.roots = A at hc h0
  induction A using Quotient.inductionOn with
  | h l =>
    clear h M M'
    obtain rfl : l.length = n := hc
    exact ⟨fun a => Units.mk0 (l.get a) fun e => h0 (e ▸ List.get_mem l a), by simp⟩
theorem rank {n k : ℕ} {d c : Fin n → ℕ} (hc : ∀ o, 1 ≤ c o) (N : Subgroup G) (Φ : (o : Fin n) → G →* Matrix (Fin (d o)) (Fin (d o)) E) (o : Fin n)
    (h : Module.finrank E (SubgroupIntertwiners N (LarsenMatrixCoefficients.wd Φ fun _ : Fin k => o) (LarsenMatrixCoefficients.wd Φ fun _ : Fin k => o)) = cnt c fun _ : Fin k => o) : k.factorial ≤ d o ^ (2 * k) := by
  have h1 := Submodule.finrank_le (SubgroupIntertwiners N (LarsenMatrixCoefficients.wd Φ fun _ : Fin k => o) (LarsenMatrixCoefficients.wd Φ fun _ : Fin k => o))
  rw [h, Module.finrank_matrix] at h1
  refine le_trans ?_ (h1.trans (by simp [two_mul, pow_add]))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (fun _ => ⟨0, hc o⟩, fun _ => ⟨0, hc o⟩)))
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (by intro _; rfl)), Nat.card_perm]; simp
end PadicSections.G.FunctionFieldLanglands.MonodromyRankBound
