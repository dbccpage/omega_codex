import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DistinguishedPolynomialComparison
open ArtinAllFields ArtinAllFields.Gal
variable {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) {up : Bool}

theorem isUni_one : IsUni up (1 : Mat n R) :=
  ⟨mem_tri.2 fun i l o => Matrix.one_apply_ne fun e => by subst e; cases up <;> simp [Out] at o, fun _ => Matrix.one_apply_eq _⟩

theorem tri_of_inverse (ht : ∀ j, t j ∈ Ring.jacobson R) {x z : Mat n R} (hx : x ∈ tri n R up) (l : triangularAlgebraMul t z x = 1)
    (r : triangularAlgebraMul t x z = 1) : z ∈ tri n R up := by
  have u : IsUnit (Ot.of t z) := ⟨⟨_, Ot.of t x, by rw [← Ot.of_algebraMul, l, Ot.of_one], by rw [← Ot.of_algebraMul, r, Ot.of_one]⟩, rfl⟩
  obtain ⟨k, hk, w, hw, e⟩ := exists_luDecomposition t ht up u
  have uk : IsUnit (Ot.of t k) := ⟨⟨_, Ot.of t (uinv t k),
    by rw [← Ot.of_algebraMul, show triangularAlgebraMul t k (uinv t k) = 1 from congrArg El.y (hk.uinv t).2.2, Ot.of_one],
    by rw [← Ot.of_algebraMul, show triangularAlgebraMul t (uinv t k) k = 1 from congrArg El.y (hk.uinv t).2.1, Ot.of_one]⟩, rfl⟩
  have uw : IsUnit (Ot.of t (triangularAlgebraMul t w x)) := by
    have : Ot.of t k * Ot.of t (triangularAlgebraMul t w x) = 1 := by rw [← Ot.of_algebraMul, ← orderMul_assoc, ← e, l, Ot.of_one]
    obtain ⟨v, hv⟩ := uk
    rw [← hv] at this
    exact ⟨v⁻¹, (Units.eq_inv_of_mul_eq_one_left (by simpa using this)).symm ▸ rfl⟩
  have := luDecomposition_unique t hk isUni_one (triangularAlgebraMul_mem_triangular t hw hx).1 isUni_one.1 uw
    (by rw [← orderMul_assoc, ← e, l, one_orderMul])
  rw [e, this, one_orderMul]
  exact hw

theorem conj_flag (ht : ∀ j, t j ∈ Ring.jacobson R) {K : Mat n R} (hK : IsUni (!up) K) {b b' : El n R}
    (h₁ : groupLaw₂ t b b' = 1) (h₂ : groupLaw₂ t b' b = 1) :
    ∃ k, IsUni (!up) k ∧ ∀ X : El n R, (unipotentConj t K X).y ∈ tri n R up →
      (unipotentConj t k (groupLaw₂ t (groupLaw₂ t b X) b')).y ∈ tri n R up ∧
        (∀ i, (unipotentConj t k (groupLaw₂ t (groupLaw₂ t b X) b')).y i i = (unipotentConj t K X).y i i) ∧
        ((∀ i, (unipotentConj t K X).y i i = 1) → (unipotentConj t K X).e = 0 → (unipotentConj t k (groupLaw₂ t (groupLaw₂ t b X) b')).e = 0) := by
  have ub : IsUnit (Ot.of t (triangularAlgebraMul t b.y K)) := by
    rw [Ot.of_algebraMul]
    refine IsUnit.mul ⟨⟨_, Ot.of t b'.y, ?_, ?_⟩, rfl⟩ ⟨⟨_, Ot.of t (uinv t K), ?_, ?_⟩, rfl⟩
    · rw [← Ot.of_algebraMul, show triangularAlgebraMul t b.y b'.y = 1 from congrArg El.y h₁, Ot.of_one]
    · rw [← Ot.of_algebraMul, show triangularAlgebraMul t b'.y b.y = 1 from congrArg El.y h₂, Ot.of_one]
    · rw [← Ot.of_algebraMul, show triangularAlgebraMul t K (uinv t K) = 1 from congrArg El.y (hK.uinv t).2.2, Ot.of_one]
    · rw [← Ot.of_algebraMul, show triangularAlgebraMul t (uinv t K) K = 1 from congrArg El.y (hK.uinv t).2.1, Ot.of_one]
  obtain ⟨k, hk, β, hβ, e⟩ := exists_luDecomposition t ht up ub
  refine ⟨k, hk, fun X hX => ?_⟩
  let L := unipotentConj t K X
  let N := unipotentConj t k (groupLaw₂ t (groupLaw₂ t b X) b')
  let B := groupLaw₂ t (groupLaw₂ t ⟨uinv t k, 0⟩ b) ⟨K, 0⟩
  let B' := groupLaw₂ t (groupLaw₂ t ⟨uinv t K, 0⟩ b') ⟨k, 0⟩
  have K₁ := (hK.uinv t).2.1
  have K₂ := (hK.uinv t).2.2
  have k₁ := (hk.uinv t).2.1
  have k₂ := (hk.uinv t).2.2
  have cancel {a a' : El n R} (h : groupLaw₂ t a a' = 1) (c : El n R) : groupLaw₂ t a (groupLaw₂ t a' c) = c := by rw [← groupMul_assoc, h, one_groupMul]
  have BB : groupLaw₂ t B B' = 1 := by simp only [B, B', groupMul_assoc]; rw [cancel K₂, cancel h₁, k₁]
  have BB' : groupLaw₂ t B' B = 1 := by simp only [B, B', groupMul_assoc]; rw [cancel k₂, cancel h₂, K₁]
  have eN : N = groupLaw₂ t (groupLaw₂ t B L) B' := by
    simp only [N, L, B, B', unipotentConj, groupMul_assoc]; rw [cancel K₂, cancel K₂]
  have eB : B.y = β := by
    show triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) b.y) K = β
    rw [orderMul_assoc, e, ← orderMul_assoc, show triangularAlgebraMul t (uinv t k) k = 1 from congrArg El.y k₁, one_orderMul]
  have tB : B.y ∈ tri n R up := eB ▸ hβ
  have tB' : B'.y ∈ tri n R up := tri_of_inverse t ht tB (congrArg El.y BB') (congrArg El.y BB)
  have tBL := triangularAlgebraMul_mem_triangular t tB hX
  have tN : N.y ∈ tri n R up := by rw [eN]; exact (triangularAlgebraMul_mem_triangular t tBL.1 tB').1
  have dBB (i) : B.y i i * B'.y i i = 1 := by
    have := (triangularAlgebraMul_mem_triangular t tB tB').2 i
    rw [show triangularAlgebraMul t B.y B'.y = 1 from congrArg El.y BB] at this
    simpa using this.symm
  have dN (i) : N.y i i = L.y i i := by
    rw [eN]
    show triangularAlgebraMul t (triangularAlgebraMul t B.y L.y) B'.y i i = _
    rw [(triangularAlgebraMul_mem_triangular t tBL.1 tB').2, tBL.2]
    linear_combination L.y i i * dBB i
  refine ⟨tN, dN, fun d1 e0 => funext fun j => ?_⟩
  have mL : minor t j L.y = 1 := by rw [minor_tri t hX]; exact Finset.prod_eq_one fun i _ => d1 i
  have mN : minor t j N.y = 1 := by rw [minor_tri t tN]; exact Finset.prod_eq_one fun i _ => (dN i).trans (d1 i)
  have q : groupLaw₂ t N B = groupLaw₂ t B L := by rw [eN, groupMul_assoc, BB', groupMul_one]
  have qe := congrFun (congrArg El.e q) j
  simp only [groupLaw₂, defect_tri t tN tB, mL, mN, show L.e j = 0 from congrFun e0 j] at qe
  have ua := a_groupMul t B B' j
  rw [BB, a_one] at ua
  simp only [El.a] at ua
  show N.e j = 0
  rw [← sub_eq_zero]
  have d0 : defect t j B.y L.y = 0 := defect_tri t tB hX j
  linear_combination (minor t j B'.y * 1 - t j * B'.e j) * d0 + (minor t j B'.y - t j * B'.e j) * qe + N.e j * ua

end ArtinAllFieldsProofs.DistinguishedPolynomialComparison
