import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.BlockEquations
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

variable (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (hjn : j < n)
  (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
  (z : Fin r × Fin (n - j - 1) → Q.x.K)

theorem E2_apply (a : Fin (n - r)) (c : Fin r) :
    E2 Q (n := n) (r := r) (j := j) a c = if a.val = n - 2 * r + c.val ∧ j + r - n ≤ c.val then 2 * Q.δv else 0 := by
  simp only [E2, Matrix.smul_apply, QL.up, Matrix.map_apply, Matrix.of_apply, QL.eJ, smul_eq_mul]
  split_ifs <;> simp

include hrj in
theorem sum_lowerRightBlock_mul_toBlocks_eq_E2 (a : Fin (n - r)) (c : Fin r) :
    ∑ b, OrbitalSectionLowerRightBlock Q h X yd yk a b * (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ b c =
      E2 Q (n := n) (r := r) (j := j) a c - 2 * OrbitalSectionLowerLeftBlock Q h X yd yk a c := by
  have := congrFun (congrFun (eqs Q h hrj X yd yk z).2.1 a) c
  rw [Matrix.mul_apply] at this
  rw [this, Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul]; norm_num

include hrj in
theorem sum_lowerRightBlock_mul_sub_eq_sigma (a b : Fin (n - r)) :
    ∑ k, OrbitalSectionLowerRightBlock Q h X yd yk a k * ((OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₂ -
      HMul.hMul (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ (Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z))) k b = Q.σ (OrbitalSectionLowerRightBlock Q h X yd yk a b) := by
  have := congrFun (congrFun (eqs Q h hrj X yd yk z).2.2 a) b
  rw [Matrix.mul_apply] at this
  exact this

include hrj in
theorem e1_apply (i c : Fin r) :
    (OrbitalReindexedPoint Q h X yd yk z).toBlocks₁₁ i c + ∑ b, OrbitalUnipotentUpperRightBlock Q h z i b * (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ b c =
      if i = c then 1 else 0 := by
  have := congrFun (congrFun (eqs Q h hrj X yd yk z).1 i) c
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at this
  exact this

theorem sum_Y (a : Fin (n - r)) (f : Fin (n - r) → Q.x.K) (b0 : Fin (n - r)) (hab : a ≤ b0)
    (hf : ∀ b, b0 < b → f b = 0) :
    ∑ b, OrbitalSectionLowerRightBlock Q h X yd yk a b * f b = ∑ b ∈ Finset.Icc a b0, OrbitalSectionLowerRightBlock Q h X yd yk a b * f b := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Icc a b0))]
  intro b _ hb
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hb
  rcases hb with hb | hb
  · rw [orbitalSectionLowerRightBlock_apply, if_neg (fun e => by subst e; exact lt_irrefl _ hb), dif_neg (fun e => lt_asymm e hb), zero_mul]
  · rw [hf b hb, mul_zero]

include hrj h2 in
theorem D_low : ∀ (d : ℕ) (a : Fin (n - r)), n - r - a.val = d → j - r ≤ a.val → ∀ c : Fin r,
    (n - 2 * r + c.val < a.val ∨ c.val < j + r - n) → (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ a c = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a hd ha c hc
  have e := sum_lowerRightBlock_mul_toBlocks_eq_E2 Q h hrj X yd yk z a c
  rw [sum_Y Q h X yd yk a _ a le_rfl (fun b hb => ih (n - r - b.val) (by have := Fin.lt_def.1 hb; have := b.isLt; omega) b rfl
    (by have := Fin.lt_def.1 hb; omega) c (by have := Fin.lt_def.1 hb; omega))] at e
  rw [Finset.Icc_self, Finset.sum_singleton, orbitalSectionLowerRightBlock_apply_self, one_mul, E2_apply, if_neg (by omega), orbitalSectionLowerLeftBlock_apply,
    dif_neg (by omega)] at e
  rw [e]; ring

include hrj h2 in
theorem D_diag (c : Fin r) (hc : j + r - n ≤ c.val) :
    (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ ⟨n - 2 * r + c.val, by omega⟩ c = 2 * Q.δv := by
  have e := sum_lowerRightBlock_mul_toBlocks_eq_E2 Q h hrj X yd yk z ⟨n - 2 * r + c.val, by omega⟩ c
  rw [sum_Y Q h X yd yk _ _ _ le_rfl (fun b hb => D_low Q h hrj h2 X yd yk z _ b rfl
    (by have := Fin.lt_def.1 hb; simp at this; omega) c (by have := Fin.lt_def.1 hb; simp at this; omega))] at e
  rw [Finset.Icc_self, Finset.sum_singleton, orbitalSectionLowerRightBlock_apply_self, one_mul, E2_apply, if_pos ⟨rfl, hc⟩, orbitalSectionLowerLeftBlock_apply,
    dif_neg (by simp; omega)] at e
  rw [e]; ring

def Rb : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K :=
  (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₂ - HMul.hMul (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ (Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z))

include hrj in
theorem R_tri : ∀ (d : ℕ) (a : Fin (n - r)), n - r - a.val = d → ∀ b : Fin (n - r), b ≤ a →
    Rb Q h X yd yk z a b = if b = a then 1 else 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a hd b hba
  have e := sum_lowerRightBlock_mul_sub_eq_sigma Q h hrj X yd yk z a b
  rw [show ((OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₂ - HMul.hMul (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ (Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z))) =
    Rb Q h X yd yk z from rfl] at e
  rw [sum_Y Q h X yd yk a _ a le_rfl (fun k hk => by
    rw [ih (n - r - k.val) (by have := Fin.lt_def.1 hk; have := k.isLt; omega) k rfl b (le_of_lt (lt_of_le_of_lt hba hk)),
      if_neg (fun e => by subst e; exact absurd hk (not_lt.2 hba))])] at e
  rw [Finset.Icc_self, Finset.sum_singleton, orbitalSectionLowerRightBlock_apply_self, one_mul] at e
  rw [e, orbitalSectionLowerRightBlock_apply]
  rcases eq_or_lt_of_le hba with hb | hb
  · subst hb; simp [map_one]
  · rw [if_neg (fun e => by subst e; exact lt_irrefl _ hb), dif_neg (fun e => lt_asymm e hb), if_neg (ne_of_lt hb), map_zero]

end ArtinGaloisProofs.InertOrbitalIntegrability
