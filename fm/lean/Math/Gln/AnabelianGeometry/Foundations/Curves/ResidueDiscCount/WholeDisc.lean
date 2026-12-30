import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.WholeDiscStatements
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.FiniteFibres
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section DV
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem exists_isDivOf_of_ne_zero₂ [IsAlgClosed k] (hF : IsFunField k L) {f : L} (hf : f ≠ 0) : ∃ D : HDiv k L, IsDivOf k L f D := by
  obtain ⟨x, hx, halg⟩ := hF.2.1
  letI : Algebra (RatFunc k) L := (PadicSections.V.CPBase_lift hx).toRingHom.toAlgebra
  haveI : IsScalarTower k (RatFunc k) L :=
    IsScalarTower.of_algebraMap_eq fun c => ((PadicSections.V.CPBase_lift hx).commutes c).symm
  haveI : FiniteDimensional (RatFunc k) L := PadicSections.V.CPBase_findim hF (PadicSections.V.CPBase_lift_X hx) halg
  exact PadicSections.V.CPBase_div (k := k) (F := L) f hf

theorem isDivOf_mul_add₉ {f g : L} {D D' : HDiv k L} (hf : IsDivOf k L f D) (hg : IsDivOf k L g D') :
    IsDivOf k L (f * g) (D + D') := by
  intro W t ht
  have h0 : W.1.valuation t ≠ 0 := Voc_unif_ne_zero W ht
  rw [map_mul, hf W t ht, hg W t ht, Finsupp.add_apply, zpow_add₀ h0]

theorem isDivOf_inv_neg₆ {f : L} {D : HDiv k L} (hf : IsDivOf k L f D) : IsDivOf k L f⁻¹ (-D) := by
  intro W t ht
  rw [map_inv₀, hf W t ht, Finsupp.neg_apply, zpow_neg]

theorem divisor_sum_ite_add (φ : HPlace k L → Prop) (D D' : HDiv k L) :
    ((D + D').sum fun Q m => if φ Q then m else 0) =
      (D.sum fun Q m => if φ Q then m else 0) + D'.sum fun Q m => if φ Q then m else 0 := by
  apply Finsupp.sum_add_index'
  · intro Q; simp
  · intro Q m1 m2; split_ifs <;> simp

theorem divisor_sum_ite_neg (φ : HPlace k L → Prop) (D : HDiv k L) :
    ((-D).sum fun Q m => if φ Q then m else 0) = -(D.sum fun Q m => if φ Q then m else 0) := by
  rw [Finsupp.sum_neg_index (by intro Q; simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  simp only
  split_ifs <;> simp

end DV

section WR
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F)

theorem mem_and_valuation_eq_one_of_red_ne_zero (i : Fin M.n) {x : F} (h : M.red i x ≠ 0) : x ∈ M.V i ∧ (M.V i).valuation x = 1 := by
  have hx : x ∈ M.V i := by
    by_contra hx; apply h; rw [GaussModel.red, dif_neg hx]
  refine ⟨hx, ?_⟩
  rw [gaussModel_red_eq_residue M i hx] at h
  haveI := (M.rd i).2.1
  have hu : IsUnit (⟨x, hx⟩ : M.V i) := isUnit_of_map_unit (M.R i) _ (Ne.isUnit h)
  exact ((M.V i).valuation_eq_one_iff ⟨x, hx⟩).1 hu

theorem mem_and_red_eq_one_of_valuation_sub_one_lt₂ (i : Fin M.n) {y : F} (h : (M.V i).valuation (y - 1) < 1) :
    y ∈ M.V i ∧ M.red i y = 1 := by
  have h1 : y - 1 ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 h.le
  have hy : y ∈ M.V i := by simpa using add_mem h1 (M.V i).one_mem
  refine ⟨hy, ?_⟩
  haveI := (M.rd i).2.1
  have hnu : ¬ IsUnit (⟨y - 1, h1⟩ : M.V i) := by
    intro hu; exact (ne_of_lt h) (((M.V i).valuation_eq_one_iff _).1 hu)
  have h0 : M.R i ⟨y - 1, h1⟩ = 0 := by
    by_contra hne; exact hnu (isUnit_of_map_unit (M.R i) _ (Ne.isUnit hne))
  have e : (⟨y - 1, h1⟩ : M.V i) = ⟨y, hy⟩ - 1 := rfl
  rw [e, map_sub, map_one, sub_eq_zero] at h0
  rw [gaussModel_red_eq_residue M i hy, h0]

theorem wholeDiscIdentity_of_normOne (hU : WholeDiscIdentityNormOne) (hB : ExistsApproximateInverseConstants) : WholeDiscIdentity := by
  intro l _ Ω κ F _ _ _ _ b M hsep a E cc E' c hD hD'
  haveI : IsAlgClosed Ω := b.ok.1.1
  have hcc : ∀ i, cc i ≠ 0 := by
    intro i h0; apply (hD' i).1; rw [h0, map_zero, zero_mul, gaussModel_red_eq_residue M i (M.V i).zero_mem]
    exact (M.R i).map_zero
  obtain ⟨β, hβ0, hβV, hβs⟩ := hB l Ω κ F b M cc hcc
  obtain ⟨Eb, hEb⟩ := exists_isDivOf_of_ne_zero₂ M.ff.1 hβ0
  have hred : ∀ i, M.red i (a * β⁻¹) = M.red i (algebraMap Ω F (cc i) * a) := by
    intro i
    obtain ⟨h1, h2⟩ := mem_and_valuation_eq_one_of_red_ne_zero M i (hD' i).1
    obtain ⟨h3, h4⟩ := mem_and_red_eq_one_of_valuation_sub_one_lt₂ M i (hβV i)
    have hc0 : algebraMap Ω F (cc i) ≠ 0 := (_root_.map_ne_zero _).2 (hcc i)
    have hv : (M.V i).valuation (algebraMap Ω F (cc i) * β) = 1 := by
      have e : algebraMap Ω F (cc i) * β = 1 + (algebraMap Ω F (cc i) * β - 1) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hβV i), map_one]
    have hinv : (algebraMap Ω F (cc i) * β)⁻¹ ∈ M.V i :=
      ((M.V i).valuation_le_one_iff _).1 (by rw [map_inv₀, hv, inv_one])
    have hredinv : M.red i (algebraMap Ω F (cc i) * β)⁻¹ = 1 := by
      have hm := gaussModel_red_mul M i h3 hinv
      rw [mul_inv_cancel₀ (mul_ne_zero hc0 hβ0), h4, one_mul, gaussModel_red_eq_residue M i (M.V i).one_mem] at hm
      rw [← hm]; exact (M.R i).map_one
    have e2 : a * β⁻¹ = (algebraMap Ω F (cc i) * a) * (algebraMap Ω F (cc i) * β)⁻¹ := by
      field_simp
    rw [e2, gaussModel_red_mul M i h1 hinv, hredinv, mul_one]
  have hVa : ∀ i, (M.V i).valuation (a * β⁻¹) = 1 := by
    intro i
    have h := (mem_and_valuation_eq_one_of_red_ne_zero M i (by rw [hred i]; exact (hD' i).1)).2
    exact h
  have hE2 : ArtinSchreierPicard.IsPrincipalDivisorOf (a * β⁻¹) (E + -Eb) := ⟨mul_ne_zero hD.1 (inv_ne_zero hβ0), isDivOf_mul_add₉ hD.2 (isDivOf_inv_neg₆ hEb)⟩
  have hD2 : ∀ i, ArtinSchreierPicard.IsPrincipalDivisorOf (M.red i (a * β⁻¹)) (E' i) := fun i => by rw [hred i]; exact hD' i
  have key := hU l Ω κ F b M hsep (a * β⁻¹) (E + -Eb) E' c hVa hE2 hD2
  rw [divisor_sum_ite_add, divisor_sum_ite_neg, hβs Eb c ⟨hβ0, hEb⟩, neg_zero, add_zero] at key
  exact key

end WR

end PadicSections.G.LocalCurveModels
