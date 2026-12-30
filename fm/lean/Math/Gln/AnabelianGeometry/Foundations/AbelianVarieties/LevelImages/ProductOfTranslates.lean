import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.PowerEigenSection
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductOfTranslates.SectionsAvoidZeros

noncomputable section

open Classical

namespace PadicSections.G.SectionProductEigenvector

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ThetaTransformationLaws

variable {p h : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {ι : Type}

theorem galoisFixed_sum {L : IntermediateField K Ω} (s : Finset ι) (B : ι → T.M) (hB : ∀ i, T.IsFixedOverSubfield L (B i)) :
    T.IsFixedOverSubfield L (∑ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fun σ _ => smul_zero σ
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact PadicSections.G.GaloisMultiplierEven.galoisFixed_add₅ T (hB a) ih

theorem chi_sum_right {y : T.M} (hy : y ∈ T.Λ) (s : Finset ι) (B : ι → T.M) :
    T.χx y (∑ i ∈ s, B i) = ∏ i ∈ s, T.χx y (B i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    have := chi_add_right T hy 0 0
    rw [add_zero] at this
    have h0 := chi_ne_zero T y 0
    field_simp at this
    exact this.symm
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add_right T hy, ih]

theorem prod_sec (hS0a : S0a) (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {ν : ℕ} {A : T.M} {f : T.M → Ω} (hν : 2 ≤ ν)
    (hA : T.IsFixedOverSubfield L A) (hf : f ∈ T.Sec L ν A) (B : ι → T.M) (hB : ∀ i, T.IsFixedOverSubfield L (B i))
    (s : Finset ι) (hs : s.Nonempty) :
    (fun Y => ∏ i ∈ s, f (Y + B i)) ∈ T.Sec L (s.card * ν) (s.card • A + ν • ∑ i ∈ s, B i) := by
  have one : ∀ i, (fun Y => f (Y + B i)) ∈ T.Sec L ν (A + ν • B i) := fun i =>
    ((hS0c p K k Ω hp hU h T hT L hL).1 ν A (B i) f hν hA (hB i) hf).1
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using one a
  | cons a s ha hs ih =>
    have e1 : (fun Y => ∏ i ∈ Finset.cons a s ha, f (Y + B i)) =
        (fun Y => f (Y + B a)) * fun Y => ∏ i ∈ s, f (Y + B i) := by
      funext Y; rw [Pi.mul_apply, Finset.prod_cons]
    have e2 : (Finset.cons a s ha).card * ν = ν + s.card * ν := by
      rw [Finset.card_cons]; ring
    have e3 : (Finset.cons a s ha).card • A + ν • ∑ i ∈ Finset.cons a s ha, B i =
        (A + ν • B a) + (s.card • A + ν • ∑ i ∈ s, B i) := by
      rw [Finset.card_cons, Finset.sum_cons, succ_nsmul, smul_add]; abel
    rw [e1, e2, e3]
    have h2 : 2 ≤ s.card * ν := le_trans hν (Nat.le_mul_of_pos_left ν hs.card_pos)
    exact (hS0a p K k Ω hp hU h T hT L hL).2.1 ν (s.card * ν) _ _ _ _ hν h2
      (PadicSections.G.GaloisMultiplierEven.galoisFixed_add₅ T hA (PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T (hB a) ν))
      (PadicSections.G.GaloisMultiplierEven.galoisFixed_add₅ T (PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hA _)
        (PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T (galoisFixed_sum s B hB) ν)) (one a) ih

theorem prod_eig {ν : ℕ} {w : T.M} (hw : ν • w ∈ T.Λ) {f : T.M → Ω} {a : Ω}
    (ha : T.Tr ν w f = a • f) (B : ι → T.M) (s : Finset ι) (hs0 : ∑ i ∈ s, B i = 0) :
    T.Tr (s.card * ν) w (fun Y => ∏ i ∈ s, f (Y + B i)) =
      a ^ s.card • fun Y => ∏ i ∈ s, f (Y + B i) := by
  funext X
  have one : ∀ Z, f (Z + w) = a * f Z * T.χx (ν • w) Z := fun Z => by
    have hZ := congrFun ha Z
    simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul] at hZ
    rw [← hZ]; field_simp [chi_ne_zero T (ν • w) Z]
  simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul]
  have e : ∏ i ∈ s, f (X + w + B i) =
      (a * T.χx (ν • w) X) ^ s.card * (∏ i ∈ s, T.χx (ν • w) (B i)) * ∏ i ∈ s, f (X + B i) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show X + w + B i = (X + B i) + w by abel, one, chi_add_right T hw]; ring
  rw [e, ← chi_sum_right hw s B, hs0, mul_smul, chi_nsmul_left T hw, mul_pow]
  have h0 : T.χx (ν • w) (0 : T.M) = 1 := by
    have := chi_sum_right (T := T) hw (∅ : Finset ι) B
    simpa using this
  rw [h0]
  have h1 := pow_ne_zero s.card (chi_ne_zero T (ν • w) X)
  field_simp

end PadicSections.G.SectionProductEigenvector
