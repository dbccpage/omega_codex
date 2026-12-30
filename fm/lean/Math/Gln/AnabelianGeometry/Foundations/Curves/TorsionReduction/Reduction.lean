import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.NonvanishingDenominator
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.NegativeDegree
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def TorsionKernelOfReductionTrivial : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (m : ℕ) (A : C.Dv), IsAlgClosedFiniteTrdeg L → s.IsSpecializationOver L → (∀ a b, s.SpecializesTo₂ a b → b ∈ L) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → ¬ p ∣ m → A ∈ B.DegreeZeroDivisors Ω C.F → Finsupp.mapDomain rp A = 0 →
    m • A ∈ B.Prin Ω C.F → A ∈ B.Prin Ω C.F

theorem mapDomain_eq_self_of_fixed_support {α : Type} (f : α → α) (D : α →₀ ℤ) (h : ∀ v ∈ D.support, f v = v) :
    Finsupp.mapDomain f D = D := by
  exact (Finsupp.mapDomain_congr h).trans Finsupp.mapDomain_id

theorem jacobianTwelfthClause_of_reductionTrivial (hH : TorsionKernelOfReductionTrivial) (hJ8 : J8) (hJ8L : J8L) (hJR : CurveWithFormFifthStatement) (hJc : PlaceDivisorTwelfthStatement)
    (hJ5 : J5) : JacobianTwelfthClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC L m X hL hpm hX hfl
  have hF : B.IsFunField Ω C.F := hC.1
  have : IsAlgClosed Ω := hUm.2.2.1
  have hk : k0 K k Ω ≤ L := baseFixedField_le_of_closed hUm L hL
  obtain ⟨s, hs1, hs2⟩ := ringHomExtendsToSpecialization_holds Ω L.toSubalgebra.toSubring L.toSubfield
    L.toSubalgebra.toSubring.subtype (by exact hL.1) (fun a => a.2)
  have hsL : s.IsSpecializationOver L := fun c hc => hs1 ⟨c, hc⟩
  have hs0 : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  obtain ⟨u, rd, rp, hRj⟩ := hJR p K k Ω hp hUm C hC s hs0
  have h8 := hJ8 p K k Ω hp hUm C hC s u rd rp hs0 hRj
  have hfix : ∀ V, C.IsRationalPointOver L V → rp V = V := fun V hV => h8.2.1 L V hsL hL hV
  have hpt : ∀ V, C.IsRationalPointOver L (rp V) := fun V => h8.2.2 L V hL hs2
  have hmX : m • X ∈ B.DegreeZeroDivisors Ω C.F := AddSubgroup.nsmul_mem _ hX m
  obtain ⟨y, hy, hyL⟩ := hJc p K k Ω hp hUm C hC L (m • X) hL hmX hfl
  have hmdy : Finsupp.mapDomain rp y ∈ B.Prin Ω C.F := (hJ8L p K k Ω hp hUm C hC s u rd rp hs0 hRj).1 y hy
  have e1 : Finsupp.mapDomain rp (m • X + y) = m • X + y :=
    mapDomain_eq_self_of_fixed_support rp _ fun V hV => hfix V (hyL V hV)
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul] at e1
  have hmA : m • (X - Finsupp.mapDomain rp X) ∈ B.Prin Ω C.F := by
    have : m • (X - Finsupp.mapDomain rp X) = Finsupp.mapDomain rp y - y := by
      rw [smul_sub, sub_eq_sub_iff_add_eq_add, ← e1, add_comm]
    rw [this]; exact sub_mem hmdy hy
  have hdeg : ∀ D : C.Dv, B.HDiv.deg (Finsupp.mapDomain rp D) = B.HDiv.deg D := by
    intro D
    rw [DivisorDegreeRank.divisor_deg_eq_sum_coeff hF, DivisorDegreeRank.divisor_deg_eq_sum_coeff hF,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  have hmd0 : Finsupp.mapDomain rp X ∈ B.DegreeZeroDivisors Ω C.F := (hdeg X).trans hX
  have hA0 : X - Finsupp.mapDomain rp X ∈ B.DegreeZeroDivisors Ω C.F := sub_mem hX hmd0
  have hmdA : Finsupp.mapDomain rp (X - Finsupp.mapDomain rp X) = 0 := by
    rw [Finsupp.mapDomain_sub, ← Finsupp.mapDomain_comp,
      Finsupp.mapDomain_congr (f := rp ∘ rp) (g := rp) (fun V _ => hfix (rp V) (hpt V)), sub_self]
  have hAP := hH p K k Ω hp hUm C hC L s u rd rp m _ hL hsL hs2 hRj hpm hA0 hmdA hmA
  have hYL : ∀ V ∈ (Finsupp.mapDomain rp X).support, C.IsRationalPointOver L V := by
    intro V hV
    obtain ⟨W, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hV)
    exact hpt W
  have hflY : C.fl (Finsupp.mapDomain rp X) ≤ L :=
    ((Jp_of_Cf laurentExpansion_Cf_holds) p K k Ω hp hUm C hC L _ hYL).2.2 hmd0
  have h5 := ((hJ5 p K k Ω hp hUm C hC L _ _ hmd0 hmd0).2.1 _ hAP).1
  rw [add_sub_cancel] at h5
  rw [h5]; exact hflY

end PadicSections.G.ThetaVarieties
