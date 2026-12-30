import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.ExistenceStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismMultiples.Lemmas
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Data
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction

noncomputable section

open Classical

namespace PadicSections.G.ModelCopyExistence

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem k0_eq_bot (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] :
    k0 k k Ω = (⊥ : IntermediateField k Ω) := by
  ext x
  rw [IntermediateField.mem_bot]
  exact Iff.rfl

theorem modelOfIrreducibleSub_of (hKp : PlaceDivisorFunctionFieldClause) (hSp0 : RingHomExtendsToSpecialization) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) (hJ8L : J8L) :
    PadicSections.G.ModelCopyAndTwist.ExistsModelCopy := by
  intro p k Ω _ _ _ hp hU C hC
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have : IsAlgClosed Ω := hU.2.2.1
  have : CharP k p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨κ₀, hκd, hκℓ⟩ := hKp p Ω C.F C.g hp inferInstance inferInstance hC.1 hC.2.1
  have hCl := Lemmas₃.cl0_holds p k Ω hU
  obtain ⟨s, hs1, hs2⟩ := hSp0 Ω (k0 k k Ω).toSubfield.toSubring (k0 k k Ω).toSubfield
    (k0 k k Ω).toSubfield.toSubring.subtype hCl.1 (fun a => a.2)
  have hsOv : s.IsSpecializationOver (k0 k k Ω) := fun c hc => hs1 ⟨c, hc⟩
  obtain ⟨u, rd, rp, hRj⟩ := hJR p k k Ω hp hU C hC s hsOv
  have hpt : ∀ V, C.IsRationalPointOver ⊥ (rp V) := fun V => by
    rw [← k0_eq_bot]
    exact (hJ8 p k k Ω hp hU C hC s u rd rp hsOv hRj).2.2 (k0 k k Ω) V hCl hs2
  have hle := (hJ8L p k k Ω hp hU C hC s u rd rp hsOv hRj).2.1
  let κ' : C.Dv := Finsupp.mapDomain rp κ₀
  have hdeg' : B.HDiv.deg κ' = (C.g : ℤ) - 1 := by
    rw [PadicSections.G.JacobianThetaData.deg_map C hC.1 rp κ₀, hκd]
  have h2 : Finsupp.mapDomain rp (2 • κ₀) = 2 • κ' := by
    rw [two_nsmul, two_nsmul, Finsupp.mapDomain_add]
  have hge : C.g ≤ C.ℓ (2 • κ') := by
    have := hle (2 • κ₀)
    rw [h2] at this
    unfold Cv.ℓ at this
    rw [hκℓ] at this
    exact this
  have hleg : C.ℓ (2 • κ') ≤ C.g := by
    let X : C.Dv := 2 • κ' + Finsupp.single C.inf 1
    have hinf : C.inf.deg = 1 := PadicSections.V.CPDeg1_main Ω C.F hC.1 C.inf
    have hXd : B.HDiv.deg X = 2 * (C.g : ℤ) - 1 := by
      rw [PadicSections.G.RiemannRochInterpolation.deg_add]
      have h3 : B.HDiv.deg (2 • κ') = 2 * B.HDiv.deg κ' := by
        rw [two_nsmul, PadicSections.G.RiemannRochInterpolation.deg_add]; ring
      have h4 : B.HDiv.deg (Finsupp.single C.inf (1 : ℤ)) = 1 := by
        unfold B.HDiv.deg
        rw [Finsupp.sum_single_index (by simp), hinf]; simp
      rw [h3, h4, hdeg']; ring
    have hrr := PadicSections.G.RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hC.1 hC.2.1 (X := X) (by rw [hXd]; linarith)
    have hsub : B.LSp (2 • κ') ≤ B.LSp X :=
      PadicSections.G.RiemannRochInterpolation.riemannRochSpace_mono (le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one))
    have hfin : FiniteDimensional Ω (B.LSp X) := (hC.2.1.1 X).1
    have h5 := Submodule.finrank_mono hsub
    unfold Cv.ℓ
    rw [hXd] at hrr
    omega
  refine ⟨{ C with κ := κ' }, AlgHom.id Ω C.F, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2', h3, h4, h5, h6, h7, h8, -, -, h11⟩ := hC
    refine ⟨h1, h2', h3, h4, h5, h6, h7, h8, fun V hV => ?_, hdeg', h11⟩
    have hV' := Finsupp.mapDomain_support hV
    rw [Finset.mem_image] at hV'
    obtain ⟨V₀, -, rfl⟩ := hV'
    exact hpt V₀
  · exact le_antisymm hleg hge
  · refine ⟨fun σ _ f => rfl, fun x => ⟨fun _ => ⟨x, by simp⟩, fun _ => ⟨x, rfl⟩⟩⟩

end PadicSections.G.ModelCopyExistence
