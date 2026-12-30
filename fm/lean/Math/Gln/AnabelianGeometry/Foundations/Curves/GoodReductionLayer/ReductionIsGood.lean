import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionLayer.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.ResidueFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Main
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.SeparatingElement
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree

noncomputable section

namespace PadicSections
namespace G

open B

theorem layerReductionIsGood_holds : LayerReductionIsGood := by
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfg S hC hG O hO hIn W hW N hN hr
  obtain ⟨h, hns⟩ := hr
  set w := W.comap N.val.toRingHom
  let _ : Algebra k₁ N := (grdOneIota (k₁ := k₁) N).toAlgebra
  have : IsScalarTower k₁ L N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hNF : IsFunField k₁ N :=
    ConstantExtensionFunctionField.funField (ka := k₁) (E := L) (E₁ := N) (c := k₁) (k := k₁) (L := N) hC.1
      (AlgHom.id k₁ N) (by
        rw [eq_top_iff]
        intro x _
        exact Algebra.subset_adjoin ⟨x, rfl⟩)
  have hcomap : w.comap (algebraMap k₁ N) = O := by
    ext c
    exact h c
  have hy : ∃ y ∈ w, ∀ c ∈ O, w.valuation (y - algebraMap k₁ N c) = 1 := by
    by_contra hc
    simp only [not_exists, not_and, not_forall] at hc
    apply hns
    intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨c, hcO, hv⟩ := hc (a : N) a.2
    refine ⟨IsLocalRing.residue O ⟨c, hcO⟩, ?_⟩
    have e1 : grdOneResHom (grdOneIota (k₁ := k₁) N) O w h (IsLocalRing.residue O ⟨c, hcO⟩) =
        IsLocalRing.residue w (grdOneLoc _ O w h ⟨c, hcO⟩) := by
      unfold grdOneResHom
      have := grdOneLoc_isLocalHom (grdOneIota (k₁ := k₁) N) O w h
      exact IsLocalRing.ResidueField.map_residue _ _
    rw [e1, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    have hle : w.valuation ((a : N) - algebraMap k₁ N c) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff]
      exact w.sub_mem a.2 ((h c).2 hcO)
    have hlt := lt_of_le_of_ne hle hv
    have : ((grdOneLoc (grdOneIota (k₁ := k₁) N) O w h ⟨c, hcO⟩ - a : w) : N) =
        -((a : N) - algebraMap k₁ N c) := by
      show grdOneIota (k₁ := k₁) N c - (a : N) = _
      rw [neg_sub]
      rfl
    rw [this, Valuation.map_neg]
    exact hlt
  obtain ⟨z₀, htr₀, hsep₀⟩ := exists_separating_transcendental₂ hNF
  have hS₀ : GrdSet (k₁ := k₁) p z₀ := ⟨inferInstance, hp, inferInstance, hfg, hNF, htr₀, hsep₀⟩
  obtain ⟨y, hyw, hyv⟩ := hy
  have hync : y ∉ Set.range (algebraMap k₁ N) := by
    rintro ⟨c, rfl⟩
    have hcO : c ∈ O := by rw [← hcomap]; exact hyw
    have := hyv c hcO
    rw [sub_self, map_zero] at this
    exact zero_ne_one this
  obtain ⟨z, hS, -, -, hPolycircleCoefficientBound⟩ := GrdNineD_holds k₁ N p O z₀ hS₀ {y} (Finset.singleton_nonempty y)
    (fun y' hy' => by rw [Finset.mem_singleton.1 hy']; exact hync)
  have hGz := hPolycircleCoefficientBound w hcomap ⟨y, Finset.mem_singleton_self y, hyw, hyv⟩
  have hz : z ∈ w := by
    have h1 := hGz.2 Polynomial.X (fun i => by
      rw [Polynomial.coeff_X]; split_ifs <;> simp) ⟨1, by simp⟩
    rw [Polynomial.aeval_X] at h1
    exact (w.valuation_le_one_iff z).1 h1.le
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField w) :=
    (grdOneResHom (grdOneIota (k₁ := k₁) N) O w h).toAlgebra
  have hc : ∀ (c : k₁) (hc : c ∈ O) (h' : algebraMap k₁ N c ∈ w),
      IsLocalRing.residue w ⟨_, h'⟩ =
        algebraMap _ (IsLocalRing.ResidueField w) (IsLocalRing.residue O ⟨c, hc⟩) := by
    intro c hcO h'
    show _ = grdOneResHom (grdOneIota (k₁ := k₁) N) O w h (IsLocalRing.residue O ⟨c, hcO⟩)
    unfold grdOneResHom
    have := grdOneLoc_isLocalHom (grdOneIota (k₁ := k₁) N) O w h
    rw [IsLocalRing.ResidueField.map_residue]
    rfl
  have hker : ∀ a : w, IsLocalRing.residue w a = 0 ↔ w.valuation (a : N) < 1 := by
    intro a
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hFun := grdDataExGlueD_fun GrdDataExFund_holds hS hGz IsLocalRing.residue_surjective hker hc hz
  obtain ⟨g', hg'⟩ := exists_nat_isGenus hFun
  exact ⟨g', h, hFun, hg'⟩

end G
end PadicSections
