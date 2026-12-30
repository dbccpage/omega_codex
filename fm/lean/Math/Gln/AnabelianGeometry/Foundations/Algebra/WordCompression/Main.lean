import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.UnitDeterminant
import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.DeterminantOne

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (h3 : 3 ≤ qq X) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel)
  (j N : ℕ) (hN1 : 1 ≤ N) (hN : (qq X - 1) ∣ N)
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3))
      (PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x) =
    PolyWordOperator X om (j + 1) (List.replicate N (LetterBeta X h3)) x)
  (ue : List (SiV X)) (hue : ue ≠ []) (hueg : ∀ d ∈ ue, d ∈ GapLetters X)
  (hEe : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) ue (PolyWordOperator X om (j + 1) ue x) = PolyWordOperator X om (j + 1) ue x)
  (hS1e : TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator 1 ue) ((TargetPolynomialModel X om).L 1) = SpanXXSq (BaseWittLevelRing X om 1))
  (hid1e : ∀ z ∈ SpanXXSq (BaseWittLevelRing X om 1), PolyWordOperator X om 1 ue z = z)

set_option maxHeartbeats 2000000 in
include hX hA hN1 hN hE hue hueg hEe hS1e hid1e in
theorem exists_gapWord_of_det_eq_one (hloc : IsLocalRing (BaseWittLevelRing X om (j + 1)))
    (a : Module.End (BaseWittLevelRing X om (j + 1)) (WordImageLattice X om j ue)) (ha : LinearMap.det a = 1) :
    ∃ W : List (SiV X), W ≠ [] ∧ (∀ d ∈ W, d ∈ GapLetters X) ∧
      ∀ z : WordImageLattice X om j ue, PolyWordOperator X om (j + 1) ue (PolyWordOperator X om (j + 1) W z) = (a z : (BaseWittLevelRing X om (j + 1))[X]) := by
  haveI : Finite (BaseWittLevelRing X om (j + 1)) := finite_baseWittLevelRing X om hX.2.2.2.1 (j + 1)
  set uB := List.replicate N (LetterBeta X h3) with huB
  have hu : uB ≠ [] := by simp [huB]; omega
  obtain ⟨B, hB0, hB1, -, -, -, -⟩ := exists_basis_wordImageLattice_on_lines X hX om h3 hA j N hN1 hN hE
  let φ : WordImageLattice X om j uB →ₗ[BaseWittLevelRing X om (j + 1)] WordImageLattice X om j ue :=
    LinearMap.codRestrict _ ((PolyWordOperator X om (j + 1) ue).comp (WordImageLattice X om j uB).subtype)
      (fun y => ⟨y, mem_lattice_of_mem_wordImageLattice X om hA j uB _ y.2, rfl⟩)
  have hφ : ∀ y, (φ y : (BaseWittLevelRing X om (j + 1))[X]) = PolyWordOperator X om (j + 1) ue y := fun y => rfl
  let ψ : WordImageLattice X om j ue →ₗ[BaseWittLevelRing X om (j + 1)] WordImageLattice X om j uB :=
    LinearMap.codRestrict _ ((PolyWordOperator X om (j + 1) uB).comp (WordImageLattice X om j ue).subtype)
      (fun y => ⟨y, mem_lattice_of_mem_wordImageLattice X om hA j ue _ y.2, rfl⟩)
  have hψ : ∀ z, (ψ z : (BaseWittLevelRing X om (j + 1))[X]) = PolyWordOperator X om (j + 1) uB z := fun z => rfl
  have hdnφ : ∀ y, PsiIterate X om j (φ y) = PsiIterate X om j y := by
    intro y
    rw [hφ, psiIterate_polyWordOperator X om hA j]
    exact hid1e _ (psiIterate_mem_spanXXSq X om hA j uB hu hE (map_replicate_letterBeta_level_one_eq_spanXXSq X hX om h3 N hN1 hN) _ y.2)
  obtain ⟨hli, hsp⟩ := basis_wordImageLattice_of_reduction X hX om hA j ue hue hEe hS1e (fun i => φ (B i))
    (by rw [hdnφ]; exact hB0) (by rw [hdnφ]; exact hB1)
  let Be := Module.Basis.mk hli (by rw [hsp])
  have hBe : ∀ i, Be i = φ (B i) := fun i => Module.Basis.mk_apply _ _ _
  let φL := B.equiv Be (Equiv.refl _)
  have hφL : ∀ y, φL y = φ y := by
    intro y
    have : (φL : WordImageLattice X om j uB →ₗ[BaseWittLevelRing X om (j + 1)] WordImageLattice X om j ue) = φ := by
      apply B.ext; intro i; simp [φL, Module.Basis.equiv_apply, hBe]
    rw [← this]; rfl
  set b := (φL.symm : WordImageLattice X om j ue →ₗ[BaseWittLevelRing X om (j + 1)] WordImageLattice X om j uB) ∘ₗ a ∘ₗ
    (φL : WordImageLattice X om j uB →ₗ[BaseWittLevelRing X om (j + 1)] WordImageLattice X om j ue) with hb
  have hdb : LinearMap.det b = 1 := by
    rw [hb]
    have := LinearMap.det_conj a φL.symm
    simpa using this.trans ha
  obtain ⟨w, hw, hbw⟩ := mem_gapWordCompressions_of_det_eq_one X hX om h3 hA j N hN1 hN hE hloc b hdb
  set S := GapWordCompressions X om hA j uB hE (replicate_beta_mem_gapLetters X h3 N)
  have hg0S : WordCompression X om hA j uB ue ∈ S := ⟨ue, hueg, rfl⟩
  have hg0u := isUnit_det_wordCompression X hX om h3 hA j N hN1 hN hE B hB0 hB1 ue hid1e
  haveI : Module.Free (BaseWittLevelRing X om (j + 1)) (WordImageLattice X om j uB) := Module.Free.of_basis B
  haveI : Module.Finite (BaseWittLevelRing X om (j + 1)) (WordImageLattice X om j uB) := Module.Finite.of_basis B
  have hg0U : IsUnit (WordCompression X om hA j uB ue) := (LinearMap.isUnit_iff_isUnit_det _).mpr hg0u
  haveI : Finite (WordImageLattice X om j uB) := Finite.of_equiv _ B.equivFun.toEquiv.symm
  haveI : Finite (Module.End (BaseWittLevelRing X om (j + 1)) (WordImageLattice X om j uB)) :=
    Finite.of_injective (fun f : Module.End (BaseWittLevelRing X om (j + 1)) (WordImageLattice X om j uB) => (f : _ → _)) DFunLike.coe_injective
  obtain ⟨h, ⟨v, hv, rfl⟩, hhg, -⟩ := exists_inv_mem_submonoid_of_finite S _ hg0S hg0U
  have hinv : ∀ z, φL.symm z = WordCompression X om hA j uB v (ψ z) := by
    intro z
    obtain ⟨y, rfl⟩ := φL.surjective z
    rw [LinearEquiv.symm_apply_apply]
    have e1 : ψ (φL y) = WordCompression X om hA j uB ue y := by
      apply Subtype.ext; rw [hψ, hφL, hφ, coe_wordCompression_apply]
    rw [e1, ← Module.End.mul_apply, hhg, Module.End.one_apply]
  refine ⟨uB ++ v ++ uB ++ w ++ uB, by simp [hu], ?_, ?_⟩
  · intro d hd
    simp only [List.mem_append] at hd
    rcases hd with (((hd | hd) | hd) | hd) | hd
    · exact replicate_beta_mem_gapLetters X h3 N d hd
    · exact hv d hd
    · exact replicate_beta_mem_gapLetters X h3 N d hd
    · exact hw d hd
    · exact replicate_beta_mem_gapLetters X h3 N d hd
  · intro z
    have hz : a z = φL (b (φL.symm z)) := by simp [hb]
    rw [hz, hφL, hφ, hbw, coe_wordCompression_apply, hinv, coe_wordCompression_apply, hψ]
    simp only [polyWordOperator_append, Module.End.mul_apply]
    rfl

end Hzk
end G
end PadicSections
