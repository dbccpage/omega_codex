import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.DivisibleMatrices
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.HeightQuadraticForm
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.Saturation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.FiniteGeneration
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.LinearIndependence
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.IntegralSpan
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.Injectivity

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem rk_of (hH0 : H0) (hHt : HeightStatement) (hHn : AdjointClosedUnderOperations) (hPl : ParallelogramBiadditivity) (hMx1 : TorsionMapsHaveIntegralMatrices) (hRk2 : PosDefQuadraticPadicRankStatement) : HomFinitelyGeneratedIntegral := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' l _ ζ n n' _ _ ι ι' Ψ Ψ' r Ef z hlp hGc hTl hTl'
  obtain ⟨hι, hιr, -⟩ := hTl
  obtain ⟨hι', hι'r, -⟩ := hTl'
  obtain ⟨Q, hQ0, hQ1, hQ2, hQ3, hQ4⟩ := PadicSections.G.HomQuadraticForm.exists_height_quadratic_form hHt hHn hH0 hp hU hT hT' hGc
  have hex := fun u => PadicSections.G.HomMatrixExistence.existsUnique_integral_torsionMatrix hMx1 ι ι' hι hι' hι'r u
  let mat : (ThetaQuotientGroup T →+ ThetaQuotientGroup T') → Matrix n' n ℚ_[l] := fun u => Classical.choose (hex u).1.exists
  have hmat : ∀ u, Mx ι ι' u (mat u) := fun u => Classical.choose_spec (hex u).1.exists
  have uniq : ∀ u a, Mx ι ι' u a → a = mat u := fun u a ha => (hex u).1.unique ha (hmat u)
  have hmadd : ∀ u w, mat (u + w) = mat u + mat w := fun u w =>
    (uniq _ _ (PadicSections.G.HomMatrixExistence.isTorsionMatrix_add (hmat u) (hmat w))).symm
  have hmint : ∀ u i j, ‖mat u i j‖ ≤ 1 := fun u => (hex u).2 _ (hmat u)
  have hnd : ¬ p ∣ l := fun hd =>
    hlp ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).1 hd).symm
  have hH0l := hH0 p K k Ω hp hU h h' T T' hT hT' r Ef z l hGc hnd
  have hH := hH0l.1
  have hHHm : H₀ k T T' Ef z ⊆ Hom k T T' := fun u hu => hu.1
  have hpe := hH0l.2.1
  have hsat : ∀ u ∈ H₀ k T T' Ef z, ∀ b : Matrix n' n ℚ_[l], (∀ i j, ‖b i j‖ ≤ 1) →
      mat u = (l : ℚ_[l]) • b → ∃ u' ∈ H₀ k T T' Ef z, u = l • u' := by
    intro u hu b hb hmb
    refine hH0l.2.2.2 u hu ?_
    exact PadicSections.G.HomMatrixExistence.map_torsion_eq_zero_of_matrix_prime_smul hι hι' hιr hb (by rw [← hmb]; exact hmat u)
  obtain ⟨N, e, rr, hrr, hfin, hspan, hyp, htf⟩ := PadicSections.G.HomRankSetup.setup hPl hRk2 (H₀ k T T' Ef z) hH Q
    (fun u hu => hQ0 u hu.1) (fun u hu => hQ1 u hu.1) hQ2 hQ3 mat hmadd hmint hsat
  have hsetH : {a | ∃ u ∈ H₀ k T T' Ef z, Mx ι ι' u a} = mat '' H₀ k T T' Ef z := by
    ext a
    exact ⟨fun ⟨u, hu, ha⟩ => ⟨u, hu, (uniq u a ha).symm⟩, fun ⟨u, hu, he⟩ => ⟨u, hu, he ▸ hmat u⟩⟩
  have hsetM : {a | ∃ u ∈ Hom k T T', Mx ι ι' u a} = mat '' Hom k T T' := by
    ext a
    exact ⟨fun ⟨u, hu, ha⟩ => ⟨u, hu, (uniq u a ha).symm⟩, fun ⟨u, hu, he⟩ => ⟨u, hu, he ▸ hmat u⟩⟩
  refine ⟨PadicSections.G.PadicNormPowBound.cl1 hH hfin, ?_, ?_, ?_⟩
  · intro u hu h0
    have hdiv : ∀ v ∈ H₀ k T T' Ef z, mat v = 0 → ∃ v' ∈ H₀ k T T' Ef z, v = l • v' :=
      fun v hv hmv => hsat v hv 0 (fun i j => by simp) (by rw [hmv, smul_zero])
    exact PadicSections.G.Injectivity₂.cl2 hp hHHm hpe Q hQ0 hQ1 hQ3 hQ4 mat hmadd hdiv u hu (uniq u 0 h0).symm
  · rw [hsetH, hsetM]
    exact PadicSections.G.IntegralSpanOfMatrices.cl3 hp hlp hH hHHm hpe mat hmadd hmint e rr hrr hspan
  · intro s u a hua hind
    have ha : a = fun i => mat (u i) := funext fun i => uniq _ _ (hua i).2
    rw [ha]
    exact PadicSections.G.HomMatrixIndependence.cl4 hp hH hpe mat hmadd e rr hrr hfin hyp htf s u (fun i => (hua i).1) hind

end PadicSections.G.ZarhinThetaJacobians
