import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Perturbation.Main
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.RationalApproximation.Neighbourhoods
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem ratApprox (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (lam : SgK B.𝒦 E → Fin n → ℕ) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A)
    {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat (liftLam lam) o) (H : Subgroup (Γ p)) (hR : Rational B.𝒦 B.M ϖ δ H)
    (κ m : ℕ) : ∃ (δ' : Dat (liftLam lam) o) (H' : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A), δ'.A0 = δ.A0 ∧
      (∀ i j, IsSmallInDeRham p A κ m ((δ'.γ.val - δ.γ.val) i j)) ∧ GalOnK B.𝒦 ϖ δ' H' ρ ∧ IsFiniteSubextensionGroup B.M H' := by
  have hL5 := PadicHodge.l5 PadicHodge.coord PadicHodge.max PadicHodge.drs PadicHodge.fs PadicHodge.nat PadicHodge.deRham_component_decomposition A E n (liftLam lam) o δ hA
  obtain ⟨κ₅, m₅, h5⟩ := hL5.near
  obtain ⟨κ₀, m₀, h6⟩ := lemma6Coef B ϖ hE lam hA δ
  have hfixM : ∀ i j, ∀ s ∈ B.M.fixingSubgroup, gD A s (δ.γ.val i j) = δ.γ.val i j := fun i j s hs => by
    simpa using congrFun (congrFun (hR.fixγ s (hR.geM hs)) i) j
  choose y hsm hfy hnear using fun i j =>
    B.hD.DenseInCoefficientPoints A hA (δ.γ.val i j) (hfixM i j) (max κ (max κ₀ κ₅)) (max m (max m₀ m₅))
  have hn : ∀ i j, IsSmallInDeRham p A (max κ (max κ₀ κ₅)) (max m (max m₀ m₅)) ((Matrix.of y - δ.γ.val) i j) :=
    fun i j => by simpa using ArtinAllFieldsProofs.BdRNeighbourhoodMonotone.deRhamSmall_sub_comm (hnear i j)
  obtain ⟨δ₁, e1, e2⟩ := h5 (Matrix.of y) fun i j =>
    ArtinAllFieldsProofs.BdRNeighbourhoodMonotone.deRhamSmall_mono (hn i j) (by omega) (by omega)
  have hRM : Rational B.𝒦 B.M ϖ δ B.M.fixingSubgroup :=
    ⟨le_rfl, hR.geM.trans hR.le, hR.fixA0, fun g hg => hR.fixγ g (hR.geM hg), fun g hg => hR.res g (hR.geM hg)⟩
  obtain ⟨δ', ρ, H', a1, a2, hO, hg⟩ := h6 _ hRM δ₁.γ (fun i j => by rw [e2]; exact hsm i j)
    (fun g hg => by rw [e2]; ext i j; simpa using hfy i j g hg)
    (fun i j => by rw [e2]; exact ArtinAllFieldsProofs.BdRNeighbourhoodMonotone.deRhamSmall_mono (hn i j) (by omega) (by omega))
  refine ⟨δ', H', ρ, a1, fun i j => ?_, hg, hO⟩
  rw [a2, e2]
  exact ArtinAllFieldsProofs.BdRNeighbourhoodMonotone.deRhamSmall_mono (hn i j) (le_max_left _ _) (le_max_left _ _)
end ArtinAllFieldsProofs.PotentialDiagonalisability
