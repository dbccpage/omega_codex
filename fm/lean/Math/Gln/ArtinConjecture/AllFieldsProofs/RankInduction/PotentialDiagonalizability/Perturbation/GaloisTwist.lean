import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Perturbation.DiagonalMatrixInvariance
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DatumGaloisTwist.TwistedDatum
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem l6Twist (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (lam : SgK B.𝒦 E → Fin n → ℕ) {A : Type}
    [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat (liftLam lam) o) (g : Γ p)
    (hg : g ∈ B.𝒦.fixingSubgroup) (hA0 : δ.A0.val.map (mσ A g).B = δ.A0.val)
    (hγ : δ.γ.val.map (gD A g) = δ.γ.val) :
    ∃ (c c' : Matrix (Fin n) (Fin n) A) (k : ℕ), c * c' = (p : A) ^ (2 * k) • (1 : Matrix (Fin n) (Fin n) A) ∧
      (p : BmaxPlusWithCoefficients p A) ^ k • δ.P = c.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B := by
  obtain ⟨V, hV⟩ := exists_mul_map_diagonal_eq B lam hA o g hg
  obtain ⟨δ', hP, hA0', hγ'⟩ := ArtinAllFieldsProofs.GaloisTwistOfDatum.gDat hA δ g hA0 hγ V hV
  obtain ⟨c, c', k, e1, e2⟩ :=
    (PadicHodge.l5 PadicHodge.coord PadicHodge.max PadicHodge.drs PadicHodge.fs PadicHodge.nat PadicHodge.deRham_component_decomposition A E n (liftLam lam) o δ' hA).uq δ hA0'.symm hγ'.symm
  exact ⟨c, c', k, e1, by rw [e2, hP]⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability
