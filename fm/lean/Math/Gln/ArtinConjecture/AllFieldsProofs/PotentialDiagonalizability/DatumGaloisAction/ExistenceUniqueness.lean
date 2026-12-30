import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.GaloisActionSpecialisation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DatumGaloisActionExistsUnique
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem galoisMatrix_unique (hA : Coef p A) (δ : Dat lam o) (g : Γ p) {r r' : Matrix (Fin n) (Fin n) A}
    (h : r.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B =
      r'.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B) : r = r' :=
  δ.galois_matrix_unique₂ (PadicHodge.coord A hA) (PadicHodge.max A hA) g h

theorem gal_ex (hA : Coef p A) (δ : Dat lam o) (hγ : ∀ i j, Smooth (fun g => gD A g) (δ.γ.val i j))
    (s : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∃ r : Matrix (Fin n) (Fin n) A,
      (∀ i j, (p : A) ^ s ∣ (r - 1) i j) ∧
      r.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P :=
  (δ.gal_ex (PadicHodge.coord A hA) (PadicHodge.max A hA) (PadicHodge.drs A hA) (PadicHodge.fs A hA) PadicHodge.deRham_component_decomposition hγ s).imp
    fun _ h => ⟨h.1, fun g hg => (h.2 g hg).2⟩

end ArtinAllFieldsProofs.DatumGaloisActionExistsUnique
