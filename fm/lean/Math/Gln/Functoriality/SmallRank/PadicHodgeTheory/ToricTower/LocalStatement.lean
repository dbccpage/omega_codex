import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.AlternatingForms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Statement

open PadicHodge
open scoped TensorProduct
namespace PerfectRingCohomology.LP
def LocalCohomologyAlmostBaseChange (p : ℕ) [Fact p.Prime] : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p), Base ι →
  ∀ {R : Type} [CommRing R] [Algebra R₀ R] {d : ℕ} (T : Fin d → R), Chart R₀ T →
  ∀ (q : ℕ) (x : Fl p), nF x < 1 →
  ∃ (L : IntermediateField ℚ_[p] (Qp p)) (_ : FiniteDimensional ℚ_[p] L) (hL : ∀ a, ι a ∈ AlmostQuasiCoherent.IntegerSubring p L),
    letI : Algebra R₀ (AlmostQuasiCoherent.IntegerSubring p L) := (ι.codRestrict _ hL).toAlgebra
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Module (R ⊗[R₀] AlmostQuasiCoherent.IntegerSubring p L) F),
      Module.Finite (R ⊗[R₀] AlmostQuasiCoherent.IntegerSubring p L) F ∧
    ∃ u : F →+ K.AffineModPowCohomology ι R 1 q,
      (∀ w y, u ((w ⊗ₜ (1 : AlmostQuasiCoherent.IntegerSubring p L) : R ⊗[R₀] AlmostQuasiCoherent.IntegerSubring p L) • y) = IntegralBaseChange.r ι w • u y) ∧
      (∀ (s : AlmostQuasiCoherent.IntegerSubring p L) y, u (((1 : R) ⊗ₜ s : R ⊗[R₀] AlmostQuasiCoherent.IntegerSubring p L) • y) = IntegralBaseChange.o ι R s • u y) ∧
      (∀ z, ∃ (n : ℕ) (y : Fin n → F) (b : Fin n → PadicComplexIntegers₃ p),
        IntegralBaseChange.o ι R x.untilt • z = ∑ i, IntegralBaseChange.o ι R (b i) • u (y i)) ∧
      ∀ (n : ℕ) (y : Fin n → F) (b : Fin n → PadicComplexIntegers₃ p), ∑ i, IntegralBaseChange.o ι R (b i) • u (y i) = 0 →
        letI : Module (AlmostQuasiCoherent.IntegerSubring p L) F := Module.compHom F
          (Algebra.TensorProduct.includeRight : AlmostQuasiCoherent.IntegerSubring p L →ₐ[R₀] R ⊗[R₀] AlmostQuasiCoherent.IntegerSubring p L).toRingHom
        ∑ i, y i ⊗ₜ[AlmostQuasiCoherent.IntegerSubring p L] (x.untilt * b i) = (0 : F ⊗[AlmostQuasiCoherent.IntegerSubring p L] PadicComplexIntegers₃ p)
end PerfectRingCohomology.LP
