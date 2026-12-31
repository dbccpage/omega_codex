import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelLowering
import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.RetractData
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def OpUnifF : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ), IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f → (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) → ∀ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) → (∀ m, IsOpenLevelIdeal n (aI f I m)) → ∃ c1 : ℕ, ∀ m cc, c1 ≤ cc → OpHyp D c W0 n (aI f I m) cc
def UniformLevelOfLevelMatching : Prop := LevMatch → OpUnifF → UniformLevelOperators
end ArtinGalois.Fam
