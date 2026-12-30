import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.OrdinaryReduction
import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.ModelComparison
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open Polynomial Topology Ch _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K O : Type} [Field K] [NumberField K] [CommRing O]

def eigCyc (Ψ : OrdinaryCoefficientSystem N K O O) (V : Set (Pl K)) (Q : Pl K → O[X]) (k : ℤ) : Set Ψ.Ch := {z | z ∈ DifferentialGrading.X k ∧ d z = 0 ∧
  ∀ v ∉ V, ∀ i : Fin N, ∃ (n : ℕ) (y : Ψ.Ch), ((hecke v (i + 1) Ψ - (Q v).coeff (i + 1) • 1 : Module.End O Ψ.Ch) ^ n) z = d y}

def rank (Ψ : OrdinaryCoefficientSystem N K O O) (V : Set (Pl K)) (Q : Pl K → O[X]) (k : ℤ) : ℕ := Module.finrank O (Submodule.span O (Ψ.D.range.mkQ '' eigCyc Ψ V Q k))

variable [Algebra ℤ_[p] O] (X : Side p K) (δ : Fin N → (Af K)ˣ →* Oˣ) (m : Pl K → Fin N → ℤ)

def unweightedCharacter (v : Pl K) (i : Fin N) : (AdelicSymplecticBasics.Fv K v)ˣ →* Oˣ := (δ (if v ∈ X.P then i.rev else i) * eps p .univ O ^ ((i.rev : ℕ) - m v i : ℤ)).comp (Top.idele v)

structure IsLow (T : Set (Pl K)) : Prop where
  lev : IsLev p T
  mono : ∀ v ∈ wild p K, StrictMono (m v)
  near : ∀ v ∈ T, ∀ i, ∀ᶠ u in 𝓝 1, unweightedCharacter X δ m v i u = 1

def smooth (e : O →+* ℂ) : Top.Chars K N ℂ := fun v i =>
  ⟨⟨fun u => e (unweightedCharacter X δ m v i u) * (‖u.1‖ : ℂ) ^ m v i, by simp⟩, fun a b => by simp only [map_mul, Units.val_mul, norm_mul, Complex.ofReal_mul, mul_zpow]; ring⟩

theorem smooth_apply (e : O →+* ℂ) (v i u) : smooth X δ m e v i u = e (unweightedCharacter X δ m v i u) * (‖u.1‖ : ℂ) ^ m v i := rfl

end ArtinAllFields.EF.Sh.PatchedCuspForms
