import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.GenusInvariance
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.FunctionFields

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusPowerBijection

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistFrame₂ PadicSections.G.FrobeniusPowerFrame PadicSections.G.FrobeniusPowerStatements

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def fZ (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (i : ℕ)
    (Z : IntermediateField k 𝒯.T) : Z →+* FrobeniusPowerField 𝒯 p i Z where
  toFun z := ⟨(z.1 : 𝒯.T) ^ p ^ i, z.1, z.2, rfl⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp [mul_pow]
  map_zero' := by apply Subtype.ext; simp [(Fact.out : p.Prime).ne_zero]
  map_add' x y := by
    apply Subtype.ext
    have : CharP 𝒯.T p := charP_of_injective_algebraMap (algebraMap k 𝒯.T).injective p
    exact add_pow_char_pow (x.1 : 𝒯.T) (y.1 : 𝒯.T) p i

theorem fZ_bij (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (i : ℕ)
    (Z : IntermediateField k 𝒯.T) : Function.Bijective (fZ 𝒯 p i Z) := by
  refine ⟨(fZ 𝒯 p i Z).injective, ?_⟩
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

def eQ (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (i : ℕ)
    (Z : IntermediateField k 𝒯.T) : Z ≃+* FrobeniusPowerField 𝒯 p i Z :=
  RingEquiv.ofBijective (fZ 𝒯 p i Z) (fZ_bij 𝒯 p i Z)

theorem heQ (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (i : ℕ)
    (Z : IntermediateField k 𝒯.T) (c : k) :
    eQ 𝒯 p i Z (algebraMap k Z c) = algebraMap k (FrobeniusPowerField 𝒯 p i Z) (iterateFrobeniusEquiv k p i c) := by
  apply Subtype.ext
  change (algebraMap k 𝒯.T c) ^ p ^ i = algebraMap k 𝒯.T (iterateFrobeniusEquiv k p i c)
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, map_pow]

end PadicSections.G.FrobeniusPowerBijection
