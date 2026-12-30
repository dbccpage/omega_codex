import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ClassTwist
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section Hc
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K]

theorem apply_eq_self_of_mem_integerSubring (σ : Au l) (hσ : IsIsometryFixingField k σ) (c : ℂ_[l]) (hc : c ∈ IntegerSubring₃ k) : σ c = c := by
  have hle : IntegerSubring₃ k ≤ (RingHom.eqLocus σ.toRingHom (RingHom.id _)) :=
    Subring.closure_le.2 fun c hc => hσ.2 c hc.1
  exact hle hc

theorem po_co_coeffTwist (C : PolarGapLaurentChart D ℂ_[l] K) (σ : Au l) (hσ : IsIsometryFixingField k σ) (x : K) (p : PolarIndex r) :
    po (C.co (CoeffTwist C.toLr σ x)) p = σ (po (C.co x) p) := by
  unfold po
  rw [co_coeffTwist C.toLr σ hσ.1]

theorem coeffTwist_mem_A (C : PolarGapLaurentChart D ℂ_[l] K) (hι : C.ι = (IntegerSubring₃ k).subtype) (σ : Au l) (hσ : IsIsometryFixingField k σ) (x : K)
    (hx : x ∈ C.A) : CoeffTwist C.toLr σ x ∈ C.A := by
  refine (C.ft _).1.2 fun j n => ?_
  have h := ((C.ft x).1.1 hx j n).map σ (continuous_of_norm_map_eq₂ σ hσ.1)
  have e1 : (⇑σ ∘ fun p => po (C.co x) p * C.ι (D.a p j n)) = fun p => po (C.co (CoeffTwist C.toLr σ x)) p * C.ι (D.a p j n) := by
    funext p
    simp only [Function.comp, map_mul, po_co_coeffTwist C σ hσ]
    congr 1
    rw [hι]
    exact apply_eq_self_of_mem_integerSubring σ hσ _ (D.a p j n).2
  rw [e1] at h
  convert h using 1
  have e2 : ∀ j' i, C.co (CoeffTwist C.toLr σ x) j' i = σ (C.co x j' i) := fun j' i => by
    rw [co_coeffTwist C.toLr σ hσ.1]
  rw [e2, e2]
  split_ifs <;> simp

theorem coeffTwist_mem_B (C : PolarGapLaurentChart D ℂ_[l] K) (σ : Au l) (hσ : IsIsometryFixingField k σ) (x : K) (hx : x ∈ C.B) :
    CoeffTwist C.toLr σ x ∈ C.B := by
  refine (C.ft _).2.1.2 ?_
  funext p
  rw [po_co_coeffTwist C σ hσ, (C.ft x).2.1.1 hx]
  simp

theorem h_coeffTwist_eq_self (C : PolarGapLaurentChart D ℂ_[l] K) (σ : Au l) (hσ : IsIsometryFixingField k σ) (x : K) (hx : C.h x = x) :
    C.h (CoeffTwist C.toLr σ x) = CoeffTwist C.toLr σ x := by
  obtain ⟨h1, h2⟩ := (C.ft x).2.2.2.1 hx
  refine (C.ft _).2.2.2.2 ⟨fun j i hi => ?_, fun p hp => ?_⟩
  · rw [co_coeffTwist C.toLr σ hσ.1]
    simp [h1 j i hi]
  · rw [po_co_coeffTwist C σ hσ, h2 p hp, map_zero]

theorem coeffTwist_add (C : PolarGapLaurentChart D ℂ_[l] K) (σ : Au l) (hσ : IsIsometryFixingField k σ) (x y : K) :
    CoeffTwist C.toLr σ (x + y) = CoeffTwist C.toLr σ x + CoeffTwist C.toLr σ y := by
  apply eq_of_laurentCoeff_eq C.toLr
  funext j i
  simp only [co_coeffTwist C.toLr σ hσ.1, map_add, Pi.add_apply]
end Hc
end PadicSections.G.LocalCurveModels
