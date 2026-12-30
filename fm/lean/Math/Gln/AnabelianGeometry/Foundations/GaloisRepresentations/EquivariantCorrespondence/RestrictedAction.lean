import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.FactorizationStatement
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
theorem commute_aeval_of_commute {R A : Type} [CommRing R] [Ring A] [Algebra R A] (f g : A) (q : Polynomial R) (h : Commute f g) :
    Commute f (Polynomial.aeval g q) := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _
theorem thetaPart_stable_of_commute {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F)
    (a f : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) (h : T.mt f * T.mt a = T.mt a * T.mt f) :
    ∀ v ∈ Vp T a θ, mq T f v ∈ Vp T a θ := by
  have hc : Commute (mq T f) (mq T a) := by
    have e : (epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (M *ᵥ v)) *
        (epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, a (T.b v) = T.b (M *ᵥ v)) =
        (epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, a (T.b v) = T.b (M *ᵥ v)) *
        (epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (M *ᵥ v)) :=
      Matrix.map_injective (algebraMap ℚ_[l] ℂ_[l]).injective (by dsimp only; rw [Matrix.map_mul, Matrix.map_mul]; exact h)
    show (Matrix.toLin' _).comp (Matrix.toLin' _) = (Matrix.toLin' _).comp (Matrix.toLin' _)
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, e]
  intro v hv
  have hv' : Polynomial.aeval (mq T a) (minpoly ℚ_[l] θ) v = 0 := LinearMap.mem_ker.mp hv
  show mq T f v ∈ LinearMap.ker (Polynomial.aeval (mq T a) (minpoly ℚ_[l] θ))
  rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← (commute_aeval_of_commute _ _ _ hc).eq, Module.End.mul_apply, hv', map_zero]
theorem exists_isActionFamily {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F) (k : FinitePadicSubfield l)
    (τ : Au l → ConstantPreservingAut₃ Ω F) (a : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l])
    (h : ∀ σ, IsIsometryFixingField k σ → T.m (τ σ) * T.mt a = T.mt a * T.m (τ σ)) : ∃ g, IsActionFamily T k τ a θ g := by
  have ha := thetaPart_stable_of_commute T a a θ rfl
  refine ⟨fun x => match x with
    | none => (mq T a).restrict ha
    | some σ => if hσ : IsIsometryFixingField k σ then (mq T (Pic.push (τ σ))).restrict (thetaPart_stable_of_commute T a _ θ (h σ hσ)) else 0, ?_⟩
  intro v
  refine ⟨rfl, fun σ hσ => ?_⟩
  simp only [dif_pos hσ]
  rfl
end PadicSections.G.LocalCurveModels
