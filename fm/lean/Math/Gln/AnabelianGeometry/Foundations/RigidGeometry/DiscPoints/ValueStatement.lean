import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.RegularFunctions
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def ValueAtDiscPoint : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (rd : ℂ_[l] → B), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → ∀ (j : Fin (r + 1)) (z : B), ‖z‖ < 1 → z ≠ 0 →
  ∃ ι : M.Fb (X.w j).1 →ₐ[κ] B, ∀ x ∈ DiscRegularFunctions X j, ι (M.red (X.w j).1 x) = ∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n

def ValueAtCentre : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → ∀ (j : Fin (r + 1)) (W : HPlace B (L (X.w j).1)),
  W.1.comap (algebraMap (M.Fb (X.w j).1) (L (X.w j).1)) = (X.w j).2.1 →
  ∀ x ∈ DiscRegularFunctions X j, Val W (algebraMap _ _ (M.red (X.w j).1 x)) (rd (S.C.co (X.ex x) j 0))

theorem tilt_disc_places_of (hX1 : X1) (hz : ValueAtDiscPoint) (h0 : ValueAtCentre) : TiltDiscPlaces := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd h1
  have hx1 := fun i => hX1 l κ (M.Fb i) B (L i) (hX i)
  have hW : ∀ j : Fin (r + 1), ∃ W : HPlace B (L (X.w j).1), W.1.comap (algebraMap (M.Fb (X.w j).1) (L (X.w j).1)) = (X.w j).2.1 :=
    fun j => (((hx1 (X.w j).1).1.choose_spec.2 (X.w j).2).1).exists
  have hQz : ∀ (j : Fin (r + 1)) (z : B), ‖z‖ < 1 → z ≠ 0 → ∃ Q : HPlace B (L (X.w j).1),
      ∀ x ∈ DiscRegularFunctions X j, Val Q (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n) := by
    intro j z hz1 hz0
    obtain ⟨ι, hι⟩ := hz l f r k ρ R Ω κ F B P b a ε E Y M τ S X rd h1 j z hz1 hz0
    obtain ⟨Q, hQ, -⟩ := (hx1 (X.w j).1).2.1 ι
    exact ⟨Q, fun x hx => by rw [← hι x hx]; exact hQ _⟩
  refine ⟨fun j z => if h : ‖z‖ < 1 ∧ z ≠ 0 then (hQz j z h.1 h.2).choose else (hW j).choose, fun j z hz1 x hxV hneg => ?_⟩
  have hx : x ∈ DiscRegularFunctions X j := ⟨hxV, hneg⟩
  by_cases hz0 : z = 0
  · have hn : ¬ (‖z‖ < 1 ∧ z ≠ 0) := fun h => h.2 hz0
    simp only [dif_neg hn]
    have ht : (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n) = rd (S.C.co (X.ex x) j 0) := by
      rw [tsum_eq_single 0 (fun n hn' => by rw [hz0, zero_pow hn', mul_zero])]
      simp
    rw [ht]
    exact h0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd h1 j _ (hW j).choose_spec x hx
  · simp only [dif_pos (⟨hz1, hz0⟩ : ‖z‖ < 1 ∧ z ≠ 0)]
    exact (hQz j z hz1 hz0).choose_spec x hx
end PadicSections.G.LocalCurveModels
