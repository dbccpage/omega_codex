import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.OffCentresStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.MaximumPrinciple
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DivisionOffDiscs.ExpansionMembership
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section FbR
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}

theorem exists_disc_on_component (X : ModelInDiscsAtInfinity M τ C) (i : Fin M.n) : ∃ j, (X.w j).1 = i := by
  by_contra hno
  push_neg at hno
  have hGs : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).mpr ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := maximumPrincipleOffDiscs_cst i M.t (maximumPrincipleOffDiscs_t i) (fun W => by
    by_contra hW
    obtain ⟨j, hj⟩ := (X.pl.2.2.2.1 ⟨i, W⟩).mp hW
    exact hno j (by rw [hj]))
  have hcV : algebraMap Ω F c ∈ M.V i := (hGs.1 c).mpr c.2
  have hnu : ¬ IsUnit (⟨M.t - algebraMap Ω F c, sub_mem (maximumPrincipleOffDiscs_t i) hcV⟩ : M.V i) := fun hu => by
    have := hu.map (M.R i)
    rw [hc] at this
    exact not_isUnit_zero this
  apply hnu
  rw [ValuationSubring.valuation_eq_one_iff]
  exact hGs.2 c c.2

theorem red_polarFunction_mem_of_ne_centre (hM2 : M2) (X : ModelInDiscsAtInfinity M τ C) (w : M.SpecialFibrePlace) (hw : ∀ j, X.w j ≠ w) (p : PolarIndex r) :
    M.red w.1 (X.fn p) ∈ w.2.1 := by
  obtain ⟨hEq, -, hall⟩ := hM2 l Ω κ F b M
  have hnsm : ∀ j w', M.SameChartValues (X.w j) w' → w' = X.w j := fun j w' h => (X.pl.2.2.2.2 j).1.1 w' h
  obtain ⟨-, -, hval⟩ := hall w
  have hA : X.ex (X.fn p) ∈ C.A := Q.expansion_basisFun_mem X p
  have polarization_condition := ((X.xp.2.2 (X.fn p)).1).mp hA
  have ha : ∀ Q, M.PlaceReducesTo₂ Q w → X.fn p ∈ Q.1 := by
    intro Q hQ
    by_contra hn
    obtain ⟨j, hj⟩ := polarization_condition Q hn
    have hs : M.SameChartValues (X.w j) w := ((hall (X.w j)).2.1 Q w hj).mp hQ
    exact hw j (hnsm j w hs).symm
  have hb : ∀ w', M.SameChartValues w w' → X.fn p ∈ M.V w'.1 := by
    intro w' _
    obtain ⟨j, hj⟩ := exists_disc_on_component X w'.1
    rw [← hj]
    apply ((X.xp.2.2 (X.fn p)).2.2.2 j).1.mpr
    intro n
    rw [X.xp.2.1 p]
    exact (D.ec p).2.2.2 j n
  obtain ⟨c, hc, -⟩ := hval (X.fn p) ha hb
  have h1 : w.2.1.valuation (M.red w.1 (X.fn p) - algebraMap κ _ c) < 1 := hc w (hEq.refl w)
  have h2 : M.red w.1 (X.fn p) - algebraMap κ _ c ∈ w.2.1 := (w.2.1.valuation_le_one_iff _).mp h1.le
  have h3 : algebraMap κ (M.Fb w.1) c ∈ w.2.1 := w.2.2.1 c
  simpa using add_mem h2 h3
end FbR

theorem polar_functions_regular_holds (hM2 : M2) : PolarFunctionsRegular := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hXt rd _ Q _ i W hW p
  by_cases htop : W.1.comap (algebraMap (M.Fb i) (L i)) = ⊤
  · have : M.red i (X.fn p) ∈ W.1.comap (algebraMap (M.Fb i) (L i)) := by rw [htop]; trivial
    exact this
  · have hk : ∀ c : κ, algebraMap κ (M.Fb i) c ∈ W.1.comap (algebraMap (M.Fb i) (L i)) := by
      intro c
      show algebraMap (M.Fb i) (L i) (algebraMap κ (M.Fb i) c) ∈ W.1
      rw [(hXt i).2.2.2.2.2.2.2.2 c]
      exact W.2.1 _
    let w' : HPlace κ (M.Fb i) := ⟨W.1.comap (algebraMap (M.Fb i) (L i)), hk, htop⟩
    exact red_polarFunction_mem_of_ne_centre hM2 X ⟨i, w'⟩ (fun j hj => hW w' rfl j hj) p
end PadicSections.G.LocalCurveModels
