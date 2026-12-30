import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.BidegreeInduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.PolynomialShift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Setting
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.Top
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem polyDifference_subset_of_subset {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
    (V : Subgroup F) {D D' : Set (ℕ × ℕ)} (h : D ⊆ D') : CuspQuotientBidegreeFunctionals p ρ V D ⊆ CuspQuotientBidegreeFunctionals p ρ V D' :=
  fun _ hf => ⟨hf.1, hf.2.1, fun y => Submodule.span_mono (by rintro _ ⟨d, hd, hm⟩; exact ⟨d, h hd, hm⟩) (hf.2.2 y)⟩

theorem top_p3_of (hL : DirectionalLeibnizRule p) (hQ : BidegreeSpanBasicFacts p) : P3_Cut p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC T hTs j h1 h2 V hV hVo hN0
  obtain ⟨R, w, L, hw, hLa, hLb, hLc⟩ := hL H0 F ρ hC T hTs V hV hVo j
  obtain ⟨-, -, hinf, -, -, -, -, -, -, hsub⟩ := hQ H0 F ρ hC V hV hVo
  choose S hS using hsub
  have hm : ∀ D f, f ∈ S D ↔ f ∈ CuspQuotientBidegreeFunctionals p ρ V D := fun D f => by rw [← hS D]; rfl
  have hJ : ∀ b, TotalAndWeightOneDegreeBelow j b ⊆ TotalDegreeBelow j := fun b d hd => hd.1
  have hcap : ∀ D D' f, f ∈ CuspQuotientBidegreeFunctionals p ρ V D → f ∈ CuspQuotientBidegreeFunctionals p ρ V D' → f ∈ CuspQuotientBidegreeFunctionals p ρ V (D ∩ D') := fun D D' f h h' =>
    ⟨h.1, h.2.1, fun y => by rw [← hinf]; exact ⟨h.2.2 y, h'.2.2 y⟩⟩
  have main := filtration_from_first_two_steps ℂ_[p] (F → ℂ_[p]) {i : Fin R // w i = 1} T (fun i => L i.1) (fun b => S (TotalAndWeightOneDegreeBelow j b))
    ?_ (fun b f hf => (hm _ _).2 (hLa _ (hJ b) f ((hm _ _).1 hf)).1) ?_ ?_
    (fun f hf => h1 V hV hVo hN0 f ((hm _ _).1 hf))
    (fun f hf => h2 V hV hVo hN0 f ((hm _ _).1 hf))
  · intro f hf
    refine main j f ((hm _ _).2 (polyDifference_subset_of_subset p ρ V ?_ hf))
    intro d hd
    refine ⟨hd, ?_⟩
    have : d.1 + d.2 < j := hd
    omega
  · refine (Submodule.eq_bot_iff _).2 fun f hf => funext fun y => ?_
    have hf' := (hm _ _).1 hf
    have h0 : BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow j 0) = ⊥ := Submodule.span_eq_bot.2 fun h ⟨d, hd, _⟩ => absurd hd.2 (by omega)
    have := hf'.2.2 y
    rw [h0, Submodule.mem_bot] at this
    have e := congrFun this 1
    simpa [dy, hf'.2.1] using e
  · intro b b' f hf
    have hfJ := polyDifference_subset_of_subset p ρ V (hJ b') ((hm _ _).1 hf)
    constructor
    · intro h i
      have := (hLa _ (hJ (b + 1)) f ((hm _ _).1 h)).2 i.1
      rw [i.2] at this
      refine (hm _ _).2 (polyDifference_subset_of_subset p ρ V ?_ this)
      rintro ⟨a, b⟩ h
      simp [auxiliaryTransform, TotalAndWeightOneDegreeBelow] at h ⊢
      omega
    · intro h
      have := hLc {1} {d | d.2 < b + 1} f hfJ (fun i hi => by
        have hi' : w i = 1 := hi
        rw [hi']
        refine polyDifference_subset_of_subset p ρ V ?_ ((hm _ _).1 (h ⟨i, hi'⟩))
        rintro ⟨a, b⟩ h
        simp [auxiliaryTransform, TotalAndWeightOneDegreeBelow] at h ⊢
        omega) (fun d _ _ h1 => by have := h1 rfl; show d.2 < b + 1; omega)
      exact (hm _ _).2 (hcap _ _ f hfJ this)
  · intro b f hf i
    have := hLb f (polyDifference_subset_of_subset p ρ V (hJ b) ((hm _ _).1 hf)) i.1
    rw [i.2] at this
    simpa using this
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
