import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DifferenceEquations.ExtensionByZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DifferenceEquations.SolutionOnSubgroup
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.DifferenceEquations
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V : Subgroup F}

theorem int_h_mem (h0 : V → ℂ_[p]) (u' : F ⧸ V → V → ℂ_[p]) (v : V) : int_h p V h0 u' v = h0 v := by
  simp [int_h, int_ext_mem]

theorem int_h_r (h0 : V → ℂ_[p]) (u' : F ⧸ V → V → ℂ_[p]) (x : V) :
    dy p V (int_h p V h0 u') (x : F) = fun v => h0 (v * x) - h0 v := by
  funext v
  simp only [dy]
  rw [← Subgroup.coe_mul, int_h_mem, int_h_mem]

theorem int_h_q (hN : V.Normal) (h0 : V → ℂ_[p]) (u' : F ⧸ V → V → ℂ_[p]) (q : F ⧸ V) (ho : q.out ∉ V) :
    dy p V (int_h p V h0 u') q.out = u' q := by
  funext v
  simp only [dy]
  have hvo : (v : F) * q.out ∉ V := fun h => ho (by simpa using V.mul_mem (V.inv_mem v.2) h)
  have hmk : (QuotientGroup.mk ((v : F) * q.out) : F ⧸ V) = q := by
    rw [int_mk_eq hN (x := q.out) (by simp)]
    exact QuotientGroup.out_eq' q
  rw [int_h_mem]
  simp only [int_h, if_neg hvo, hmk, mul_inv_cancel_right, int_ext_mem]
  ring

theorem int_h_norm (h0 : V → ℂ_[p]) (u' : F ⧸ V → V → ℂ_[p]) (C : ℝ) (hC : 0 ≤ C)
    (h1 : ∀ v, ‖h0 v‖ ≤ C) (h2 : ∀ q v, ‖u' q v‖ ≤ C) (y : F) : ‖int_h p V h0 u' y‖ ≤ C := by
  unfold int_h
  split_ifs
  · exact int_ext_norm p V h0 C hC h1 y
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (int_ext_norm p V h0 C hC h1 _) (int_ext_norm p V _ C hC (h2 _) _))
end

theorem int_of (hMAG : MagnusExpansion p) (hQF : BidegreeSpaceBasicProperties p) : FreeOnDifferentials p := by
  intro H0 F _ _ _ _ _ _ ρ hC V hN hVo R b hb D hD hL
  refine ⟨fun e he he1 hr hq => int_first p H0 F ρ hC V hN hVo R b hb hMAG hQF D hD hL e he he1 hr hq,
    fun u u' hu hu' => ?_⟩
  obtain ⟨-, hcont, -⟩ := hQF H0 F ρ hC V hN hVo
  obtain ⟨h0, hc, h1, hs, hbd⟩ := exists_bounded_solution_difference_eq p H0 F ρ hC V hN hVo R b hb hMAG hQF D hD u hu
  have hr : ∀ r, dy p V (int_h p V h0 u') ((b r : V) : F) = u r := fun r => by
    rw [int_h_r]; funext v; exact hs r v
  have hq : ∀ q : F ⧸ V, q.out ∉ V → dy p V (int_h p V h0 u') q.out = u' q :=
    fun q ho => int_h_q p hN h0 u' q ho
  have hcF : Continuous (int_h p V h0 u') :=
    int_h_cont p hN hVo h0 u' hc fun q => hcont D _ (hu' q)
  have h1F : int_h p V h0 u' 1 = 0 := by
    have := int_h_mem p h0 u' 1
    simpa [h1] using this
  refine ⟨int_h p V h0 u', int_first p H0 F ρ hC V hN hVo R b hb hMAG hQF D hD hL _ hcF h1F
      (fun r => by rw [hr]; exact hu r) (fun q ho => by rw [hq q ho]; exact hu' q), hr, hq, ?_⟩
  intro C hC0 hur hu'q y
  exact int_h_norm p h0 u' C hC0 (hbd C hC0 hur) hu'q y

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.DifferenceEquations
