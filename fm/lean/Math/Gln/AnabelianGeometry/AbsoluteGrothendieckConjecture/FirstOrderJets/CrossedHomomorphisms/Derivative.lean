import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CrossedHomomorphisms.LeibnizRule

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CrossedHomomorphisms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {W : Submodule ℂ_[p] (F → ℂ_[p])} {T : Module.End ℂ_[p] (F → ℂ_[p])}

theorem linearMap_apply_eq_sum_coord_mul {ι : Type} [Fintype ι] (B : Module.Basis ι ℂ_[p] W) (L : W →ₗ[ℂ_[p]] (F → ℂ_[p])) (m : W) (z : F) :
    L m z = ∑ i, B.coord i m * L (B i) z := by
  conv_lhs => rw [← B.sum_repr m]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.coord_apply]

variable [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} (p2 : p ≠ 2) (hT : IsSen p (ac p ρ) T)
  (hW : IsStableFunctionSpace p T W) (hWn : ∀ m ∈ W, m ∈ Fn p (ac p ρ)) (hEn : ∀ f ∈ DifferencesInSpace p W, f ∈ Fn p (ac p ρ))
include p2 hT hW hWn hEn

theorem T_dif {f : F → ℂ_[p]} (hf : f ∈ DifferencesInSpace p W) (y : F) : (fun w : F => T f (w * y) - T f w) ∈ W := by
  have := hW.fin
  let B := Module.finBasis ℂ_[p] W
  let g := fun i (y : F) => B.coord i ⟨_, hf.2.2 y⟩
  have e := fun w => leibniz_rule_of_difference_eq_sum_mul p2 hT (a := fun i => (B i : F → ℂ_[p])) (g := g) (fun i => hWn _ (B i).2)
    (fun i => hEn _ (coord_difference_mem_differencesInSpace hW hf (B.coord i))) (hEn f hf) (hEn f hf)
    (fun w y => (linearMap_apply_eq_sum_coord_mul B W.subtype ⟨_, hf.2.2 y⟩ w).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)) w y
  convert W.sum_mem (t := Finset.univ) fun i _ =>
    W.add_mem (W.smul_mem (g i y) (hW.st _ (B i).2)) (W.smul_mem (T (g i) y) (B i).2) using 1
  funext w
  rw [e, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem adjoint_operator_crossedHom {Φ : W →ₗ[ℂ_[p]] (F → ℂ_[p])} (hΦ : Φ ∈ CrossedHomsToDual p W) : Crs W (adT T W hW.st Φ) := by
  have := hW.fin
  intro m m' y z hm
  obtain rfl : m' = leftTranslateInSpace hW y m := Subtype.ext hm
  let B := Module.finBasis ℂ_[p] W
  let T0 := T.restrict hW.st
  let a := fun i (y : F) => B.coord i (leftTranslateInSpace hW y m)
  have ha : ∀ i, a i ∈ Fn p (ac p ρ) := fun i => hWn _ (coord_leftTranslateInSpace_mem hW (B.coord i) m)
  have h0 : (0 : F → ℂ_[p]) ∈ Fn p (ac p ρ) := hWn _ W.zero_mem
  have hΦn : ∀ m, Φ m ∈ Fn p (ac p ρ) := fun m => hEn _ (crossedHom_apply_mem_differencesInSpace hW hΦ m)
  have e1 : leftTranslateInSpace hW y (T0 m) = ∑ i, T (a i) y • B i + T0 (leftTranslateInSpace hW y m) := by
    refine Subtype.ext (funext fun w => ?_)
    have e := leibniz_rule_of_difference_eq_sum_mul p2 hT (g := fun i => (B i : F → ℂ_[p])) ha (fun i => hWn _ (B i).2) (hWn _ m.2) h0
      (fun y w => (sub_zero _).trans (linearMap_apply_eq_sum_coord_mul B W.subtype (leftTranslateInSpace hW y m) w)) y w
    have e' := linearMap_apply_eq_sum_coord_mul B (T.comp W.subtype) (leftTranslateInSpace hW y m) w
    rw [map_zero, Pi.zero_apply, sub_zero, Finset.sum_add_distrib] at e
    rw [Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Finset.sum_apply]
    exact e.trans (congrArg₂ _ rfl e'.symm)
  have e2 := leibniz_rule_of_difference_eq_sum_mul p2 hT (g := fun i => Φ (B i)) ha (fun i => hΦn _) (hΦn m) (hΦn m)
    (fun y z => (hΦ.2 m (leftTranslateInSpace hW y m) y z rfl).trans (linearMap_apply_eq_sum_coord_mul B Φ _ z)) y z
  have e3 := hΦ.2 (T0 m) (leftTranslateInSpace hW y (T0 m)) y z rfl
  have e4 : T (Φ (leftTranslateInSpace hW y m)) z = ∑ i, a i y * T (Φ (B i)) z := linearMap_apply_eq_sum_coord_mul B (T.comp Φ) (leftTranslateInSpace hW y m) z
  rw [e1, map_add, map_sum, Pi.add_apply, Finset.sum_apply] at e3
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at e3
  rw [Finset.sum_add_distrib] at e2
  show (T (Φ m) (y * z) - Φ (T0 m) (y * z)) - (T (Φ m) y - Φ (T0 m) y) =
    T (Φ (leftTranslateInSpace hW y m)) z - Φ (T0 (leftTranslateInSpace hW y m)) z
  linear_combination e2 - e3 - e4

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CrossedHomomorphisms
