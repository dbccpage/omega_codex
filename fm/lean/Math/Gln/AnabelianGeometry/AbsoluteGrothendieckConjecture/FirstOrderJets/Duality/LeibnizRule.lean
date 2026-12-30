import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.Duality.CupProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.DiagonalAction

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {W : Submodule ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {j : ℕ}

theorem mem_pol_succ_of_mem_EE (hV : ∀ m ∈ W, m ∈ Pol p V j) {f : F → ℂ_[p]} (hf : f ∈ DifferencesInSpace p W) : f ∈ Pol p V (j + 1) := by
  refine ⟨hf.1, fun l hl hn y => ?_⟩
  rcases l.eq_nil_or_concat with rfl | ⟨l, v, rfl⟩
  · simp at hn
  rw [List.concat_eq_append] at hl hn ⊢
  have hl' : ∀ u ∈ l, u ∈ V := fun u hu => hl u (List.mem_append_left _ hu)
  have hn' : l.length = j := by simpa using hn
  have e1 := (hV _ (hf.2.2 (v * y))).2 l hl' hn' 1
  have e2 := (hV _ (hf.2.2 y)).2 l hl' hn' 1
  simp only [mul_one] at e1 e2
  rw [Top.top_dif_sub] at e1 e2
  rw [PolynomialFunctionDifferences.poly_dif_concat]
  simp only [mul_assoc]
  linear_combination e1 - e2

theorem sol_pol (hV : ∀ m ∈ W, m ∈ Pol p V j) {Φ : W →ₗ[ℂ_[p]] (F → ℂ_[p])} (hΦ : ∀ m, Φ m ∈ DifferencesInSpace p W)
    {f h : F → ℂ_[p]} (hd : ∀ y, inverseDifference f y ∈ W) (hh : coboundaryEqCupProduct Φ f h) : h ∈ Pol p V (j + 2) := by
  refine ⟨hh.1, fun l hl hn y => ?_⟩
  match l, hl, hn with
  | v :: u :: l, hl, hn =>
    have e1 := (mem_pol_succ_of_mem_EE hV (hΦ ⟨_, hd v⟩)).2 (u :: l) (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      (by simpa using hn) y
    rw [← e1]
    simp only [dif]
    congr 1
    funext z
    have e2 := hh.2 v (z * y) ⟨_, hd v⟩ rfl
    have e3 := hh.2 v (u * z * y) ⟨_, hd v⟩ rfl
    simp only [mul_assoc] at e2 e3 ⊢
    linear_combination e3 - e2

variable {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {T : Module.End ℂ_[p] (F → ℂ_[p])}
  (p2 : p ≠ 2) (hT : IsSen p (ac p ρ) T)
include p2 hT

theorem comp_inv_mem_and_operator_comm {f : F → ℂ_[p]} (hf : f ∈ Fn p (ac p ρ)) :
    (fun y => f y⁻¹) ∈ Fn p (ac p ρ) ∧ T (fun y => f y⁻¹) = fun y => T f y⁻¹ :=
  FiniteFunctionAlgebra.senOperatorEquivariance_holds p p2 F F _ _ T T (fun y => y⁻¹) ⊤ isOpen_univ
    (fun σ _ y => by simp only [ac]; split_ifs <;> simp) hT hT f hf

theorem operator_leibniz_on_square {ι : Type} [Fintype ι] {a g : ι → F → ℂ_[p]} {h1 h2 h3 : F → ℂ_[p]}
    (ha : ∀ i, a i ∈ Fn p (ac p ρ)) (hg : ∀ i, g i ∈ Fn p (ac p ρ)) (hh1 : h1 ∈ Fn p (ac p ρ))
    (hh2 : h2 ∈ Fn p (ac p ρ)) (hh3 : h3 ∈ Fn p (ac p ρ))
    (hid : ∀ y z, h1 (y * z) - h2 y - h3 z = ∑ i, a i y * g i z) (y z : F) :
    T h1 (y * z) - T h2 y - T h3 z = ∑ i, (T (a i) y * g i z + a i y * T (g i) z) := by
  obtain ⟨T2, hT2⟩ := SenOperatorExistence.ext_main p p2 (F × F) (SenLeibnizRule.diagonalPairAction p ρ)
  obtain ⟨_, _, hder⟩ := Top.senFunctions_innerNilpotentAlgebraStep_holds p p2 (F × F) (SenLeibnizRule.diagonalPairAction p ρ) T2 hT2
  have nat : ∀ ι' : F × F → F, (∀ σ ∈ (⊤ : Subgroup (padicInertiaSubgroup p)), ∀ z, ι' (SenLeibnizRule.diagonalPairAction p ρ σ z) = ac p ρ σ (ι' z)) →
      ∀ h ∈ Fn p (ac p ρ), h ∘ ι' ∈ Fn p (SenLeibnizRule.diagonalPairAction p ρ) ∧ T2 (h ∘ ι') = T h ∘ ι' :=
    fun ι' hι' h hh => FiniteFunctionAlgebra.senOperatorEquivariance_holds p p2 F (F × F) (ac p ρ) (SenLeibnizRule.diagonalPairAction p ρ) T T2 ι' ⊤ isOpen_univ hι' hT hT2 h hh
  have nM := nat (fun z : F × F => z.1 * z.2) fun σ _ z => by
    simp only [SenLeibnizRule.diagonalPairAction, ac]; split_ifs <;> simp [map_mul]
  have n1 := nat Prod.fst fun _ _ _ => rfl
  have n2 := nat Prod.snd fun _ _ _ => rfl
  have hLR : (h1 ∘ fun z : F × F => z.1 * z.2) - h2 ∘ Prod.fst - h3 ∘ Prod.snd =
      ∑ i, (a i ∘ Prod.fst) * (g i ∘ Prod.snd) := by
    funext z
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Finset.sum_apply]
    exact hid z.1 z.2
  have key := congrArg T2 hLR
  rw [map_sub, map_sub, map_sum, (nM _ hh1).2, (n1 _ hh2).2, (n2 _ hh3).2, Finset.sum_congr rfl fun i _ =>
    (hder _ (n1 _ (ha i)).1 _ (n2 _ (hg i)).1).trans (by rw [(n1 _ (ha i)).2, (n2 _ (hg i)).2])] at key
  simpa only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Finset.sum_apply, Pi.add_apply] using
    congrFun key (y, z)

theorem coord_inverseDifference_finite [ClosedNormalSubgroupData F] (hW : IsStableFunctionSpace p T W) (hE : ∀ f ∈ DifferencesInSpace p W, f ∈ Fn p (ac p ρ)) {f : F → ℂ_[p]}
    (hf : f ∈ DifferencesInSpace p W) (l : W →ₗ[ℂ_[p]] ℂ_[p]) :
    (fun y => l ⟨inverseDifference f y, inverseDifference_mem hW hf y⟩) ∈ Fn p (ac p ρ) := by
  have := hW.fin
  obtain ⟨A, hA⟩ := (Top.senFunctions_innerNilpotentAlgebraStep_holds p p2 F _ T hT).1
  have hl : l ∈ Submodule.span ℂ_[p] (Set.range fun w : F => (LinearMap.proj w).comp W.subtype) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker fun m hm => by
      rw [show m = 0 from Subtype.ext (funext fun w => (Submodule.mem_iInf _).1 hm w)]
      exact zero_mem _
  rw [← hA]
  induction hl using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, rfl⟩ := h
    have e : (fun u => f (w⁻¹ * u) - f w⁻¹) ∈ DifferencesInSpace p W :=
      ⟨(hf.1.comp (continuous_const.mul continuous_id)).sub continuous_const, by simp, fun y => by
        convert hW.lft _ (hf.2.2 y) w⁻¹ using 1
        funext u
        simp [lt, mul_assoc]⟩
    rw [hA]
    convert (comp_inv_mem_and_operator_comm p2 hT (hE _ e)).1 using 1
    funext y
    simp [inverseDifference]
  | zero => exact A.zero_mem
  | add _ _ _ _ h1 h2 => exact A.add_mem h1 h2
  | smul c _ _ h1 => exact A.smul_mem h1 c

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
