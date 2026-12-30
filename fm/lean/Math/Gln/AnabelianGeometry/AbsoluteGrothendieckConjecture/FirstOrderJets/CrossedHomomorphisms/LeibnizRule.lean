import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.DualityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.ExtensionByZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.Differences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.DiagonalAction

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CrossedHomomorphisms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {W : Submodule ℂ_[p] (F → ℂ_[p])} {T : Module.End ℂ_[p] (F → ℂ_[p])}

theorem mem_pol_succ_of_differencesInSpace {V : Subgroup F} {j : ℕ} (hV : ∀ m ∈ W, m ∈ Pol p V j) {f : F → ℂ_[p]} (hf : f ∈ DifferencesInSpace p W) :
    f ∈ Pol p V (j + 1) := by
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

def differencesInSpaceSubmodule (W : Submodule ℂ_[p] (F → ℂ_[p])) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := DifferencesInSpace p W
  zero_mem' := ⟨continuous_const, rfl, fun y => by
    simp only [Pi.zero_apply, sub_self]
    exact W.zero_mem⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, by rw [Pi.add_apply, hf.2.1, hg.2.1, add_zero], fun y => by
    convert W.add_mem (hf.2.2 y) (hg.2.2 y) using 1
    funext w
    simp only [Pi.add_apply]
    ring⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, by rw [Pi.smul_apply, hf.2.1, smul_zero], fun y => by
    convert W.smul_mem c (hf.2.2 y) using 1
    funext w
    simp only [Pi.smul_apply, smul_sub]⟩

theorem linear_comp_mem_of_pointwise_mem [FiniteDimensional ℂ_[p] W] (S : Submodule ℂ_[p] (F → ℂ_[p])) (c : F → W)
    (hc : ∀ w, (fun y => (c y : F → ℂ_[p]) w) ∈ S) (l : W →ₗ[ℂ_[p]] ℂ_[p]) : (fun y => l (c y)) ∈ S := by
  have hl : l ∈ Submodule.span ℂ_[p] (Set.range fun w : F => (LinearMap.proj w).comp W.subtype) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker fun m hm => by
      rw [show m = 0 from Subtype.ext (funext fun w => (Submodule.mem_iInf _).1 hm w)]
      exact zero_mem _
  induction hl using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, rfl⟩ := h
    exact hc w
  | zero => exact S.zero_mem
  | add _ _ _ _ h1 h2 => exact S.add_mem h1 h2
  | smul c _ _ h1 => exact S.smul_mem c h1

section
variable [ClosedNormalSubgroupData F] (hW : IsStableFunctionSpace p T W)
def leftTranslateInSpace (y : F) (m : W) : W := ⟨lt y m, hW.lft _ m.2 y⟩

theorem coord_leftTranslateInSpace_mem (l : W →ₗ[ℂ_[p]] ℂ_[p]) (m : W) : (fun y => l (leftTranslateInSpace hW y m)) ∈ W := by
  have := hW.fin
  exact linear_comp_mem_of_pointwise_mem W _ (fun w => hW.rgt _ m.2 w) l

include hW in
theorem continuous_of_mem_translateSpace {m : F → ℂ_[p]} (hm : m ∈ W) : Continuous m := by
  obtain ⟨V, j, -, -, h⟩ := hW.pol
  exact (h m hm).1

include hW in
theorem coord_difference_mem_differencesInSpace {f : F → ℂ_[p]} (hf : f ∈ DifferencesInSpace p W) (l : W →ₗ[ℂ_[p]] ℂ_[p]) :
    (fun y => l ⟨_, hf.2.2 y⟩) ∈ DifferencesInSpace p W := by
  have := hW.fin
  refine linear_comp_mem_of_pointwise_mem (differencesInSpaceSubmodule W) (fun y => ⟨_, hf.2.2 y⟩) (fun w => ?_) l
  refine ⟨(hf.1.comp (continuous_const.mul continuous_id)).sub continuous_const, by simp, fun y => ?_⟩
  convert hW.lft _ (hf.2.2 y) w using 1
  funext u
  simp [lt, mul_assoc]

theorem crossedHom_apply_mem_differencesInSpace {Φ : W →ₗ[ℂ_[p]] (F → ℂ_[p])} (hW : IsStableFunctionSpace p T W) (hΦ : Φ ∈ CrossedHomsToDual p W) (m : W) :
    Φ m ∈ DifferencesInSpace p W := by
  refine ⟨hΦ.1 m, ?_, fun z => ?_⟩
  · have := hΦ.2 m m 1 1 (by funext w; simp [lt])
    rw [mul_one, sub_self] at this
    exact this.symm
  · convert coord_leftTranslateInSpace_mem hW ((LinearMap.proj z).comp Φ) m using 1
    funext w
    exact hΦ.2 m (leftTranslateInSpace hW w m) w z rfl
end

theorem leibniz_rule_of_difference_eq_sum_mul {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} (p2 : p ≠ 2) (hT : IsSen p (ac p ρ) T)
    {ι : Type} [Fintype ι] {a g : ι → F → ℂ_[p]} {h1 h2 : F → ℂ_[p]}
    (ha : ∀ i, a i ∈ Fn p (ac p ρ)) (hg : ∀ i, g i ∈ Fn p (ac p ρ)) (hh1 : h1 ∈ Fn p (ac p ρ))
    (hh2 : h2 ∈ Fn p (ac p ρ)) (hid : ∀ y z, h1 (y * z) - h2 y = ∑ i, a i y * g i z) (y z : F) :
    T h1 (y * z) - T h2 y = ∑ i, (T (a i) y * g i z + a i y * T (g i) z) := by
  obtain ⟨T2, hT2⟩ := SenOperatorExistence.ext_main p p2 (F × F) (SenLeibnizRule.diagonalPairAction p ρ)
  obtain ⟨_, _, hder⟩ := Top.senFunctions_innerNilpotentAlgebraStep_holds p p2 (F × F) (SenLeibnizRule.diagonalPairAction p ρ) T2 hT2
  have nat : ∀ ι' : F × F → F, (∀ σ ∈ (⊤ : Subgroup (padicInertiaSubgroup p)), ∀ z, ι' (SenLeibnizRule.diagonalPairAction p ρ σ z) = ac p ρ σ (ι' z)) →
      ∀ h ∈ Fn p (ac p ρ), h ∘ ι' ∈ Fn p (SenLeibnizRule.diagonalPairAction p ρ) ∧ T2 (h ∘ ι') = T h ∘ ι' :=
    fun ι' hι' h hh => FiniteFunctionAlgebra.senOperatorEquivariance_holds p p2 F (F × F) (ac p ρ) (SenLeibnizRule.diagonalPairAction p ρ) T T2 ι' ⊤ isOpen_univ hι' hT hT2 h hh
  have nM := nat (fun z : F × F => z.1 * z.2) fun σ _ z => by
    simp only [SenLeibnizRule.diagonalPairAction, ac]; split_ifs <;> simp [map_mul]
  have n1 := nat Prod.fst fun _ _ _ => rfl
  have n2 := nat Prod.snd fun _ _ _ => rfl
  have hLR : (h1 ∘ fun z : F × F => z.1 * z.2) - h2 ∘ Prod.fst =
      ∑ i, (a i ∘ Prod.fst) * (g i ∘ Prod.snd) := by
    funext z
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Finset.sum_apply]
    exact hid z.1 z.2
  have key := congrArg T2 hLR
  rw [map_sub, map_sum, (nM _ hh1).2, (n1 _ hh2).2, Finset.sum_congr rfl fun i _ =>
    (hder _ (n1 _ (ha i)).1 _ (n2 _ (hg i)).1).trans (by rw [(n1 _ (ha i)).2, (n2 _ (hg i)).2])] at key
  simpa only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Finset.sum_apply, Pi.add_apply] using
    congrFun key (y, z)

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CrossedHomomorphisms
