import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspsJetsWeights.JetFunctionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CrossedHomomorphisms.Derivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.ExtensionByZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.MonomialWeights

namespace AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem derivative_eq_zero_on_stable_set (hp : p ≠ 2) {X : Type} {a : padicInertiaSubgroup p → X → X} {T : Module.End ℂ_[p] (X → ℂ_[p])}
    (hT : IsSen p a T) {f : X → ℂ_[p]} (hf : f ∈ Fn p a) {S : Set X} {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hS : ∀ σ ∈ H, ∀ y ∈ S, a σ y ∈ S) (h0 : ∀ y ∈ S, f y = 0) :
    ∀ y ∈ S, T f y = 0 := by
  classical
  let a' : padicInertiaSubgroup p → S → S := fun σ y => if h : a σ y ∈ S then ⟨a σ y, h⟩ else y
  obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main p hp S a'
  have h1 := (FiniteFunctionAlgebra.senOperatorEquivariance_holds p hp X S a a' T T' Subtype.val H hH
    (fun σ hσ y => by simp only [a', dif_pos (hS σ hσ y y.2)]) hT hT' f hf).2
  rw [show f ∘ (Subtype.val : S → X) = 0 from funext fun y => h0 y y.2, map_zero] at h1
  exact fun y hy => (congrFun h1 ⟨y, hy⟩).symm

variable {F : Type} [Group F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {T : Module.End ℂ_[p] (F → ℂ_[p])}

theorem inertiaAction_map_mul (σ : padicInertiaSubgroup p) (y z : F) : ac p ρ σ (y * z) = ac p ρ σ y * ac p ρ σ z := by
  unfold ac
  split_ifs
  exacts [map_mul _ _ _, rfl]

theorem inertiaAction_map_inv (σ : padicInertiaSubgroup p) (y : F) : ac p ρ σ y⁻¹ = (ac p ρ σ y)⁻¹ := by
  unfold ac
  split_ifs
  exacts [map_inv _ _, rfl]

theorem derivative_congr_on_stable_set (hp : p ≠ 2) (hT : IsSen p (ac p ρ) T) {f g : F → ℂ_[p]} (hf : f ∈ Fn p (ac p ρ))
    (hg : g ∈ Fn p (ac p ρ)) {S : Set F} {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hS : ∀ σ ∈ H, ∀ y ∈ S, ac p ρ σ y ∈ S) (h0 : ∀ y ∈ S, f y = g y) :
    ∀ y ∈ S, T f y = T g y := by
  obtain ⟨⟨A, hA⟩, -, -⟩ := Top.senFunctions_innerNilpotentAlgebraStep_holds p hp F (ac p ρ) T hT
  have hm : ∀ g, g ∈ A ↔ g ∈ Fn p (ac p ρ) := fun g => by rw [← hA]; rfl
  intro y hy
  have := derivative_eq_zero_on_stable_set hp hT ((hm _).1 (A.sub_mem ((hm _).2 hf) ((hm _).2 hg))) hH hS
    (fun z hz => sub_eq_zero.2 (h0 z hz)) y hy
  rwa [map_sub, Pi.sub_apply, sub_eq_zero] at this

theorem derivative_leibniz_on_stable_sets (hp : p ≠ 2) (hT : IsSen p (ac p ρ) T) (m : F → F → F)
    (hm : ∀ σ y z, m (ac p ρ σ y) (ac p ρ σ z) = ac p ρ σ (m y z)) {S1 S2 : Set F} {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hS1 : ∀ σ ∈ H, ∀ y ∈ S1, ac p ρ σ y ∈ S1)
    (hS2 : ∀ σ ∈ H, ∀ y ∈ S2, ac p ρ σ y ∈ S2) {ι : Type} [Fintype ι] {a g : ι → F → ℂ_[p]}
    {h h1 h2 : F → ℂ_[p]} (ha : ∀ i, a i ∈ Fn p (ac p ρ)) (hg : ∀ i, g i ∈ Fn p (ac p ρ))
    (hh : h ∈ Fn p (ac p ρ)) (hh1 : h1 ∈ Fn p (ac p ρ)) (hh2 : h2 ∈ Fn p (ac p ρ))
    (hid : ∀ y ∈ S1, ∀ z ∈ S2, h (m y z) - h1 y - h2 z = ∑ i, a i y * g i z) :
    ∀ y ∈ S1, ∀ z ∈ S2, T h (m y z) - T h1 y - T h2 z = ∑ i, (T (a i) y * g i z + a i y * T (g i) z) := by
  let a2 : padicInertiaSubgroup p → F × F → F × F := fun σ z => (ac p ρ σ z.1, ac p ρ σ z.2)
  obtain ⟨T2, hT2⟩ := SenOperatorExistence.ext_main p hp (F × F) a2
  obtain ⟨⟨A, hA⟩, -, hder⟩ := Top.senFunctions_innerNilpotentAlgebraStep_holds p hp (F × F) a2 T2 hT2
  have hA' : ∀ g, g ∈ A ↔ g ∈ Fn p a2 := fun g => by rw [← hA]; rfl
  have nat := fun (ι' : F × F → F) (hι : ∀ σ ∈ (⊤ : Subgroup (padicInertiaSubgroup p)), ∀ z, ι' (a2 σ z) = ac p ρ σ (ι' z)) =>
    FiniteFunctionAlgebra.senOperatorEquivariance_holds p hp F (F × F) (ac p ρ) a2 T T2 ι' ⊤ isOpen_univ hι hT hT2
  have nM := nat (fun z => m z.1 z.2) fun σ _ z => hm σ _ _
  have n1 := nat Prod.fst fun _ _ _ => rfl
  have n2 := nat Prod.snd fun _ _ _ => rfl
  have hF : (h ∘ fun z : F × F => m z.1 z.2) - h1 ∘ Prod.fst - h2 ∘ Prod.snd -
      ∑ i, (a i ∘ Prod.fst) * (g i ∘ Prod.snd) ∈ A :=
    A.sub_mem (A.sub_mem (A.sub_mem ((hA' _).2 (nM _ hh).1) ((hA' _).2 (n1 _ hh1).1)) ((hA' _).2 (n2 _ hh2).1))
      (A.sum_mem fun i _ => A.mul_mem ((hA' _).2 (n1 _ (ha i)).1) ((hA' _).2 (n2 _ (hg i)).1))
  intro y hy z hz
  have key := derivative_eq_zero_on_stable_set hp hT2 ((hA' _).1 hF) (S := S1 ×ˢ S2) hH
    (fun σ hσ w hw => ⟨hS1 σ hσ _ hw.1, hS2 σ hσ _ hw.2⟩) (fun w hw => by
      simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Finset.sum_apply]
      exact sub_eq_zero.2 (hid _ hw.1 _ hw.2)) (y, z) ⟨hy, hz⟩
  rw [map_sub, map_sub, map_sub, map_sum, (nM _ hh).2, (n1 _ hh1).2, (n2 _ hh2).2, Finset.sum_congr rfl fun i _ =>
    (hder _ (n1 _ (ha i)).1 _ (n2 _ (hg i)).1).trans (by rw [(n1 _ (ha i)).2, (n2 _ (hg i)).2])] at key
  simpa only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Finset.sum_apply, Pi.add_apply, sub_eq_zero] using key

variable [TopologicalSpace F] [IsTopologicalGroup F]

theorem mul_left_mem_polynomial {V : Subgroup F} (hV : V.Normal) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ Pol p V j) (v : F) :
    (fun y => f (v * y)) ∈ Pol p V j := by
  refine ⟨hf.1.comp (continuous_const.mul continuous_id), fun l hl hn y => ?_⟩
  have e := SenOperatorOnFunctions.SenLeibnizRule.dif_comp_monoidHom (MulAut.conj v).toMonoidHom l (fun w => f (w * (v * y)))
  have h0 := hf.2 (l.map (MulAut.conj v).toMonoidHom) (fun u hu => by
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    exact hV.conj_mem u' (hl u' hu') v) (by simpa using hn) (v * y)
  rw [h0] at e
  simpa [mul_assoc] using e

theorem comp_mul_right_mem_pol {V : Subgroup F} {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ Pol p V j) (v : F) :
    (fun y => f (y * v)) ∈ Pol p V j :=
  ⟨hf.1.comp (continuous_id.mul continuous_const), fun l hl hn y => by
    simpa only [mul_assoc] using hf.2 l hl hn (y * v)⟩

omit [IsTopologicalGroup F] in
theorem mem_polynomial_succ_of_differences {V : Subgroup F} {j : ℕ} {f : F → ℂ_[p]} (hc : Continuous f)
    (h : ∀ v ∈ V, (fun z => f (v * z) - f z) ∈ Pol p V j) : f ∈ Pol p V (j + 1) := by
  refine ⟨hc, fun l hl hn y => ?_⟩
  cases l with
  | nil => simp at hn
  | cons v l =>
    have := (h v (hl v (by simp))).2 l (fun u hu => hl u (by simp [hu])) (by simpa using hn) y
    simpa only [dif, mul_assoc] using this

theorem polynomial_subset_polynomial_succ {V : Subgroup F} (hV : V.Normal) (j : ℕ) : Pol p V j ⊆ Pol p V (j + 1) := fun f hf =>
  mem_polynomial_succ_of_differences hf.1 fun v _ => ⟨(mul_left_mem_polynomial hV hf v).1.sub hf.1, fun l hl hn y => by
    rw [Top.top_dif_sub l (fun z => f (v * (z * y))) fun z => f (z * y), (mul_left_mem_polynomial hV hf v).2 l hl hn y,
      hf.2 l hl hn y, sub_zero]⟩

end
end AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
