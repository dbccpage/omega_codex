import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.ValuesAndClasses
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm dv RiemannRochSubspace₄)
noncomputable section
variable {C : Type} [NontriviallyNormedField C] [CompleteSpace C] {A B : Type} [Fintype A] [Fintype B]

theorem hasStrictFDerivAt_add_sum_mul_comp {E : Type} [NormedAddCommGroup E] [NormedSpace C E] (φ : C → C) (ε : A → C → C) (d : C) (δ : A → C)
    (hφ : HasStrictDerivAt φ d 0) (hε : ∀ k : A, HasStrictDerivAt (ε k) (δ k) 0) (s : E →L[C] C)
    (l : A → E →L[C] C) : HasStrictFDerivAt (fun v : E => φ (s v) + ∑ k : A, l k v * ε k (s v))
      (d • s + ∑ k : A, ε k 0 • l k) 0 := by
  have hc : ∀ (f : C → C) (e : C), HasStrictDerivAt f e 0 → HasStrictFDerivAt (fun v : E => f (s v)) (e • s) 0 :=
    fun f e h => HasStrictDerivAt.comp_hasStrictFDerivAt_of_eq 0 h s.hasStrictFDerivAt (map_zero s).symm
  refine (hc φ d hφ).add (HasStrictFDerivAt.fun_sum fun k _ => ?_)
  have h := (l k).hasStrictFDerivAt (x := 0).mul (hc _ _ (hε k))
  simp only [map_zero, zero_smul, zero_add] at h
  exact h

theorem exists_implicit_function_of_linear_system [DecidableEq A] (φ : A → C → C) (ψ : B → C → C) (ε : A → A → C → C) (η : B → A → C → C)
    (hφ : ∀ i : A, φ i 0 = 0 ∧ ∃ d : C, HasStrictDerivAt (φ i) d 0)
    (hψ : ∀ j : B, ψ j 0 = 0 ∧ ∃ d : C, HasStrictDerivAt (ψ j) d 0 ∧ d ≠ 0)
    (hε : ∀ i k : A, ε i k 0 = (if k = i then 1 else 0) ∧ ∃ d : C, HasStrictDerivAt (ε i k) d 0)
    (hη : ∀ (j : B) (k : A), ∃ d : C, HasStrictDerivAt (η j k) d 0) :
    ∃ (l : (A → C) → (A → C)) (β : (A → C) → (B → C)) (L : (A → C) →L[C] (B → C)), β 0 = 0 ∧
      HasStrictFDerivAt β L 0 ∧ ∀ᶠ p : (A → C) × (B → C) in 𝓝 0,
        (∀ i : A, φ i (p.1 i) + ∑ k : A, l p.1 k * ε i k (p.1 i) = 0) ∧
        ((∀ j : B, ψ j (p.2 j) + ∑ k : A, l p.1 k * η j k (p.2 j) = 0) ↔ p.2 = β p.1) := by
  choose dφ hdφ using fun i => (hφ i).2
  choose dψ hdψ using fun i => (hψ i).2
  choose dε hdε using fun i k => (hε i k).2
  choose dη hdη using hη
  let s : A → ((A → C) × ((A → C) × (B → C))) →L[C] C := fun i =>
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst C _ _)
  let l : A → ((A → C) × ((A → C) × (B → C))) →L[C] C := fun i =>
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst C _ _).comp (ContinuousLinearMap.snd C _ _))
  let t : B → ((A → C) × ((A → C) × (B → C))) →L[C] C := fun i =>
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd C _ _).comp (ContinuousLinearMap.snd C _ _))
  have h1 := hasStrictFDerivAt_pi.2 fun i : A => hasStrictFDerivAt_add_sum_mul_comp (φ i) (ε i) (dφ i) (dε i) (hdφ i) (hdε i) (s i) l
  have h2 := hasStrictFDerivAt_pi.2 fun j : B => hasStrictFDerivAt_add_sum_mul_comp (ψ j) (η j) (dψ j) (dη j) (hdψ j).1 (hdη j) (t j) l
  obtain ⟨f', hf, hi⟩ : ∃ f' : ((A → C) × ((A → C) × (B → C))) →L[C] ((A → C) × (B → C)),
      HasStrictFDerivAt (fun v : (A → C) × ((A → C) × (B → C)) =>
        ((fun i : A => φ i (v.1 i) + ∑ k : A, v.2.1 k * ε i k (v.1 i)),
         (fun j : B => ψ j (v.2.2 j) + ∑ k : A, v.2.1 k * η j k (v.2.2 j)))) f' 0 ∧
      ∀ w : (A → C) × (B → C), f' (0, w) = 0 → w = 0 := by
    refine ⟨_, h1.prodMk h2, fun w hw => ?_⟩
    have e1 : w.1 = 0 := funext fun i => by
      have := congrFun (congrArg Prod.fst hw) i
      simpa [s, l, (hε i _).1] using this
    refine Prod.ext e1 (funext fun j => ?_)
    have := congrFun (congrArg Prod.snd hw) j
    simpa [t, l, e1, (hdψ j).2] using this
  have hv : (f' ∘L .inr C (A → C) ((A → C) × (B → C))).IsInvertible := by
    refine ⟨(LinearEquiv.ofInjectiveEndo (f' ∘L .inr C (A → C) ((A → C) × (B → C))).toLinearMap
      ((injective_iff_map_eq_zero _).2 hi)).toContinuousLinearEquiv, ?_⟩
    exact ContinuousLinearMap.ext fun _ => rfl
  have hd := hf.hasStrictFDerivAt_implicitFunctionOfProdDomain hv
  have he := hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hv
  have hg := hf.eventually_apply_implicitFunctionOfProdDomain hv
  have ht := hf.tendsto_implicitFunctionOfProdDomain hv
  generalize hf.implicitFunctionOfProdDomain hv = θ at hd he hg ht
  have h0 : θ 0 = 0 := he.self_of_nhds.1 rfl
  refine ⟨fun a => (θ a).1, fun a => (θ a).2, _, by simp [h0], hd.snd, ?_⟩
  have t1 : Tendsto (fun p : (A → C) × (B → C) => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have t2 : Tendsto (fun p : (A → C) × (B → C) => (p.1, ((θ p.1).1, p.2))) (𝓝 0)
      (𝓝 (0 : (A → C) × ((A → C) × (B → C)))) :=
    t1.prodMk_nhds (((continuous_fst.tendsto' (0 : (A → C) × (B → C)) 0 rfl).comp (ht.comp t1)).prodMk_nhds
      (continuous_snd.tendsto' _ _ rfl))
  filter_upwards [t1.eventually hg, t2.eventually he] with p p1 p2
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, (hφ _).1,
    (hψ _).1, Prod.mk.injEq, funext_iff] at p1 p2
  refine ⟨p1.1, fun h => ?_, fun h => h ▸ p1.2⟩
  exact (congrArg Prod.snd (p2.1 ⟨p1.1, h⟩)).symm

theorem eventually_eq_zero_of_sum_mul_eq_zero [DecidableEq A] (ε : A → A → C → C)
    (hε : ∀ i k : A, ε i k 0 = (if k = i then 1 else 0) ∧ ∃ d : C, HasStrictDerivAt (ε i k) d 0) :
    ∀ᶠ a : A → C in 𝓝 0, ∀ ν : A → C, (∀ i : A, ∑ k : A, ν k * ε i k (a i) = 0) → ν = 0 := by
  have h1 : ContinuousAt (fun a : A → C => (Matrix.of fun k i : A => ε i k (a i))) 0 :=
    continuousAt_pi.2 fun k => continuousAt_pi.2 fun i => by
      obtain ⟨d, hd⟩ := (hε i k).2
      exact ContinuousAt.comp_of_eq hd.hasDerivAt.continuousAt (continuous_apply i).continuousAt rfl
  have h2 : ContinuousAt (fun a : A → C => (Matrix.of fun k i : A => ε i k (a i)).det) 0 :=
    (continuous_id.matrix_det).continuousAt.comp h1
  have h3 : (Matrix.of fun k i : A => ε i k ((0 : A → C) i)) = 1 := by
    ext k i; simp [(hε i k).1, Matrix.one_apply]
  filter_upwards [h2.eventually_ne (y := 0) (by rw [h3, Matrix.det_one]; exact one_ne_zero)] with a ha ν hν
  exact Matrix.eq_zero_of_vecMul_eq_zero ha (funext fun i => hν i)

end
end AbsoluteGrothendieck.CurvePlaceCharts
