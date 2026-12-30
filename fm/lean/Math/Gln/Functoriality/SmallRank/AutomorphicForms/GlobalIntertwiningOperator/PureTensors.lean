import Gln.Functoriality.SmallRank.LFunctions.LocalSections.ZetaIntegralUntwisting
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.PureTensorContourShift
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics

theorem tens {V ι : Type} [Fintype ι] [DecidableEq V] {X : V → Type} [∀ v, Nonempty (X v)]
    (a : ι → ∀ v, X v → ℂ) (ℓ : ι → V → ℂ) (T : Finset V)
    (hL : ∀ v ∈ T, ∀ c : ι → ℂ, (∀ x, ∑ i, c i * a i v x = 0) → ∑ i, c i * ℓ i v = 0) (c : ι → ℂ)
    (h : ∀ x : ∀ v, X v, ∑ i, c i * ∏ v ∈ T, a i v (x v) = 0) : ∑ i, c i * ∏ v ∈ T, ℓ i v = 0 := by
  induction T using Finset.induction_on generalizing c with
  | empty => simpa using h fun v => Classical.arbitrary _
  | insert w T hw ih =>
    simp only [Finset.prod_insert hw, ← mul_assoc] at h ⊢
    refine ih (fun v hv => hL v (Finset.mem_insert_of_mem hv)) _ fun x => ?_
    have := hL w (Finset.mem_insert_self _ _) (fun i => c i * ∏ v ∈ T, a i v (x v)) fun y => by
      rw [← h (Function.update x w y)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.update_self, mul_right_comm]
      congr 1
      exact Finset.prod_congr rfl fun v hv => by
        rw [Function.update_of_ne (by rintro rfl; exact hw hv)]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
theorem eqR {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) {X : ℝ}
    (h : ∀ s : ℂ, X < s.re → f s = g s) (s) : f s = g s :=
  congrFun (LF.eq_of_half hf hg 1 X one_ne_zero fun s hs => h s (by simpa using hs)) s
theorem exists_reference_sections {Y : Type} (B : ℂ → Y → ℂ) (Occ : (Y → ℂ) → Prop) :
    ∃ (k : ℕ) (m0 : Fin k → ℂ → ℂ) (F0 : Fin k → Y → ℂ) (E : ℂ → ℂ), Differentiable ℂ E ∧ E ≠ 0 ∧
      (∀ j, Differentiable ℂ (m0 j) ∧ Occ (F0 j)) ∧ ∀ (k' : ℕ) (c : Fin k' → ℂ → ℂ) (FR : Fin k' → Y → ℂ)
      (G : ℂ → ℂ), (∀ j, Differentiable ℂ (c j) ∧ Occ (FR j)) → Differentiable ℂ G →
      (∃ X : ℝ, ∀ s : ℂ, X < s.re → ∀ y, ∑ j, c j s * FR j y = G s * B s y) →
      ∀ s y, E s * ∑ j, c j s * FR j y = G s * ∑ j, m0 j s * F0 j y := by
  by_cases Q : ∃ (k : ℕ) (c : Fin k → ℂ → ℂ) (FR : Fin k → Y → ℂ) (G : ℂ → ℂ), Differentiable ℂ G ∧ G ≠ 0 ∧
      (∀ j, Differentiable ℂ (c j) ∧ Occ (FR j)) ∧
      ∃ X : ℝ, ∀ s : ℂ, X < s.re → ∀ y, ∑ j, c j s * FR j y = G s * B s y
  · obtain ⟨k, m0, F0, E, h1, h2, h3, X, h4⟩ := Q
    refine ⟨k, m0, F0, E, h1, h2, h3, fun k' c FR G hc hG ⟨X', h⟩ s y => ?_⟩
    refine eqR (f := fun s => E s * ∑ j, c j s * FR j y) (g := fun s => G s * ∑ j, m0 j s * F0 j y)
      (h1.mul (.fun_sum fun j _ => (hc j).1.mul_const _)) (hG.mul (.fun_sum fun j _ => (h3 j).1.mul_const _))
      (X := max X X') (fun s hs => ?_) s
    rw [h s (lt_of_le_of_lt (le_max_right _ _) hs), h4 s (lt_of_le_of_lt (le_max_left _ _) hs)]
    ring
  · refine ⟨0, Fin.elim0, Fin.elim0, 1, differentiable_const _, one_ne_zero, fun j => j.elim0,
      fun k' c FR G hc hG ⟨X', h⟩ s y => ?_⟩
    have : G = 0 := by_contra fun h0 => Q ⟨k', c, FR, G, hG, h0, hc, X', h⟩
    subst this
    have := eqR (f := fun s => ∑ j, c j s * FR j y) (g := 0) (.fun_sum fun j _ => (hc j).1.mul_const _)
      (differentiable_const _) (X := X') (fun s hs => by rw [h s hs]; simp) s
    simpa using this
theorem zeros_count {E : ℂ → ℂ} (h : Differentiable ℂ E) (h0 : E ≠ 0) : {s | E s = 0}.Countable := by
  have ha : AnalyticOnNhd ℂ E Set.univ := fun s _ => h.analyticAt s
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with e | e
  · exact absurd (funext fun s => e (Set.mem_univ s)) h0
  · have : IsDiscrete {s | E s = 0} := by
      have := isDiscrete_of_codiscreteWithin (s := {s | E s = 0}) (U := Set.univ) e
      simpa using this
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete this
theorem tprod_split {V : Type} (Z : V → ℂ) (T : Finset V) (h : Multipliable fun v : {v // v ∉ T} => Z v) :
    ∏' v, Z v = (∏ v ∈ T, Z v) * ∏' v : {v // v ∉ T}, Z v :=
  ((T.hasProd Z).mul_compl (s := (T : Set V)) h.hasProd).tprod_eq
theorem tprod_split2 {V : Type} [DecidableEq V] (a : V → ℂ) {S T : Finset V} (hST : S ⊆ T)
    (h : Multipliable fun v : {v // v ∉ S} => a v) (h' : Multipliable fun v : {v // v ∉ T} => a v) :
    ∏' v : {v // v ∉ S}, a v = (∏ v ∈ T \ S, a v) * ∏' v : {v // v ∉ T}, a v := by
  have e1 : (fun v : {v // v ∉ S} => if v.1 ∈ S then 1 else a v) = fun v : {v // v ∉ S} => a v :=
    funext fun v => if_neg v.2
  have e2 : (fun v : {v // v ∉ T} => if v.1 ∈ S then 1 else a v) = fun v : {v // v ∉ T} => a v :=
    funext fun v => if_neg fun h => v.2 (hST h)
  have a1 := tprod_split (fun v => if v ∈ S then 1 else a v) S (e1 ▸ h)
  have a2 := tprod_split (fun v => if v ∈ S then 1 else a v) T (e2 ▸ h')
  rw [e1, Finset.prod_eq_one fun v hv => if_pos hv, one_mul] at a1
  rw [e2, ← Finset.prod_sdiff hST, Finset.prod_eq_one (s := S) fun v hv => if_pos hv, mul_one,
    Finset.prod_congr rfl fun v hv => if_neg (Finset.mem_sdiff.1 hv).2] at a2
  rw [← a1, a2]
theorem sph_red {V ι : Type} [Fintype ι] [DecidableEq V] {X : V → Type} (a : ι → ∀ v, X v → ℂ)
    (b : ∀ v, X v → ℂ) (e : ∀ v, X v) (c : ι → ℂ) {S T : Finset V} (hST : S ⊆ T)
    (h : ∀ v ∈ T \ S, ∀ x : ∀ v, X v, ∑ i, c i * ∏ v ∈ T, a i v (x v) =
      (∑ i, c i * ∏ v' ∈ T, a i v' (Function.update x v (e v) v')) * b v (x v)) (x : ∀ v, X v) :
    ∑ i, c i * ∏ v ∈ T, a i v (x v) =
      (∑ i, (c i * ∏ v ∈ T \ S, a i v (e v)) * ∏ v ∈ S, a i v (x v)) * ∏ v ∈ T \ S, b v (x v) := by
  have key : ∀ U : Finset V, U ⊆ T \ S → ∑ i, c i * ∏ v ∈ T, a i v (x v) =
      (∑ i, c i * ∏ v ∈ T, a i v (if v ∈ U then e v else x v)) * ∏ v ∈ U, b v (x v) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert w U hw ih =>
      intro hU
      rw [ih ((Finset.subset_insert _ _).trans hU), h w (hU (Finset.mem_insert_self _ _)),
        Finset.prod_insert hw, if_neg hw, mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun v _ => congrArg _ ?_)
      by_cases hv : v = w
      · subst hv; simp
      · simp [hv]
  rw [key _ le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.prod_sdiff hST, mul_assoc]
  congr 2
  · exact Finset.prod_congr rfl fun v hv => by rw [if_pos hv]
  · exact Finset.prod_congr rfl fun v hv => by rw [if_neg fun h => (Finset.mem_sdiff.1 h).2 hv]
end SymplecticTransfer.GlobalIntertwining
