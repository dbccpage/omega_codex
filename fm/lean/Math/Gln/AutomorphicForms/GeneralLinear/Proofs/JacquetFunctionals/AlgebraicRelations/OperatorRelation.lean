import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.ExponentLoweringOperator

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetOperatorRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

open Polynomial

abbrev Fn (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := GL (Fin (n + 1)) 𝕜 → ℂ
abbrev Tm (n : ℕ) := ℂ[X] × List (Fin (n + 1) × Fin (n + 1))

def ev (T : List (Tm n)) (κ : ℂ) (g : Fn 𝕜 n) : Fn 𝕜 n := (T.map fun x => x.1.eval κ • holomorphicFieldWord x.2 g).sum

lemma ev_append (T T' : List (Tm n)) (κ : ℂ) (g : Fn 𝕜 n) : ev (T ++ T') κ g = ev T κ g + ev T' κ g := by
  simp [ev, List.map_append, List.sum_append]

lemma ev_scale (r : ℂ[X]) (T : List (Tm n)) (κ : ℂ) (g : Fn 𝕜 n) : ev (T.map fun x => (r * x.1, x.2)) κ g = r.eval κ • ev T κ g := by
  induction T with
  | nil => simp [ev]
  | cons x T ih =>
    simp only [ev, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, smul_add, eval_mul, mul_smul]

lemma ev_right (a l : Fin (n + 1)) (T : List (Tm n)) (κ : ℂ) (g : Fn 𝕜 n) : ev (T.map fun x => (x.1, x.2 ++ [(a, l)])) κ g = ev T κ (dH a l g) := by
  induction T with
  | nil => simp [ev]
  | cons x T ih =>
    simp only [ev, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    congr 2
    unfold holomorphicFieldWord
    rw [List.foldr_append]
    rfl

lemma ev_flat {α : Type} (l : List α) (F : α → List (Tm n)) (κ : ℂ) (g : Fn 𝕜 n) : ev (l.flatMap F) κ g = (l.map fun x => ev (F x) κ g).sum := by
  induction l with
  | nil => simp [ev]
  | cons x l ih => rw [List.flatMap_cons, ev_append, ih, List.map_cons, List.sum_cons]

lemma ev_mem (hk1d : InducedSpaceStability) (M : List CharacterEntry) (T : List (Tm n)) (κ : ℂ) (g : Fn 𝕜 n) (hg : g ∈ NormalisedPrincipalSeries M) : ev T κ g ∈ NormalisedPrincipalSeries (n := n + 1) M := by
  have hw : ∀ u : List (Fin (n + 1) × Fin (n + 1)), holomorphicFieldWord u g ∈ NormalisedPrincipalSeries (n := n + 1) M := by
    intro u
    induction u with
    | nil => exact hg
    | cons p u ih => exact (hk1d 𝕜 (n + 1) M _ _ ih ih).2.2.1 p.1 p.2
  induction T with
  | nil =>
    have := (hk1d 𝕜 (n + 1) M g g hg hg).1 (-1)
    simpa [ev] using this
  | cons x T ih =>
    simp only [ev, List.map_cons, List.sum_cons] at ih ⊢
    exact (hk1d 𝕜 (n + 1) M _ _ (hw x.2) ih).1 _

def FunctionalOperatorRelation (𝕜 : Type) [RCLike 𝕜] (γ : ℂ) (k : Fin (n + 1)) (T : List (Tm n)) : Prop :=
  ∀ (L : List CharacterEntry) (J J' : (Fn 𝕜 n) →ₗ[ℂ] ℂ), (∀ G ∈ NormalisedPrincipalSeries (sh1 L n (-tau 𝕜)), J (fun g => vv 0 g * G g) = J' G) →
    (∀ F ∈ NormalisedPrincipalSeries (n := n + 1) L, ∀ a b : Fin (n + 1), a < b → J (dH a b F) = (if a.val + 1 = b.val then γ else 0) * J F) →
    ∀ g ∈ NormalisedPrincipalSeries (sh1 L n (-tau 𝕜)), J (fun x => vv k x * g x) = J' (ev T (kap 𝕜 n (sh1 L n (-tau 𝕜))) g)

lemma exT (hk1d : InducedSpaceStability) (halg1 : JacquetIntegralRecursion) (γ : ℂ) (hγ : γ ≠ 0) : ∀ m : ℕ, ∀ k : Fin (n + 1), k.val = m → ∃ T, FunctionalOperatorRelation 𝕜 γ k T := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hk
    by_cases h0 : m = 0
    · refine ⟨[(1, [])], fun L J J' ha _ g hg => ?_⟩
      have hk0 : k = 0 := Fin.ext (by simp [hk, h0])
      rw [hk0, ha g hg]
      congr 1
      simp [ev, holomorphicFieldWord]
    · have hkn := k.2
      let a : Fin (n + 1) := ⟨m - 1, by omega⟩
      have hak : a.val + 1 = k.val := by show m - 1 + 1 = k.val; omega
      have hex : ∀ l : Fin (n + 1), l < k → ∃ T, FunctionalOperatorRelation 𝕜 γ l T := fun l hl => ih l.val (by have : l.val < k.val := hl; omega) l rfl
      choose! Tl hTl using hex
      let c : ℂ[X] := C γ⁻¹ * (C ((n : ℂ) + 1 - k.val) + X)
      let Fl : Fin (n + 1) → List (Tm n) := fun l => if l < k then
        ((Tl l).map fun x => (x.1, x.2 ++ [(a, l)])).map (fun x => (C (-γ⁻¹) * x.1, x.2)) ++ (if l = a then (Tl l).map (fun x => (c * x.1, x.2)) else []) else []
      refine ⟨(List.finRange (n + 1)).flatMap Fl, fun L J J' ha hb g hg => ?_⟩
      set κ := kap 𝕜 n (sh1 L n (-tau 𝕜)) with hκ
      have h := halg1 𝕜 n γ L J hb g hg a k hak
      rw [ev_flat, ← Fin.sum_univ_def, map_sum]
      have hterm : ∀ l : Fin (n + 1), J' (ev (Fl l) κ g) = γ⁻¹ * (if l < k then J (fun x => vv l x * (-dH a l g x + if l = a then ((n : ℂ) + 1 - k.val + κ) * g x else 0)) else 0) := by
        intro l
        by_cases hl : l < k
        · have hd : dH a l g ∈ NormalisedPrincipalSeries (n := n + 1) (sh1 L n (-tau 𝕜)) := (hk1d 𝕜 (n + 1) _ g g hg hg).2.2.1 a l
          have p1 := hTl l hl L J J' ha hb _ hd
          have p2 := hTl l hl L J J' ha hb g hg
          simp only [Fl, if_pos hl]
          rw [ev_append, ev_scale, ev_right, map_add, map_smul, ← p1]
          by_cases hla : l = a
          · have e : (fun x => vv l x * (-dH a l g x + if l = a then ((n : ℂ) + 1 - k.val + κ) * g x else 0)) =
                (-1 : ℂ) • (fun x => vv l x * dH a l g x) + ((n : ℂ) + 1 - k.val + κ) • fun x => vv l x * g x := by
              funext x; simp [hla]; ring
            rw [if_pos hla, ev_scale, map_smul, ← p2, e, map_add, map_smul, map_smul]
            simp only [c, eval_mul, eval_C, eval_add, eval_X, smul_eq_mul, eval_neg]
            ring
          · have e : (fun x => vv l x * (-dH a l g x + if l = a then ((n : ℂ) + 1 - k.val + κ) * g x else 0)) = (-1 : ℂ) • fun x => vv l x * dH a l g x := by
              funext x; simp [hla]
            rw [if_neg hla, e, map_smul]
            simp [ev]
        · simp only [Fl, if_neg hl]
          simp [ev]
      simp only [hterm]
      rw [← Finset.mul_sum, ← h, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul]

theorem main : InducedSpaceStability → PartitionOfUnityLeibnizRule → JacquetIntegralRecursion → ExponentListShiftRules → St_alg := by
  intro hk1d hvE halg1 _ 𝕜 _ n γ hγ
  have hex : ∀ k : Fin (n + 1), ∃ T, FunctionalOperatorRelation 𝕜 γ k T := fun k => exT hk1d halg1 γ hγ k.val k rfl
  choose T hT using hex
  let B : List (Fin (n + 1) × Tm n) := (List.finRange (n + 1)).flatMap fun k => (T k).map fun x => (k, x)
  refine ⟨Fin B.length, inferInstance, fun i => B[i.1].2.2, fun i => B[i.1].1, fun i => B[i.1].2.1, fun L J J' ha hb f hf => ?_⟩
  set M := sh1 L n (-tau 𝕜) with hM
  set κ := kap 𝕜 n M with hκ
  obtain ⟨-, v2, -, v4⟩ := hvE 𝕜 n f hf.1
  have hS : PolynomialDifferentialOperatorSum (fun i : Fin B.length => B[i.1].2.2) (fun i => B[i.1].1) (fun i => B[i.1].2.1) κ f = ∑ k, ev (T k) κ (fun g => ub k g * f g) := by
    unfold PolynomialDifferentialOperatorSum
    rw [Fin.sum_univ_fun_getElem B (fun y => y.2.1.eval κ • holomorphicFieldWord y.2.2 fun g => ub y.1 g * f g), Fin.sum_univ_def]
    simp only [B, List.map_flatMap, List.map_map]
    have : ∀ l : List (Fin (n + 1)), ((l.flatMap fun k => List.map ((fun y : Fin (n + 1) × Tm n => y.2.1.eval κ • holomorphicFieldWord y.2.2 fun g => ub y.1 g * f g) ∘ fun x => (k, x)) (T k))).sum =
        (l.map fun k => ev (T k) κ (fun g => ub k g * f g)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons k l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]; rfl
    exact this _
  have hu : ∀ k, (fun g => ub k g * f g) ∈ NormalisedPrincipalSeries (n := n + 1) M := fun k => (v4 L hf k).2
  rw [hS]
  refine ⟨?_, ?_⟩
  · have hsum : ∀ s : Finset (Fin (n + 1)), ∑ k ∈ s, ev (T k) κ (fun g => ub k g * f g) ∈ NormalisedPrincipalSeries (n := n + 1) M := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have := ev_mem hk1d M ([] : List (Tm n)) κ _ (hu 0)
        simpa [ev] using this
      | insert k s hk ih =>
        rw [Finset.sum_insert hk]
        have := (hk1d 𝕜 (n + 1) M _ _ (ev_mem hk1d M (T k) κ _ (hu k)) ih).1 1
        rwa [one_smul] at this
    exact hsum _
  · rw [map_sum]
    have e : f = ∑ k, fun x => vv k x * (ub k x * f x) := by
      funext x
      rw [Finset.sum_apply]
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, v2 x, one_mul]
    conv_lhs => rw [e]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => hT k L J J' ha hb _ (hu k)

end GeneralLinearForms.Proofs₂.JacquetOperatorRelation
