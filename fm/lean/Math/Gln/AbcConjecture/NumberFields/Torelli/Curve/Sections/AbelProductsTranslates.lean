import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace AbelEasyDirection

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {Λ : AddSubgroup W}

private lemma symplectic_add_left (x y l : W) : sy (x + y) l = sy x l + sy y l := by
  simp [sy]

private lemma symplectic_add_right (d x l : W) : sy d (x + l) = sy d x + sy d l := by
  simp [sy]

private lemma symplectic_sub_right (d x l : W) : sy d (x - l) = sy d x - sy d l := by
  simp [sy]

private lemma symplectic_swap₂ (x y : W) : sy y x = -sy x y := by
  simp only [sy]
  rw [← inner_conj_symm x y, Complex.conj_im, neg_neg]

private lemma analyticAt_comp [CompleteSpace W] {F : W → ℂ} (hF : Differentiable ℂ F) {f : ℂ → W} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) : AnalyticAt ℂ (fun z => F (f z)) z₀ :=
  Complex.analyticAt_iff_eventually_differentiableAt.2 <|
    hf.eventually_analyticAt.mono fun z hz => (hF (f z)).comp z hz.differentiableAt

omit [InnerProductSpace ℂ W] in
private lemma hol_mul (n n' : ℕ) (s s' : W → ℂ) :
    hol (n + n') (s * s') = fun z => hol n s z * hol n' s' z := by
  funext z
  simp only [hol, Pi.mul_apply]
  rw [show (π : ℂ) * ((n + n' : ℕ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) / 2
      = π * n * ((‖z‖ ^ 2 : ℝ) : ℂ) / 2 + π * n' * ((‖z‖ ^ 2 : ℝ) : ℂ) / 2 by push_cast; ring,
    exp_add]
  ring

private lemma zeros_mul [CompleteSpace W] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W}
    {Z : Multiset c.C} {n' : ℕ} {χ χ' s' : W → ℂ} {Z' : Multiset c.C} (h : Sec Λ n χ s)
    (h' : Sec Λ n' χ' s') (a : Hol n s) (a' : Hol n' s') :
    Sec Λ (n + n') (χ * χ') (s * s') ∧ Hol (n + n') (s * s') ∧
      (c.Zeros n s e Z → c.Zeros n' s' e Z' → c.Zeros (n + n') (s * s') e (Z + Z')) := by
  refine ⟨fun l hl => ⟨?_, fun x => ?_⟩, ?_, fun hZ hZ' P => ?_⟩
  · simp [Pi.mul_apply, (h l hl).1, (h' l hl).1]
  · simp only [Pi.mul_apply]
    rw [(h l hl).2, (h' l hl).2,
      show (π : ℂ) * I * ((n + n' : ℕ) : ℂ) * (sy l x : ℂ)
        = π * I * n * sy l x + π * I * n' * sy l x by push_cast; ring, exp_add]
    ring
  · change Differentiable ℂ (hol (n + n') (s * s'))
    rw [hol_mul]
    exact a.mul a'
  · have e1 : AnalyticAt ℂ (fun z => hol n s (c.lf P z - e)) (c.pt P) :=
      analyticAt_comp a ((c.an P).sub analyticAt_const)
    have e2 : AnalyticAt ℂ (fun z => hol n' s' (c.lf P z - e)) (c.pt P) :=
      analyticAt_comp a' ((c.an P).sub analyticAt_const)
    have := analyticOrderAt_mul e1 e2
    simp only [Curve.Zeros] at hZ hZ' ⊢
    rw [hol_mul]
    rw [show (fun z => hol n s (c.lf P z - e) * hol n' s' (c.lf P z - e))
      = (fun z => hol n s (c.lf P z - e)) * fun z => hol n' s' (c.lf P z - e) from rfl, this,
      hZ P, hZ' P]
    classical
    simp [Multiset.count_add]

private lemma hol_shift_eq (n : ℕ) (s : W → ℂ) (d y : W) :
    hol n (fun z => exp (π * I * n * sy d z) * s (z - d)) y
      = hol n s (y - d) * exp (π * n * innerSL ℂ d y - π * n * ((‖d‖ ^ 2 : ℝ) : ℂ) / 2) := by
  show exp (π * n * ((‖y‖ ^ 2 : ℝ) : ℂ) / 2) * (exp (π * I * n * sy d y) * s (y - d))
    = exp (π * n * ((‖y - d‖ ^ 2 : ℝ) : ℂ) / 2) * s (y - d)
      * exp (π * n * ⟪d, y⟫_ℂ - π * n * ((‖d‖ ^ 2 : ℝ) : ℂ) / 2)
  have hn : ‖y - d‖ ^ 2 = ‖y‖ ^ 2 - 2 * (⟪d, y⟫_ℂ).re + ‖d‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_re_symm]
    rfl
  have hu : ⟪d, y⟫_ℂ = ((⟪d, y⟫_ℂ).re : ℂ) + ((⟪d, y⟫_ℂ).im : ℂ) * I := (re_add_im _).symm
  have key : π * n * ((‖y‖ ^ 2 : ℝ) : ℂ) / 2 + π * I * n * sy d y
      = π * n * ((‖y - d‖ ^ 2 : ℝ) : ℂ) / 2
        + (π * n * ⟪d, y⟫_ℂ - π * n * ((‖d‖ ^ 2 : ℝ) : ℂ) / 2) := by
    rw [hn]
    simp only [sy]
    push_cast
    linear_combination (-(π * n : ℂ)) * hu
  calc _ = s (y - d) * exp (π * n * ((‖y‖ ^ 2 : ℝ) : ℂ) / 2 + π * I * n * sy d y) := by
        rw [exp_add]; ring
    _ = _ := by rw [key, exp_add]; ring

private lemma differentiable_phase (n : ℕ) (d : W) :
    Differentiable ℂ fun y : W => exp (π * n * innerSL ℂ d y - π * n * ((‖d‖ ^ 2 : ℝ) : ℂ) / 2) :=
  ((((innerSL ℂ d).differentiable).const_mul _).sub_const _).cexp

private lemma hol_shift {n : ℕ} {s : W → ℂ} (a : Hol n s) (d : W) :
    Hol n (fun z => exp (π * I * n * sy d z) * s (z - d)) := by
  change Differentiable ℂ (hol n _)
  have : hol n (fun z => exp (π * I * n * sy d z) * s (z - d))
      = fun y => hol n s (y - d) * exp (π * n * innerSL ℂ d y - π * n * ((‖d‖ ^ 2 : ℝ) : ℂ) / 2) :=
    funext (hol_shift_eq n s d)
  rw [this]
  exact (a.comp (differentiable_id.sub_const d)).mul (differentiable_phase n d)

private lemma zeros_shift [CompleteSpace W] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W}
    {Z : Multiset c.C} {χ : W → ℂ} (h : Sec Λ n χ s) (a : Hol n s) (d : W) :
    Sec Λ n (fun l => χ l * exp (2 * π * I * n * sy d l))
        (fun z => exp (π * I * n * sy d z) * s (z - d)) ∧
      (c.Zeros n s (e + d) Z → c.Zeros n (fun z => exp (π * I * n * sy d z) * s (z - d)) e Z) := by
  refine ⟨fun l hl => ⟨?_, fun x => ?_⟩, fun hZ P => ?_⟩
  · rw [norm_mul, (h l hl).1, one_mul,
      show (2 : ℂ) * π * I * n * sy d l = ((2 * π * n * sy d l : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  · have e1 : exp (π * I * n * sy d (x + l)) * exp (π * I * n * sy l (x - d))
        = exp (2 * π * I * n * sy d l) * exp (π * I * n * sy l x) * exp (π * I * n * sy d x) := by
      rw [symplectic_add_right, symplectic_sub_right, symplectic_swap₂ d l, ← exp_add, ← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    show exp (π * I * n * sy d (x + l)) * s (x + l - d)
      = (χ l * exp (2 * π * I * n * sy d l)) * exp (π * I * n * sy l x)
        * (exp (π * I * n * sy d x) * s (x - d))
    rw [show x + l - d = (x - d) + l by abel, (h l hl).2]
    linear_combination (χ l * s (x - d)) * e1
  · simp only [Curve.Zeros] at hZ ⊢
    rw [← hZ P]
    have e1 : AnalyticAt ℂ (fun z => hol n s (c.lf P z - (e + d))) (c.pt P) :=
      analyticAt_comp a ((c.an P).sub analyticAt_const)
    have e2 : AnalyticAt ℂ (fun z => exp (π * n * innerSL ℂ d (c.lf P z - e)
        - π * n * ((‖d‖ ^ 2 : ℝ) : ℂ) / 2)) (c.pt P) :=
      analyticAt_comp (differentiable_phase n d) ((c.an P).sub analyticAt_const)
    have : (fun z => hol n (fun z => exp (π * I * n * sy d z) * s (z - d)) (c.lf P z - e))
        = (fun z => hol n s (c.lf P z - (e + d))) * fun z => exp (π * n * innerSL ℂ d (c.lf P z - e)
          - π * n * ((‖d‖ ^ 2 : ℝ) : ℂ) / 2) := by
      funext z
      rw [hol_shift_eq, Pi.mul_apply, sub_sub]
    rw [this, analyticOrderAt_mul e1 e2, (e2.analyticOrderAt_eq_zero).2 (exp_ne_zero _), add_zero]

private lemma prod_sec [FiniteDimensional ℂ W] [DiscreteTopology Λ] {c : Curve Λ} {χ s : W → ℂ}
    (h : Sec Λ 1 χ s) (a : Hol 1 s) (L : Multiset (W × Multiset c.C))
    (hL : ∀ p ∈ L, c.Zeros 1 s p.1 p.2) :
    Sec Λ (Multiset.card L)
        (fun l => χ l ^ Multiset.card L * exp (2 * π * I * sy (L.map Prod.fst).sum l))
        (L.map fun p z => exp (π * I * ((1 : ℕ) : ℂ) * sy p.1 z) * s (z - p.1)).prod ∧
      Hol (Multiset.card L)
        (L.map fun p z => exp (π * I * ((1 : ℕ) : ℂ) * sy p.1 z) * s (z - p.1)).prod ∧
      c.Zeros (Multiset.card L)
        (L.map fun p z => exp (π * I * ((1 : ℕ) : ℂ) * sy p.1 z) * s (z - p.1)).prod 0
        (L.map Prod.snd).sum := by
  induction L using Multiset.induction_on with
  | empty =>
    refine ⟨fun l _ => ⟨by simp [sy], fun x => by simp [sy]⟩, ?_, fun P => ?_⟩
    · simp [Hol]
    · have e0 : (fun z => hol 0 (1 : W → ℂ) (c.lf P z - 0)) = fun _ => (1 : ℂ) := by
        funext z
        simp [hol]
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero,
        Multiset.count_zero, Multiset.card_zero, e0]
      exact_mod_cast (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.2 one_ne_zero
  | cons p L ih =>
    have hp : c.Zeros 1 s (0 + p.1) p.2 := by
      rw [zero_add]
      exact hL p (Multiset.mem_cons_self _ _)
    obtain ⟨hS, hH, hZ⟩ := ih fun q hq => hL q (Multiset.mem_cons_of_mem hq)
    obtain ⟨tS, tZ⟩ := zeros_shift (c := c) (e := 0) (Z := p.2) h a p.1
    obtain ⟨mS, mH, mZ⟩ := zeros_mul (c := c) (e := 0) (Z := p.2)
      (Z' := (L.map Prod.snd).sum) tS hS (hol_shift a p.1) hH
    have hχ : ((fun l => χ l * exp (2 * π * I * ((1 : ℕ) : ℂ) * sy p.1 l)) *
        fun l => χ l ^ Multiset.card L * exp (2 * π * I * sy (L.map Prod.fst).sum l))
        = fun l => χ l ^ (1 + Multiset.card L)
          * exp (2 * π * I * sy (p.1 + (L.map Prod.fst).sum) l) := by
      funext l
      simp only [Pi.mul_apply, symplectic_add_left, pow_add, pow_one, Nat.cast_one, mul_one, ofReal_add,
        mul_add, exp_add]
      ring
    rw [hχ] at mS
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.prod_cons, Multiset.sum_cons, Multiset.sum_cons, Nat.add_comm _ 1]
    exact ⟨mS, mH, mZ (tZ hp) hZ⟩

private lemma multisetDivisor_sum_cons [UptoGood] {X : Type} (A T : Multiset X) :
    divisorOfMultiset (A.map fun P => P ::ₘ T).sum = divisorOfMultiset A + Multiset.card A • divisorOfMultiset T := by
  induction A using Multiset.induction_on with
  | empty => simp [divisorOfMultiset]
  | cons P A ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, multisetDivisor_add, ih, Multiset.card_cons,
      ← Multiset.singleton_add P T, ← Multiset.singleton_add P A, multisetDivisor_add, multisetDivisor_add, add_smul,
      one_smul]
    abel

private lemma good_abelIf [UptoGood] [FiniteDimensional ℂ W] [DiscreteTopology Λ] {c : Curve Λ}
    {s : W → ℂ} {κ : W} (hg : c.Good s κ) (h : Level Λ 1 s) : c.AbelIf := by
  intro D hD hΛ
  classical
  obtain ⟨χ, hχ⟩ := h.1
  have ha : Hol 1 s := h.2.1
  obtain ⟨A, hA⟩ := exists_multisetDivisor.2 (posPart_nonneg D)
  obtain ⟨B, hB⟩ := exists_multisetDivisor.2 (negPart_nonneg D)
  have hAB : divisorOfMultiset A = D + divisorOfMultiset B := by
    rw [hA, hB]
    exact eq_add_of_sub_eq (posPart_sub_negPart D)
  have hcard : Multiset.card A = Multiset.card B := by
    have := congrArg Finsupp.degree hAB
    rw [map_add, hD, zero_add, multisetDivisor_degree, multisetDivisor_degree] at this
    exact_mod_cast this
  have hsum : c.aj D = c.sum A - c.sum B := by
    have := congrArg c.aj hAB
    rw [c.curve_abelJacobi_add, c.curve_abelJacobi_divisorOfMultiset, c.curve_abelJacobi_divisorOfMultiset] at this
    rw [this]
    abel
  obtain ⟨Q₀⟩ : Nonempty c.C := inferInstance
  obtain ⟨T, -, hT⟩ := hg (insert Q₀ (A + B).toFinset)
  have hmem : ∀ Q ∈ A + B, Q ∈ insert Q₀ (A + B).toFinset := fun Q hQ =>
    Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 hQ)
  have h₀ : c.Zeros 1 s (c.x Q₀ + c.sum T.val + κ) (Q₀ ::ₘ T.val) :=
    hT Q₀ (Finset.mem_insert_self _ _)
  have h₀' : c.Zeros 1 s (c.x Q₀ + c.sum T.val + κ - c.aj D) (Q₀ ::ₘ T.val) := by
    rw [sub_eq_add_neg]
    exact Curve.Zeros.add h h₀ (Λ.neg_mem hΛ)
  set f : c.C → W × Multiset c.C := fun P => (c.x P + c.sum T.val + κ, P ::ₘ T.val) with hf
  set L₁ := (c.x Q₀ + c.sum T.val + κ - c.aj D, Q₀ ::ₘ T.val) ::ₘ A.map f with hL₁
  set L₂ := (c.x Q₀ + c.sum T.val + κ, Q₀ ::ₘ T.val) ::ₘ B.map f with hL₂
  have z₁ : ∀ p ∈ L₁, c.Zeros 1 s p.1 p.2 := by
    intro p hp
    rcases Multiset.mem_cons.1 hp with rfl | hp
    · exact h₀'
    · obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hp
      exact hT P (hmem P (Multiset.mem_add.2 (Or.inl hP)))
  have z₂ : ∀ p ∈ L₂, c.Zeros 1 s p.1 p.2 := by
    intro p hp
    rcases Multiset.mem_cons.1 hp with rfl | hp
    · exact h₀
    · obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hp
      exact hT P (hmem P (Multiset.mem_add.2 (Or.inr hP)))
  obtain ⟨S₁, H₁, Y₁⟩ := prod_sec hχ ha L₁ z₁
  obtain ⟨S₂, H₂, Y₂⟩ := prod_sec hχ ha L₂ z₂
  have hc : Multiset.card L₁ = Multiset.card L₂ := by
    simp [hL₁, hL₂, hcard]
  have hmap : ∀ E : Multiset c.C, ((E.map f).map Prod.fst).sum
      = c.sum E + Multiset.card E • (c.sum T.val + κ) := by
    intro E
    simp only [hf, Multiset.map_map, Function.comp_def, add_assoc]
    rw [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate]
    rfl
  have hs : (L₁.map Prod.fst).sum = (L₂.map Prod.fst).sum := by
    rw [hL₁, hL₂, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      hmap, hmap, hcard, hsum]
    simp only [Curve.sum]
    abel
  have hd : divisorOfMultiset (L₁.map Prod.snd).sum - divisorOfMultiset (L₂.map Prod.snd).sum = D := by
    simp only [hL₁, hL₂, hf, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map,
      Function.comp_def]
    rw [multisetDivisor_add, multisetDivisor_add, multisetDivisor_sum_cons, multisetDivisor_sum_cons, hcard, hAB]
    abel
  rw [hc, hs] at S₁
  rw [hc] at H₁ Y₁
  have := Curve.Zeros.div S₁ S₂ H₁ H₂ Y₁ Y₂
  rw [hd] at this
  exact ⟨_, this⟩

end AbelEasyDirection

open AbelEasyDirection in
theorem abelSufficiencyLemmas_holds : AbelSufficiencyLemmasOf := by
  intro
  exact ⟨zeros_mul, zeros_shift, good_abelIf⟩

end AbcNumberFields.Torelli
