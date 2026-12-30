import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.Regularity
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.OneVariable
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
open Filter Topology Metric MvPolynomial Module Submodule

variable {X E I : Type*} [AddCommGroup X] [NormedAddCommGroup E] [NormedSpace ℝ E]

def translates (ζ : X → ℂ) (b : I → X) (x : X) (i : I) : ℂ := ζ (x + b i)

def derivAlong (j : E →+ X) (ζ : X → ℂ) (x : X) : E →L[ℝ] ℂ := fderiv ℝ (fun v => ζ (x + j v)) 0

theorem eq_zero_of_pderiv_mem {S : Set (MvPolynomial I ℂ)} (hS : ∀ P ∈ S, ∀ i, pderiv i P ∈ S)
    (hC : ∀ c, C c ∈ S → c = 0) {P : MvPolynomial I ℂ} (hP : P ∈ S) : P = 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, ∀ d : I →₀ ℕ, n ≤ d.degree → P.coeff d = 0 :=
    ⟨P.totalDegree + 1, fun _ => coeff_eq_zero_of_totalDegree_lt⟩
  induction n generalizing P with
  | zero => exact MvPolynomial.ext _ _ fun d => hn d (Nat.zero_le _)
  | succ n ih =>
    have h (i) : pderiv i P = 0 := ih (hS P hP i) fun d hd => by rw [coeff_pderiv, hn _ (by simpa), zero_mul]
    have : P = C (P.coeff 0) := MvPolynomial.ext _ _ fun d => by
      obtain rfl | hd := eq_or_ne d 0
      · simp
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
      have := coeff_pderiv (i := i) P (d - .single i 1)
      rw [h, Finsupp.sub_add_single_one_cancel hi] at this
      simpa [Nat.cast_add_one_ne_zero, hd.symm] using this
    rw [this] at hP ⊢
    rw [hC _ hP, map_zero]

variable [Fintype I]

theorem hasFDerivAt_eval {f : I → E → ℂ} {L : I → E →L[ℝ] ℂ} {x : E} (h : ∀ i, HasFDerivAt (f i) (L i) x)
    (P : MvPolynomial I ℂ) : HasFDerivAt (fun v => P.eval (f · v)) (∑ i, (pderiv i P).eval (f · x) • L i) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasFDerivAt_const c x
  | add P Q hP hQ => simpa [add_smul, Finset.sum_add_distrib] using hP.fun_add hQ
  | mul_X P i hP =>
    simpa [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, Pi.single_apply, apply_ite (eval _)]
      using hP.fun_mul (h i)

variable [TopologicalSpace X] [IsTopologicalAddGroup X] {j : E →+ X}

theorem not_linearIndependent_derivAlong {ζ : I → X → ℂ} (hj : Continuous j)
    (hc : ∀ i, ∀ᶠ x in generic X, ContinuousAt (ζ i) x)
    (hd : ∀ i, ∀ᶠ x in generic X, DifferentiableAt ℝ (fun v => ζ i (x + j v)) 0) {P : MvPolynomial I ℂ} (h0 : P ≠ 0)
    (hP : ∀ᶠ x in generic X, P.eval (ζ · x) = 0) :
    ∀ᶠ x in generic X, ¬LinearIndependent ℂ fun i => derivAlong j (ζ i) x := by
  by_contra! h
  refine h0 (eq_zero_of_pderiv_mem
    (S := {P | ∀ᶠ x in generic X, (LinearIndependent ℂ fun i => derivAlong j (ζ i) x) → P.eval (ζ · x) = 0})
    (fun P hP i => ?_) (fun c hc => by simpa using h.mp hc) (hP.mono fun _ h _ => h))
  filter_upwards [hP, eventually_all.2 hd, generic_eventually_eq_zero ((eventually_all.2 hc).mono fun x hx =>
    (continuous_eval P).continuousAt.comp (continuousAt_pi.2 hx))] with x h₁ h₂ h₃ hx
  have : Tendsto (x + j ·) (𝓝 0) (𝓝 x) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  simpa using Fintype.linearIndependent_iff.1 hx _ ((hasFDerivAt_eval (fun i => (h₂ i).hasFDerivAt) P).unique
    ((hasFDerivAt_const 0 0).congr_of_eventuallyEq (this.eventually (h₃ (h₁ hx))))) i

structure IsAdditionTheorem (ζ : X → ℂ) (b : I → X) (A B : (I → ℂ) × (I → ℂ) → ℂ) : Prop where
  continuousAt : ∀ᶠ x in generic X, ContinuousAt ζ x
  zero_mem : ∃ i, b i = 0
  num : ContDiff ℂ 1 A
  den : ContDiff ℂ 1 B
  ne_zero : ∀ᶠ q in generic (X × X), B (translates ζ b q.1, translates ζ b q.2) ≠ 0
  eq : ∀ᶠ q in generic (X × X),
    ζ (q.1 + q.2) * B (translates ζ b q.1, translates ζ b q.2) = A (translates ζ b q.1, translates ζ b q.2)

theorem continuousAt_translates {V : Type*} [TopologicalSpace V] {ζ : X → V}
    (h : ∀ᶠ x in generic X, ContinuousAt ζ x) (b : I → X) :
    ∀ᶠ x in generic X, ContinuousAt (fun x i => ζ (x + b i)) x :=
  (eventually_all.2 fun i => generic_add_const h (b i)).mono fun _ h =>
    continuousAt_pi.2 fun i => (h i).comp (f := (· + b i)) (by fun_prop)

namespace IsAdditionTheorem
variable {ζ : X → ℂ} {b : I → X} {A B : (I → ℂ) × (I → ℂ) → ℂ} (h : IsAdditionTheorem ζ b A B)
include h

theorem isAdditionLaw : IsAdditionLaw (translates ζ b) (fun x i => translates ζ b (x + b i))
    fun v i => A (v.1 i, v.2) / B (v.1 i, v.2) := by
  have hc := continuousAt_translates h.continuousAt b
  refine ⟨hc, ?_⟩
  filter_upwards [generic_fst (continuousAt_translates hc b),
    eventually_all.2 fun i => generic_add_const (h.ne_zero.and h.eq) (b i, 0)] with q hq he
  simp only [Prod.fst_add, Prod.snd_add, add_zero] at he
  refine ⟨hq, contDiffAt_pi.2 fun i =>
    .div (h.num.comp (by fun_prop)).contDiffAt (h.den.comp (by fun_prop)).contDiffAt (he i).1, funext fun i => ?_⟩
  rw [eq_div_iff (he i).1, ← (he i).2, translates, add_right_comm]

theorem exists_periods : ∃ N ∈ 𝓝 (0 : X), ∀ a, (∀ k : ℕ, k • a ∈ N) → ∀ᶠ w in generic X, ζ (w + a) = ζ w :=
  let ⟨N, hN, hp⟩ := h.isAdditionLaw.exists_periods
  let ⟨i, hi⟩ := h.zero_mem
  ⟨N, hN, fun a ha => (hp a ha).mono fun _ hw => by simpa [translates, hi] using congrFun hw i⟩

theorem differentiableAt [FiniteDimensional ℝ E] (hj : Continuous j) :
    ∀ᶠ w in generic X, DifferentiableAt ℝ (fun v => ζ (w + j v)) 0 :=
  let ⟨i, hi⟩ := h.zero_mem
  (h.isAdditionLaw.differentiableAt hj).mono fun _ hw => by simpa [translates, hi] using differentiableAt_pi.1 hw i

theorem exists_span_eq [FiniteDimensional ℝ E] (hj : Continuous j) :
    ∃ S, ∀ᶠ x in generic X, span ℂ (Set.range fun i => derivAlong j (translates ζ b · i) x) = S := by
  classical
  let S (x) := span ℂ (Set.range fun i => derivAlong j (translates ζ b · i) x)
  have hle : ∀ᶠ q in generic (X × X), S q.1 ≤ S q.2 := by
    filter_upwards [h.isAdditionLaw.transports, generic_snd (h.isAdditionLaw.differentiableAt hj)] with q ⟨M, hM⟩ hq
    refine span_le.2 (Set.range_subset_iff.2 fun i =>
      (mem_span_range_iff_exists_fun ℂ).2 ⟨LinearMap.toMatrix' M.1 i, ?_⟩)
    simp only [derivAlong, (hasFDerivAt_pi'.1 (hM.hasFDerivAt hj hq.hasFDerivAt) i).fderiv,
      (hasFDerivAt_pi'.1 hq.hasFDerivAt _).fderiv]
    ext v
    simpa [Matrix.mulVec, dotProduct] using congrFun (LinearMap.toMatrix'_mulVec M.1 _) i
  have he : ∀ᶠ q in generic (X × X), S q.1 = S q.2 :=
    (hle.and (generic_homeomorph (.prodComm X X) hle)).mono fun _ h => h.1.antisymm h.2
  obtain ⟨⟨w, y⟩, hq⟩ := (generic_nhds he).exists
  exact ⟨S w, (generic_exists he hq.curry_nhds.self_of_nhds).mono fun _ ⟨_, h₁, h₂⟩ => h₂.trans h₁.symm⟩

theorem differentiableAt_of_continuousAt {ℓ : ℂ →+ X} (hℓ : Continuous ℓ)
    (hd : ∀ᶠ x in generic X, DifferentiableAt ℂ (fun t => ζ (x + ℓ t)) 0) {w : X}
    (hw : ∀ᶠ x in 𝓝 w, ContinuousAt ζ x) : DifferentiableAt ℂ (fun t => ζ (w + ℓ t)) 0 := by
  have hc := h.isAdditionLaw.continuousAt
  obtain ⟨y, hx, hy⟩ := ((generic_homeomorph (.subLeft w) (generic_nhds hc)).and
    (generic_nhds (hc.and (eventually_all.2 fun i => generic_add_const hd (b i))))).exists
  have t₁ : Tendsto (fun q : (X × X) × ℂ => (q.1.1, q.1.2 + ℓ q.2)) (𝓝 ((w - y, y), 0)) (𝓝 (w - y, y)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t₂ : Tendsto (fun q : X × X => q.1 + q.2) (𝓝 (w - y, y)) (𝓝 w) := continuous_add.tendsto' _ _ (by simp)
  obtain ⟨P, hP, r, hr, H⟩ := eventually_prod_nhds_iff.1
    ((t₁.eventually ((hx.prod_nhds hy).and (t₂.eventually hw))).filter_mono nhds_prod_eq.ge)
  let l := 𝓝 (w - y, y) ⊓ 𝓟 {q | B (translates ζ b q.1, translates ζ b q.2) ≠ 0}
  have : l.NeBot := frequently_iff_neBot.1 (generic_frequently h.ne_zero _)
  refine differentiableAt_of_tendsto (l := l) (g := fun q t => ζ (q.1 + (q.2 + ℓ t))) ?_ ?_
  · filter_upwards [prod_mem_prod (inter_mem_inf hP (mem_principal_self _)) (ball_mem_nhds 0 hr)]
      with ⟨q, t⟩ ⟨⟨hq, h0⟩, ht⟩
    have hz : DifferentiableOn ℂ (fun t => (translates ζ b q.1, translates ζ b (q.2 + ℓ t))) (ball 0 r) :=
      (differentiableOn_const _).prodMk fun s hs => DifferentiableAt.differentiableWithinAt <|
        differentiableAt_pi.2 fun i => by
          rw [← add_zero s, ← differentiableAt_comp_add_left]
          simpa [translates, add_assoc, add_comm (b i)] using (H hq hs).1.2.2 i
    refine differentiableAt_of_mul_eq (h.num.differentiable_one.comp_differentiableOn hz)
      (h.den.differentiable_one.comp_differentiableOn hz) (by simpa using h0) (fun s hs => ?_) ht
      ((H hq ht).2.comp (f := fun t => q.1 + (q.2 + ℓ t)) (by fun_prop))
    obtain ⟨⟨h₁, h₂, -⟩, h₃⟩ := H hq hs
    exact tendsto_nhds_unique_of_frequently_eq ((h₃.tendsto.comp (continuous_add.tendsto _)).mul
      (h.den.continuous.continuousAt.comp (h₁.prodMap h₂))) (h.num.continuous.continuousAt.comp (h₁.prodMap h₂))
      (generic_frequently h.eq (q.1, q.2 + ℓ s))
  · have : Tendsto (w + ℓ ·) (𝓝 0) (𝓝 w) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [this.eventually hw] with t ht
    simp only [← add_assoc]
    exact ⟨ht.comp (f := (w + ℓ ·)) (by fun_prop),
      ht.tendsto.comp (((t₂.mono_left inf_le_left).comp tendsto_fst).add ((hℓ.tendsto t).comp tendsto_snd))⟩

end IsAdditionTheorem

structure IsAdditionFamily {J : Type} (ζ : J → X → ℂ) (t : ℕ) : Prop where
  addition : ∀ k, ∃ (I : Type) (_ : Fintype I) (b : I → X) (A B : _), IsAdditionTheorem (ζ k) b A B ∧
    ∀ i, ∃ l, ∀ x, translates (ζ k) b x i = ζ l x
  dependent : ∀ k : Fin (t + 1) → J, ∃ P : MvPolynomial (Fin (t + 1)) ℂ, P ≠ 0 ∧
    ∀ᶠ x in generic X, P.eval (fun i => ζ (k i) x) = 0

namespace IsAdditionFamily
variable {J : Type} {ζ : J → X → ℂ} {t : ℕ} (h : IsAdditionFamily ζ t)
include h

theorem exists_submodule [FiniteDimensional ℝ E] (hj : Continuous j) :
    ∃ S : Submodule ℂ (E →L[ℝ] ℂ), finrank ℂ S ≤ t ∧ ∀ k, ∀ᶠ x in generic X, derivAlong j (ζ k) x ∈ S := by
  choose I _ b A B hζ l hl using h.addition
  choose S hS using fun k => (hζ k).exists_span_eq hj
  refine ⟨⨆ k, S k, ?_, fun k => (hS k).mono fun x hx => mem_iSup_of_mem k (hx ▸ subset_span
    ((hζ k).zero_mem.imp fun i hi => by simp [translates, hi]))⟩
  have : FiniteDimensional ℂ (E →L[ℝ] ℂ) := .of_restrictScalars_finite ℝ _ _
  obtain ⟨s, hs⟩ := ((fg_iff_compact _).1 (IsNoetherian.noetherian (⨆ k, S k))).exists_finset_of_le_iSup S le_rfl
  let D (x) (i : Σ k : s, I k) := derivAlong j (ζ (l i.1 i.2)) x
  have hD (f : Fin (t + 1) → Σ k : s, I k) : ∀ᶠ x in generic X, ¬LinearIndependent ℂ fun i => D x (f i) :=
    let ⟨_, h0, hP⟩ := h.dependent fun i => l (f i).1 (f i).2
    not_linearIndependent_derivAlong hj (fun _ => (hζ _).continuousAt) (fun _ => (hζ _).differentiableAt hj) h0 hP
  obtain ⟨x, h₁, h₂⟩ := ((eventually_all.2 hD).and (s.eventually_all.2 fun k _ => hS k)).exists
  refine (finrank_mono (t := span ℂ (Set.range (D x))) (hs.trans (iSup₂_le fun k hk => h₂ k hk ▸ span_mono
    (Set.range_subset_iff.2 fun i => ⟨⟨⟨k, hk⟩, i⟩, by simp only [hl, D]⟩)))).trans (not_lt.1 fun ht => ?_)
  obtain ⟨v, hv, -, hi⟩ := exists_fun_fin_finrank_span_eq ℂ (Set.range (D x))
  choose f hf using hv
  exact h₁ (f ∘ Fin.castLE ht) (by simpa only [Function.comp_def, hf] using hi.comp _ (Fin.castLE_injective ht))

theorem exists_differentiableAt {m : Type} [Fintype m] {j : (m → ℝ) →+ X} (hj : Continuous j) :
    ∃ K : Submodule ℂ (m → ℂ), Fintype.card m ≤ t + finrank ℂ K ∧ ∀ n ∈ K, ∀ k w,
      (∀ᶠ x in 𝓝 w, ContinuousAt (ζ k) x) → DifferentiableAt ℂ (fun t => ζ k (w + j (line n t))) 0 := by
  classical
  obtain ⟨S, ht, hS⟩ := h.exists_submodule hj
  have : FiniteDimensional ℂ ((m → ℝ) →L[ℝ] ℂ) := .of_restrictScalars_finite ℝ _ _
  let φ : (m → ℂ) →ₗ[ℂ] Dual ℂ S :=
    Fintype.linearCombination ℂ fun i => ⟨⟨fun L => L.1 (Pi.single i 1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨LinearMap.ker φ, ?_, fun n hn k w => ?_⟩
  · rw [← finrank_pi ℂ, ← φ.finrank_range_add_finrank_ker]
    exact Nat.add_le_add_right (((finrank_le _).trans_eq Subspace.dual_finrank_eq).trans ht) _
  obtain ⟨I, _, b, A, B, hζ, -⟩ := h.addition k
  refine hζ.differentiableAt_of_continuousAt (ℓ := j.comp (line n : ℂ →+ _)) (hj.comp (line n).continuous) ?_
  filter_upwards [hS k, hζ.differentiableAt hj] with x hx hd
  have hL : HasFDerivAt (fun t => ζ k (x + j (line n t))) ((derivAlong j (ζ k) x).comp (line n)) 0 :=
    HasFDerivAt.comp (g := fun v => ζ k (x + j v)) 0 (by rw [map_zero]; exact hd.hasFDerivAt) (line n).hasFDerivAt
  refine (differentiableAt_complex_iff_differentiableAt_real (f := fun t => ζ k (x + j (line n t)))).2
    ⟨hL.differentiableAt, ?_⟩
  rw [hL.fderiv]
  generalize derivAlong j (ζ k) x = L at hx
  have h0 : ∑ i, n i * L (Pi.single i 1) = 0 := by
    simpa [φ, Fintype.linearCombination_apply] using LinearMap.congr_fun hn ⟨L, hx⟩
  have h1 (v : m → ℝ) : L v = ∑ i, v i * L (Pi.single i 1) := by
    simpa using congrArg L (pi_eq_sum_univ' v)
  have h2 : L (line n 1) + L (line n .I) * .I = 0 := by
    rw [h1, h1, ← h0, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp [line, mul_right_comm _ _ Complex.I, ← add_mul]
  change L (line n .I) = .I * L (line n 1)
  linear_combination -Complex.I * h2 + L (line n .I) * Complex.I_sq

end IsAdditionFamily

end MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
