import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.LaurentMatrices
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalHypotheses
open Filter LocalFactorsTheory Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LocalZetaIntegrals
variable {σ : Type} [Fintype σ] {q : ℝ} {F G A B : (σ → ℂ) → ℂ}
theorem lsub (hF : Laurent q F) (hG : Laurent q G) : Laurent q fun z => F z - G z := by
  simpa [sub_eq_add_neg] using hF.add ((Laurent.const (-1)).mul hG)
theorem lzero (hq : 1 < q) (hF : Laurent q F) {z₀} (h : ∀ᶠ z in 𝓝 z₀, F z = 0) (z) : F z = 0 := by
  obtain ⟨P, N, hP⟩ := hF
  have : P = 0 := poly_zero hq (z₀ := z₀) (h.mono fun z hz => by rw [← hP, hz, zero_mul])
  have h2 := hP z
  rw [this, map_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_right (prod_ne hq z N)
theorem laurent_eq_of_eqOn_open (hq : 1 < q) (hF : Laurent q F) (hG : Laurent q G) {U : Set (σ → ℂ)} (hU : IsOpen U)
    (hn : U.Nonempty) (h : ∀ z ∈ U, F z = G z) (z) : F z = G z := by
  obtain ⟨z₀, h0⟩ := hn
  exact sub_eq_zero.1 (lzero hq (lsub hF hG) (z₀ := z₀)
    ((hU.eventually_mem h0).mono fun z hz => sub_eq_zero.2 (h z hz)) z)
theorem cancel (hq : 1 < q) (hA : Laurent q A) (h0 : A ≠ 0) {U : Set (σ → ℂ)} (hU : IsOpen U)
    (hF : ContinuousOn F U) (hG : ContinuousOn G U) (h : ∀ z ∈ U, A z * F z = A z * G z) :
    ∀ z ∈ U, F z = G z := fun z hz => by
  obtain ⟨P, hP, hP'⟩ := hA.num hq h0
  exact eq_of_gen hq hP (hF.continuousAt (hU.mem_nhds hz)) (hG.continuousAt (hU.mem_nhds hz))
    ((hU.eventually_mem hz).mono fun w hw h1 => mul_left_cancel₀ (hP' w h1) (h w hw))
theorem laurent_mul_left_cancel₂ (hq : 1 < q) (hA : Laurent q A) (h0 : A ≠ 0) (hF : Laurent q F) (hG : Laurent q G)
    (h : ∀ z, A z * F z = A z * G z) (z) : F z = G z :=
  cancel hq hA h0 isOpen_univ (hF.cont hq).continuousOn (hG.cont hq).continuousOn (fun z _ => h z) z trivial
theorem lne (hq : 1 < q) (hF : Laurent q F) (hG : Laurent q G) (h0 : F ≠ 0) (h1 : G ≠ 0) :
    (fun z => F z * G z) ≠ 0 := fun h => h1 (funext (laurent_mul_left_cancel₂ hq hF h0 hG (Laurent.const 0)
      fun z => by simpa using congrFun h z))
def RC (q : ℝ) (U : Set (σ → ℂ)) (F : (σ → ℂ) → ℂ) : Prop := ContinuousOn F U ∧ RatOn q F U
variable {U V : Set (σ → ℂ)}
theorem RC.add (h : RC q U F) (h' : RC q U G) : RC q U fun z => F z + G z := ⟨h.1.add h'.1, h.2.add h'.2⟩
theorem RC.mulL (hq : 1 < q) (hA : Laurent q A) (h : RC q U F) : RC q U fun z => A z * F z :=
  ⟨(hA.cont hq).continuousOn.mul h.1, h.2.mulL hq hA⟩
theorem RC.of (hq : 1 < q) (hA : Laurent q A) : RC q U A :=
  ⟨(hA.cont hq).continuousOn, ratOn_of hq hA (Laurent.const 1) (fun h => one_ne_zero (congrFun h 0))
    fun _ _ => mul_one _⟩
theorem RC.mul (h : RC q U F) (h' : RC q U G) : RC q U fun z => F z * G z := by
  obtain ⟨P, Q, hQ, e⟩ := h.2; obtain ⟨P', Q', hQ', e'⟩ := h'.2
  exact ⟨h.1.mul h'.1, P * P', Q * Q', mul_ne_zero hQ hQ', fun z hz => by
    simp only [map_mul, ← e z hz, ← e' z hz]; ring⟩
theorem RC.sum (hq : 1 < q) {κ : Type} (s : Finset κ) {f : κ → (σ → ℂ) → ℂ} (h : ∀ i, RC q U (f i)) :
    RC q U fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RC.of hq (Laurent.const 0)
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih
theorem RC.mono (h : RC q U F) (hV : V ⊆ U) : RC q V F := by
  obtain ⟨P, Q, hQ, e⟩ := h.2
  exact ⟨h.1.mono hV, P, Q, hQ, fun z hz => e z (hV hz)⟩
theorem RC.neg (hq : 1 < q) (h : RC q U F) : RC q (-U) fun z => F (-z) :=
  ⟨h.1.comp continuous_neg.continuousOn fun _ hz => hz, h.2.neg hq⟩
theorem RC.inv (hq : 1 < q) (hA : Laurent q A) (h1 : A ≠ 0) (h0 : ∀ z ∈ U, A z ≠ 0) :
    RC q U fun z => (A z)⁻¹ := ⟨(hA.cont hq).continuousOn.inv₀ h0,
  ratOn_of hq (Laurent.const 1) hA h1 fun z hz => inv_mul_cancel₀ (h0 z hz)⟩
theorem RC.div (hq : 1 < q) (hA : Laurent q A) (h1 : A ≠ 0) (hF : ContinuousOn F U)
    (h : RC q U G) (e : ∀ z ∈ U, A z * F z = G z) : RC q U F := by
  obtain ⟨P, Q, hQ, e'⟩ := h.2
  refine ⟨hF, ratOn_of hq (Laurent.poly P) (hA.mul (Laurent.poly Q)) (lne hq hA (Laurent.poly Q) h1
    fun h => hQ (poly_zero hq (z₀ := 0) (Eventually.of_forall (congrFun h)))) fun z hz => ?_⟩
  rw [← e' z hz, ← e z hz]; ring
theorem RC.ext (hq : 1 < q) (h : RC q U F) (h' : RC q U G) (hU : IsOpen U) (hV : IsOpen V)
    (hn : V.Nonempty) (hVU : V ⊆ U) (e : ∀ z ∈ V, F z = G z) : ∀ z ∈ U, F z = G z := by
  obtain ⟨-, P, Q, hQ, e'⟩ := h.add (h'.mulL hq (Laurent.const (-1)))
  have h0 := laurent_eq_of_eqOn_open hq (Laurent.poly P) (Laurent.const 0) hV hn fun z hz => by
    rw [← e' z (hVU hz)]; simp [e z hz]
  refine cancel hq (Laurent.poly Q) (fun h => hQ (poly_zero hq (z₀ := 0)
    (Eventually.of_forall (congrFun h)))) hU h.1 h'.1 fun z hz => ?_
  have := e' z hz
  rw [h0 z] at this
  linear_combination this
def strip (σ : Type) (η : ℝ) : Set (σ → ℂ) := {z | ∀ i, |(z i).re| < η}
theorem strip_open (η : ℝ) : IsOpen (strip σ η) := by
  have : strip σ η = ⋂ i, {z : σ → ℂ | |(z i).re| < η} := by ext; simp [strip]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
omit [Fintype σ] in
theorem strip_ne {η : ℝ} (h : 0 < η) : (strip σ η).Nonempty := ⟨0, fun _ => by simpa using h⟩
omit [Fintype σ] in
theorem strip_mono {η η' : ℝ} (h : η ≤ η') : strip σ η ⊆ strip σ η' := fun _ hz i => (hz i).trans_le h
omit [Fintype σ] in
theorem strip_eq (θ : ℝ) : strip σ (1 / 2 - θ) = shiftedOrthantTubeDomain σ θ ∩ -shiftedOrthantTubeDomain σ θ := by
  ext z
  simp only [strip, shiftedOrthantTubeDomain, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_neg, Pi.neg_apply, Complex.neg_re,
    abs_lt, forall_and]
  exact and_congr (forall_congr' fun i => by constructor <;> intro <;> linarith)
    (forall_congr' fun i => by constructor <;> intro <;> linarith)
def half (σ : Type) (du : Bool) (X : ℝ) : Set (σ → ℂ) := {z | ∀ i, X < (if du then -1 else 1) * (z i).re}
theorem half_open (du X) : IsOpen (half σ du X) := by
  have : half σ du X = ⋂ i, {z : σ → ℂ | X < (if du then -1 else 1) * (z i).re} := by ext; simp [half]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
omit [Fintype σ] in
theorem half_ne (du X) : (half σ du X).Nonempty := by
  cases du
  · exact ⟨fun _ => (X + 1 : ℝ), fun _ => by simp⟩
  · exact ⟨fun _ => (-(X + 1) : ℝ), fun _ => by simp⟩
def NonzeroOnDiagonalLineThrough (z₀ : σ → ℂ) (G : (σ → ℂ) → ℂ) : Prop := ∃ s : ℂ, G (fun i => z₀ i + s) ≠ 0
theorem ldiff (hq : 1 < q) (hF : Laurent q F) (z₀ : σ → ℂ) :
    Differentiable ℂ fun s : ℂ => F fun i => z₀ i + s := by
  obtain ⟨P, N, h⟩ := hF
  have e : (fun s : ℂ => F fun i => z₀ i + s) = fun s => MvPolynomial.eval (powerPoint q fun i => z₀ i + s) P /
      (∏ i, powerPoint q (fun i => z₀ i + s) i) ^ N := funext fun s => eq_div_of_mul_eq (prod_ne hq _ N) (h _)
  have d : ∀ i, Differentiable ℂ fun s : ℂ => powerPoint q (fun i => z₀ i + s) i := fun i =>
    Differentiable.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (one_pos.trans hq).ne'))
  rw [e]
  refine Differentiable.div ?_ ((Differentiable.fun_finsetProd fun i _ => d i).pow N) fun s => prod_ne hq _ N
  clear e h
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p p' h h' => simp only [map_add]; exact h.add h'
  | mul_X p i h => simp only [map_mul, MvPolynomial.eval_X]; exact h.mul (d i)
theorem NonzeroOnDiagonalLineThrough.mul (hq : 1 < q) {z₀} (hF : Laurent q F) (hG : Laurent q G) (h : NonzeroOnDiagonalLineThrough z₀ F) (h' : NonzeroOnDiagonalLineThrough z₀ G) :
    NonzeroOnDiagonalLineThrough z₀ fun z => F z * G z := by
  by_contra hc
  simp only [NonzeroOnDiagonalLineThrough, not_exists, not_not] at hc
  obtain ⟨s, h⟩ := h; obtain ⟨s', h'⟩ := h'
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ)
    ((ldiff hq hF z₀).differentiableOn.analyticOnNhd isOpen_univ)
    ((ldiff hq hG z₀).differentiableOn.analyticOnNhd isOpen_univ) (fun x _ => hc x) isPreconnected_univ
    with e | e
  · exact h (e s trivial)
  · exact h' (e s' trivial)
theorem nonzeroOnDiagonalLines_mul (hq : 1 < q) (hF : Laurent q F) (hG : Laurent q G) (h : NonzeroOnDiagonalLines F) (h' : NonzeroOnDiagonalLines G) :
    NonzeroOnDiagonalLines fun z => F z * G z := fun z₀ => NonzeroOnDiagonalLineThrough.mul hq hF hG (h z₀) (h' z₀)
theorem nonzeroOnDiagonalLines_prod (hq : 1 < q) {κ : Type} (s : Finset κ) {f : κ → (σ → ℂ) → ℂ}
    (h : ∀ i, Laurent q (f i)) (h' : ∀ i ∈ s, NonzeroOnDiagonalLines (f i)) : NonzeroOnDiagonalLines fun z => ∏ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0, by simp⟩
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact nonzeroOnDiagonalLines_mul hq (h i) (LC.laurent_finset_prod₂ _ fun j _ => h j) (h' i (by simp)) (ih fun j hj => h' j (by simp [hj]))
omit [Fintype σ] in
theorem ne_zero_of_nonzeroOnDiagonalLines (h : NonzeroOnDiagonalLines F) : F ≠ 0 := fun e => by obtain ⟨s, h⟩ := h 0; exact h (congrFun e _)
theorem tube_line (θ : ℝ) (z₀ : σ → ℂ) : ∃ s : ℂ, (fun i => z₀ i + s) ∈ shiftedOrthantTubeDomain σ θ := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => -1 / 2 + θ - (z₀ i).re).bddAbove
  refine ⟨(C + 1 : ℝ), fun i => ?_⟩
  have := hC ⟨i, rfl⟩
  simp only [Complex.add_re, Complex.ofReal_re] at this ⊢
  linarith
theorem reduce (hq : 1 < q) (hF : Laurent q F) (hG : Laurent q G) (h0 : G ≠ 0) :
    ∃ a b, Laurent q a ∧ Laurent q b ∧ (∀ z, a z * G z = b z * F z) ∧ ∀ A B, Laurent q A → Laurent q B →
      (∀ z, a z * B z = b z * A z) → ∀ z, (A z ≠ 0 → a z ≠ 0) ∧ (B z ≠ 0 → b z ≠ 0) := by
  obtain ⟨P, N, hP⟩ := hF; obtain ⟨Q, N', hQ⟩ := hG
  let π : MvPolynomial σ ℂ := ∏ i, MvPolynomial.X i
  have hπ : ∀ z, MvPolynomial.eval (powerPoint q z) π = ∏ i, powerPoint q z i := fun z => by simp [π]
  have π0 : ∀ (z : σ → ℂ) N, (∏ i, powerPoint q z i) ^ N ≠ 0 := fun z N => prod_ne hq z N
  have hne : Q * π ^ N ≠ 0 := fun h => h0 (funext fun z => by
    have := congrArg (MvPolynomial.eval (powerPoint q z)) h
    rw [map_mul, map_pow, hπ, ← hQ, map_zero] at this
    simpa [π0] using this)
  obtain ⟨b, a, c, hr, e1, e2⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ hne (P * π ^ N')
  have c0 : c ≠ 0 := fun h => hne (by rw [← e1, h, zero_mul])
  have e3 : a * (Q * π ^ N) = b * (P * π ^ N') := by rw [← e1, ← e2]; ring
  refine ⟨_, _, Laurent.poly a, Laurent.poly b, fun z => ?_, fun A B ⟨P', K, hP'⟩ ⟨Q', K', hQ'⟩ h z => ?_⟩
  · have := congrArg (MvPolynomial.eval (powerPoint q z)) e3
    simp only [map_mul, map_pow, hπ, ← hQ, ← hP] at this
    refine mul_right_cancel₀ (mul_ne_zero (π0 z N) (π0 z N')) ?_
    linear_combination this
  · have e : a * (Q' * π ^ K) = b * (P' * π ^ K') := sub_eq_zero.1 (poly_zero hq (z₀ := 0)
      (Eventually.of_forall fun z => by
        simp only [map_sub, map_mul, map_pow, hπ, ← hQ', ← hP']
        linear_combination (∏ i, powerPoint q z i) ^ K * (∏ i, powerPoint q z i) ^ K' * h z))
    obtain ⟨x, hx⟩ := hr.dvd_of_dvd_mul_left (Dvd.intro _ e.symm)
    obtain ⟨y, hy⟩ := hr.symm.dvd_of_dvd_mul_left (Dvd.intro _ e)
    have h1 := congrArg (MvPolynomial.eval (powerPoint q z)) hx
    have h2 := congrArg (MvPolynomial.eval (powerPoint q z)) hy
    simp only [map_mul, map_pow, hπ, ← hQ', ← hP'] at h1 h2
    exact ⟨fun h h' => by simp [h', h, π0] at h2, fun h h' => by simp [h', h, π0] at h1⟩
end SymplecticTransfer.LocalZetaIntegrals
