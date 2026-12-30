import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesisStatement
import Gln.AutomorphicForms.GeneralLinear.Assembly.EulerProducts.GammaNonvanishing
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.G
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.SelbergMembership_one
variable {k : Type} [Field k] [NumberField k] {S S' : Finset (Pl k)} {a b : Sys k}

abbrev pol (T : Multiset ℝ) (s : ℂ) : ℂ := (T.map fun τ : ℝ => s - 1 - τ * I).prod
abbrev imaginaryAxisPolynomial (T : Multiset ℝ) (s : ℂ) : ℂ := (T.map fun τ : ℝ => s - τ * I).prod

theorem dprod {ι : Type} (e : Multiset ι) (g : ι → ℂ → ℂ) (h : ∀ x, Differentiable ℂ (g x)) : Differentiable ℂ fun s => (e.map fun x => g x s).prod :=
  differentiableOn_univ.1 (nz_prod e g fun x _ => (h x).differentiableOn)
theorem pol_diff (T : Multiset ℝ) : Differentiable ℂ (pol T) := dprod T (fun τ s => s - 1 - τ * I) fun _ => by fun_prop
theorem differentiable_imaginaryAxisPolynomial (T : Multiset ℝ) : Differentiable ℂ (imaginaryAxisPolynomial T) := dprod T (fun τ s => s - τ * I) fun _ => by fun_prop
theorem pol_ne (T : Multiset ℝ) {s : ℂ} (h : s.re ≠ 1) : pol T s ≠ 0 := Multiset.prod_ne_zero fun z => by
  obtain ⟨τ, -, e⟩ := Multiset.mem_map.1 z
  have := congrArg re e
  simp at this
  exact h (by linarith)
theorem imaginaryAxisPolynomial_ne_zero (T : Multiset ℝ) {s : ℂ} (h : s.re ≠ 0) : imaginaryAxisPolynomial T s ≠ 0 := Multiset.prod_ne_zero fun z => by
  obtain ⟨τ, -, e⟩ := Multiset.mem_map.1 z
  exact h (by simpa using congrArg re e)
theorem mero {f : ℂ → ℂ} (h : Differentiable ℂ f) : Meromorphic f := fun x => (h.analyticAt x).meromorphicAt
theorem pow_diff {N : ℝ} (h : 0 < N) : Differentiable ℂ fun s : ℂ => (N : ℂ) ^ (s / 2) :=
  (differentiable_id.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.2 h.ne'))
theorem pow_ne {N : ℝ} (h : 0 < N) (s : ℂ) : (N : ℂ) ^ s ≠ 0 := by simp [h.ne']
theorem eul_diff (v : Pl k) (c : Multiset ℂ) : Differentiable ℂ fun s => eulerFactorPolynomial c (qs v s) :=
  dprod c (fun z s => 1 - z * qs v s) fun z => (differentiable_const _).sub ((differentiable_id.neg.const_cpow
    (Or.inl (ofReal_ne_zero.2 (by linarith [(numberFieldPlaces_residueCard_holds k).1 v])))).const_mul _)
theorem differentiable_prod_eulerFactor (S : Finset (Pl k)) (a : Sys k) : Differentiable ℂ fun s => ∏ v ∈ S, eulerFactorPolynomial (a v) (qs v s) := dprod S.val (fun v s => eulerFactorPolynomial (a v) (qs v s)) fun v => eul_diff v _
theorem prod_eulerFactor_ne_zero (h : ∀ v ∈ S, ∀ z ∈ a v, ‖z‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) : ∏ v ∈ S, eulerFactorPolynomial (a v) (qs v s) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v hv => eul_ne v ((numberFieldPlaces_residueCard_holds k).1 v) _ (h v hv) s hs
theorem loc_diff (S : Finset (Pl k)) (β : Sys k) (μ : Multiset ℂ) : Differentiable ℂ (loc S β μ) := (differentiable_prod_eulerFactor S β).mul (invGammaProd_differentiable μ)
theorem eul_add (a b : Multiset ℂ) (x : ℂ) : eulerFactorPolynomial (a + b) x = eulerFactorPolynomial a x * eulerFactorPolynomial b x := by simp [eulerFactorPolynomial]

theorem idt {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s | 0 < s.re}) (hg : DifferentiableOn ℂ g {s | 0 < s.re}) (h : ∀ s : ℂ, 2 < s.re → f s = g s) {s : ℂ} (hs : 0 < s.re) : f s = g s :=
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 3) (by simp) (by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show (2 : ℝ) < (3 : ℂ).re by simp; norm_num)] with z hz using h z hz) hs

theorem poles_on_re_eq_one_unique {A B : ℂ → ℂ} (hA : DifferentiableOn ℂ A {s | 0 < s.re}) (hB : DifferentiableOn ℂ B {s | 0 < s.re}) (a0 : ∀ s : ℂ, s.re = 1 → A s ≠ 0) (b0 : ∀ s : ℂ, s.re = 1 → B s ≠ 0)
    (T T' : Multiset ℝ) (h : ∀ s : ℂ, 2 < s.re → A s * pol T s = B s * pol T' s) : T = T' := by
  have key : ∀ {A B : ℂ → ℂ}, DifferentiableOn ℂ A {s | 0 < s.re} → DifferentiableOn ℂ B {s | 0 < s.re} → (∀ s : ℂ, s.re = 1 → B s ≠ 0) → ∀ T T' : Multiset ℝ,
      (∀ s : ℂ, 2 < s.re → A s * pol T s = B s * pol T' s) → ∀ τ ∈ T, τ ∈ T' := fun hA hB b0 T T' h τ hτ => by
    have e := idt (hA.mul (pol_diff T).differentiableOn) (hB.mul (pol_diff T').differentiableOn) h (s := 1 + τ * I) (by simp)
    have z : pol T (1 + τ * I) = 0 := Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨τ, hτ, by ring⟩)
    simp only [Pi.mul_apply, z, mul_zero] at e
    obtain ⟨σ, hσ, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 e.symm).resolve_left (b0 _ (by simp))))
    have := congrArg im e
    simp at this
    rwa [sub_eq_zero.1 this]
  induction T using Multiset.induction_on generalizing T' with
  | empty => exact (Multiset.eq_zero_of_forall_notMem fun τ hτ => by simpa using key hB hA a0 _ _ (fun s hs => (h s hs).symm) τ hτ).symm
  | cons τ T ih =>
    obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem (key hA hB b0 _ _ h τ (Multiset.mem_cons_self _ _))
    rw [ih T' fun s hs => ?_]
    have := h s hs
    have n : s - 1 - τ * I ≠ 0 := fun z => pol_ne {τ} (s := s) (by linarith) (by simp [z])
    simp only [pol, Multiset.map_cons, Multiset.prod_cons] at this
    exact mul_left_cancel₀ n (by linear_combination this)

theorem ofEqn {S : Finset (Pl ℚ)} {a : Sys ℚ} : PartialEulerProductEquation S a → Critical S a := by
  rintro ⟨μ, L, hμ, ⟨N, D, T, Q, η, Ξ, hle, hQ, hΞ, hz, -, he⟩, hL⟩
  have m0 : ∀ m ∈ μ, 0 ≤ m.re := fun m hm => by
    obtain ⟨j, hj⟩ := hμ m hm
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  have d1 : Differentiable ℂ fun s => Ξ s * fac D s * SelbergMembership.ig μ s := (hΞ.mul (differentiableOn_univ.1 (nz_fac D _))).mul (invGammaProd_differentiable μ)
  have d2 : Differentiable ℂ fun s => imaginaryAxisPolynomial T s * (Q : ℂ) ^ s * fac N s :=
    ((differentiable_imaginaryAxisPolynomial T).mul (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.2 hQ.ne')))).mul (differentiableOn_univ.1 (nz_fac N _))
  have n2 : ∀ s : ℂ, 0 < s.re → imaginaryAxisPolynomial T s * (Q : ℂ) ^ s * fac N s ≠ 0 := fun s hs =>
    mul_ne_zero (mul_ne_zero (imaginaryAxisPolynomial_ne_zero T hs.ne') (pow_ne hQ s)) (nz_fac_ne N (fun x hx => hle x (Multiset.mem_add.2 (.inl hx))) s hs)
  refine ⟨T, fun s => Ξ s * fac D s * SelbergMembership.ig μ s / (imaginaryAxisPolynomial T s * (Q : ℂ) ^ s * fac N s), (mero d1).div (mero d2), d1.differentiableOn.div d2.differentiableOn n2,
    fun s hs h => hz s ?_, fun s hs => ?_⟩
  · exact (mul_eq_zero.1 ((mul_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right (n2 s hs))).resolve_right (invGammaProd_ne_zero_of_re_pos μ m0 s hs))).resolve_right
      (nz_fac_ne D (fun x hx => hle x (Multiset.mem_add.2 (.inr hx))) s hs)
  · convert hL s hs
    have g : (μ.map fun m => Gammaℝ (s + m)).prod * SelbergMembership.ig μ s = 1 := by
      have := invGammaProd_ne_zero_of_re_pos μ m0 s (by linarith)
      rw [SelbergMembership.ig, Multiset.prod_map_inv] at this ⊢
      exact mul_inv_cancel₀ fun z => this (by rw [z, inv_zero])
    have p : (T.map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod = imaginaryAxisPolynomial T s * pol T s := by
      rw [← Multiset.prod_map_mul]; congr 2; funext; ring
    rw [div_div, div_eq_iff (mul_ne_zero (n2 s (by linarith)) (pol_ne T hs.ne')), he s hs, p]
    linear_combination (imaginaryAxisPolynomial T s * pol T s * (Q : ℂ) ^ s * fac N s * L s) * g

theorem Critical.congr (h : Critical S a) (e : ∀ v ∉ S, a v = b v) : Critical S b := by
  obtain ⟨T, H, h1, h2, h3, h4⟩ := h
  exact ⟨T, H, h1, h2, h3, fun s hs => by convert h4 s hs using 4 with v; exact (e _ v.2).symm⟩

theorem Critical.sum {ι : Type} (t : Finset ι) (c : ι → Sys k) (h : ∀ i, Critical S (c i)) : Critical S fun v => ∑ i ∈ t, c i v := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 1, .const _, differentiableOn_const _, by simp, fun s _ => by simp [eulerFactorPolynomial]⟩
  | insert i t hi ih =>
    obtain ⟨T, H, h1, h2, h3, h4⟩ := h i
    obtain ⟨T', H', g1, g2, g3, g4⟩ := ih
    refine ⟨T + T', H * H', h1.mul g1, h2.mul g2, fun s hs z => (mul_eq_zero.1 z).elim (h3 s hs) (g3 s hs), fun s hs => ?_⟩
    convert (h4 s hs).mul (g4 s hs) using 1
    · funext v; simp only [Finset.sum_insert hi, eul_add, mul_inv]
    · simp [mul_div_mul_comm]

theorem less {g : Pl k → ℂ} {L : ℂ} (h : S ⊆ S') (p : HasProd (fun v : {v // v ∉ S'} => g v) L) : HasProd (fun v : {v // v ∉ S} => g v) (L * ∏ v ∈ S' \ S, g v) := by
  have p1 := (hasProd_subtype_iff_mulIndicator (f := g) (s := {v | v ∉ S'})).1 p
  have p2 := (hasProd_subtype_iff_mulIndicator (f := g) (s := ((S' \ S : Finset _) : Set (Pl k)))).1 ((S' \ S).hasProd g)
  refine (hasProd_subtype_iff_mulIndicator (f := g) (s := {v | v ∉ S})).2 ?_
  convert p1.mul p2 using 2 with v
  by_cases x : v ∈ S
  · simp [x, h x]
  · by_cases y : v ∈ S' <;> simp [x, y]

theorem Critical.less (h : S ⊆ S') (u : ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ ≤ 1) : Critical S' a → Critical S a := by
  rintro ⟨T, H, h1, h2, h3, h4⟩
  have n : ∀ s : ℂ, 0 < s.re → ∏ v ∈ S' \ S, eulerFactorPolynomial (a v) (qs v s) ≠ 0 := fun s => prod_eulerFactor_ne_zero fun v hv => u v (Finset.mem_sdiff.1 hv).2
  refine ⟨T, fun s => H s / ∏ v ∈ S' \ S, eulerFactorPolynomial (a v) (qs v s), h1.div (mero (differentiable_prod_eulerFactor _ a)), h2.div (differentiable_prod_eulerFactor _ a).differentiableOn n,
    fun s hs z => h3 s hs ((div_eq_zero_iff.1 z).resolve_right (n s hs)), fun s hs => ?_⟩
  convert G.less (g := fun v => (eulerFactorPolynomial (a v) (qs v s))⁻¹) h (h4 s hs) using 1
  rw [Finset.prod_inv_distrib]; ring

theorem eul_bd (c : Multiset ℂ) (h : ∀ z ∈ c, ‖z‖ ≤ 1) {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) : ‖(eulerFactorPolynomial c x)⁻¹ - 1‖ ≤ 4 ^ c.card * ‖x‖ := by
  induction c using Multiset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | cons z c ih =>
    have i := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have x0 := norm_nonneg x
    have z1 : ‖z * x‖ ≤ ‖x‖ := by rw [norm_mul]; exact mul_le_of_le_one_left x0 (h z (Multiset.mem_cons_self _ _))
    have l : 1 / 2 ≤ ‖1 - z * x‖ := by have := norm_sub_norm_le 1 (z * x); rw [norm_one] at this; linarith
    have n : 1 - z * x ≠ 0 := norm_pos_iff.1 (by linarith)
    have e : (eulerFactorPolynomial (z ::ₘ c) x)⁻¹ - 1 = ((eulerFactorPolynomial c x)⁻¹ - 1 + z * x) / (1 - z * x) := by
      rw [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons, ← eulerFactorPolynomial, mul_inv]
      generalize (eulerFactorPolynomial c x)⁻¹ = y
      field_simp; ring
    have o : (1 : ℝ) ≤ 4 ^ c.card := one_le_pow₀ (by norm_num)
    rw [e, norm_div, div_le_iff₀ (by linarith), Multiset.card_cons, pow_succ]
    have := norm_add_le ((eulerFactorPolynomial c x)⁻¹ - 1) (z * x)
    have w : 0 ≤ 4 ^ c.card * ‖x‖ := by positivity
    nlinarith

theorem conv {n : ℕ} (u : ∀ v ∉ S, (a v).card ≤ n ∧ ∀ z ∈ a v, ‖z‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) : Multipliable fun v : {v // v ∉ S} => (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹ := by
  have q2 := (numberFieldPlaces_residueCard_holds k).1
  have nq : ∀ v : Pl k, ‖qs v s‖ = q v ^ (-s.re) := fun v => norm_cpow_eq_rpow_re_of_pos (by linarith [q2 v]) _
  have := multipliable_one_add_of_summable (f := fun v : {v // v ∉ S} => (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹ - 1) (.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
    (((number_field_places_second_quadratic_statement k s.re hs).subtype _).mul_left (4 ^ n)))
  · simpa using this
  refine (eul_bd _ (u _ v.2).2 ?_).trans ?_
  · rw [nq]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [q2 v]) (by linarith : -s.re ≤ -1)).trans ?_
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le two_pos (q2 v)
  · rw [nq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (u _ v.2).1) (nq v ▸ norm_nonneg _)

theorem up {S₀ : Finset (Pl ℚ)} (o : Over S₀ S) {s L : ℂ} (h : HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹) L) :
    HasProd (fun v : {v // v ∉ S₀} => (eulerFactorPolynomial (WhittakerExponentBound.ind k a v.1) (qs v.1 s))⁻¹) L := by
  simpa [GammaMultiplicativity.LR] using s_WhittakerExponentBound_St_cL ℚ k S₀ S a (fun _ => 1) s L o (by simpa [GammaMultiplicativity.LR, characterBaseChange] using h)

theorem Critical.ind {S₀ : Finset (Pl ℚ)} (o : Over S₀ S) {n : ℕ} (u : ∀ v ∉ S, (a v).card ≤ n ∧ ∀ z ∈ a v, ‖z‖ ≤ 1) : Critical S₀ (WhittakerExponentBound.ind k a) → Critical S a := by
  rintro ⟨T, H, h1, h2, h3, h4⟩
  refine ⟨T, H, h1, h2, h3, fun s hs => ?_⟩
  have p := (conv u hs).hasProd
  rwa [(up o p).unique (h4 s hs)] at p

theorem half {Λ : ℂ → ℂ} {ε : ℂ} (fe : ∀ s, Λ s = ε * conj (Λ (1 - conj s))) (h : ∀ s : ℂ, 1 / 2 < s.re → Λ s ≠ 0) (s : ℂ) (z : Λ s = 0) : s.re = 1 / 2 := by
  refine le_antisymm (not_lt.1 fun x => h s x z) (not_lt.1 fun x => h (1 - conj s) (by simp; linarith) ?_)
  rw [fe]; simp [z]

theorem Critical.all : Critical S a → AllCompletions S a := by
  rintro ⟨T, H, -, h2, h3, h4⟩ β μ N ε L Λ hN hL d fe e
  refine half fe fun s hs z => hs.ne' (h3 s (by linarith) ?_)
  have := idt ((d.mul (loc_diff S β μ)).mul (pol_diff T)).differentiableOn ((pow_diff hN).differentiableOn.mul h2) (fun s hs => by
    simp only [Pi.mul_apply]
    rw [e s hs, (hL s hs).unique (h4 s (by linarith)), mul_assoc, div_mul_cancel₀ _ (pol_ne T (by linarith))]) (s := s) (by linarith)
  simp only [Pi.mul_apply, z, zero_mul] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne hN _)

end GeneralLinearForms.Link.G
