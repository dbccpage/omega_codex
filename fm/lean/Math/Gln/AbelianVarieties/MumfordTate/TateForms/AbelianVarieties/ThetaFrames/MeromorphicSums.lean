import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Holomorphic.Osgood

open Complex Matrix Filter Topology

namespace MumfordTateTateForms.AH

variable {g : ℕ} {O : Mat ℂ (g + g)} {T H G s φ ψ : (Fin g → ℂ) → ℂ} {U D : Set (Fin g → ℂ)}

theorem analyticOnNhd_of_differentiableAt_isOpen (o : IsOpen U) (h : ∀ z ∈ U, DifferentiableAt ℂ H z) : AnalyticOnNhd ℂ H U :=
  Abc.Holomorphic.analyticOnNhd_of_differentiableOn o fun z hz => (h z hz).differentiableWithinAt

theorem differentiableAt_partialDeriv_of_isOpen (o : IsOpen U) (h : ∀ z ∈ U, DifferentiableAt ℂ H z) (i) :
    ∀ z ∈ U, DifferentiableAt ℂ (pd i H) z := fun z hz =>
  (((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Fin g → ℂ)).analyticAt _).comp
    (analyticOnNhd_of_differentiableAt_isOpen o h z hz).fderiv).differentiableAt

theorem differentiable_partialDeriv (h : Differentiable ℂ H) (i) : Differentiable ℂ (pd i H) := fun z =>
  differentiableAt_partialDeriv_of_isOpen isOpen_univ (fun z _ => h z) i z trivial

theorem isOpen_setOf_entire_ne_zero (h : Differentiable ℂ T) : IsOpen {z | T z ≠ 0} :=
  isOpen_ne_fun h.continuous continuous_const

theorem dense_ne_zero_of_differentiable₃ (h : Differentiable ℂ T) (n : T ≠ 0) : Dense {z | T z ≠ 0} := by
  refine dense_iff_inter_open.2 fun V o ⟨x, hx⟩ => by_contra fun e => n (funext fun z => ?_)
  refine (analyticOnNhd_of_differentiableAt_isOpen isOpen_univ fun z _ => h z).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ x) ?_ (Set.mem_univ z)
  filter_upwards [o.mem_nhds hx] with y hy
  exact by_contra fun k => e ⟨y, hy, k⟩

theorem mul_ne_zero_of_differentiable₂ (h : Differentiable ℂ T) (h' : Differentiable ℂ s) (n : T ≠ 0) (n' : s ≠ 0) :
    (fun z => T z * s z) ≠ 0 := by
  obtain ⟨z, a, b⟩ := (dense_ne_zero_of_differentiable₃ h n).inter_open_nonempty _ (isOpen_setOf_entire_ne_zero h') (Function.ne_iff.1 n')
  exact Function.ne_iff.2 ⟨z, mul_ne_zero b a⟩

theorem exists_forall_translate_ne_zero {ι : Type} [Countable ι] (h : Differentiable ℂ T) (n : T ≠ 0) (μ : ι → Fin g → ℂ) :
    ∃ z, ∀ i, T (z + μ i) ≠ 0 := by
  have d : ∀ i, Differentiable ℂ fun z => T (z + μ i) := fun i => by fun_prop
  obtain ⟨x, hx⟩ := Function.ne_iff.1 n
  obtain ⟨z, hz⟩ := (dense_iInter_of_isOpen (fun i => isOpen_setOf_entire_ne_zero (d i)) fun i => dense_ne_zero_of_differentiable₃ (d i)
    (Function.ne_iff.2 ⟨x - μ i, by simpa using hx⟩)).nonempty
  exact ⟨z, Set.mem_iInter.1 hz⟩

theorem isPreconnected_setOf_entire_ne_zero (h : Differentiable ℂ T) : IsPreconnected {z | T z ≠ 0} := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have d : Differentiable ℂ fun t : ℂ => T (x + t • (y - x)) := by fun_prop
  have c : ({t : ℂ | T (x + t • (y - x)) = 0} ∩ Set.univ).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin _)
    refine (AnalyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (fun t _ => d.analyticAt t) isPreconnected_univ).resolve_left fun e => hx ?_
    simpa using e (Set.mem_univ 0)
  rw [Set.inter_univ] at c
  refine ⟨(fun t : ℂ => x + t • (y - x)) '' {t | T (x + t • (y - x)) = 0}ᶜ, ?_, ⟨0, by simpa using hx, by simp⟩, ⟨1, by simpa using hy, by simp⟩,
    (c.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected.image
      (fun t : ℂ => x + t • (y - x)) (by fun_prop)⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ht

theorem eq_zero_off_zeroLocus_of_dense (h : Differentiable ℂ T) (hH : ∀ z, T z ≠ 0 → DifferentiableAt ℂ H z) (hD : Dense D)
    (o : IsOpen U) (ne : U.Nonempty) (e : ∀ x ∈ D, x ∈ U → T x ≠ 0 → H x = 0) {z} (hz : T z ≠ 0) :
    H z = 0 := by
  obtain ⟨x, hx⟩ := (dense_ne_zero_of_differentiable₃ h (Function.ne_iff.2 ⟨z, hz⟩)).inter_open_nonempty _ o ne
  refine (analyticOnNhd_of_differentiableAt_isOpen (isOpen_setOf_entire_ne_zero h) hH).eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_setOf_entire_ne_zero h) hx.2 ?_ hz
  filter_upwards [(o.inter (isOpen_setOf_entire_ne_zero h)).mem_nhds hx] with y hy
  by_contra k
  obtain ⟨w, a, b, c⟩ := hD.inter_nhds_nonempty (inter_mem ((o.inter (isOpen_setOf_entire_ne_zero h)).mem_nhds hy)
    ((hH y hy.2).continuousAt.eventually_ne k))
  exact c (e w a b.1 b.2)

theorem eq_of_partialDeriv_eq_zero_off_zeros (h : Differentiable ℂ T) (hH : ∀ z, T z ≠ 0 → DifferentiableAt ℂ H z) (hD : Dense D)
    (o : IsOpen U) (ne : U.Nonempty) (e : ∀ i, ∀ x ∈ D, x ∈ U → T x ≠ 0 → pd i H x = 0) {z w}
    (hz : T z ≠ 0) (hw : T w ≠ 0) : H z = H w := by
  refine (isOpen_setOf_entire_ne_zero h).is_const_of_fderiv_eq_zero (𝕜 := ℂ) (isPreconnected_setOf_entire_ne_zero h)
    (fun z hz => (hH z hz).differentiableWithinAt) (fun x hx => ?_) hz hw
  refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ _).ext fun i => ?_)
  simpa [pd] using eq_zero_off_zeroLocus_of_dense h (differentiableAt_partialDeriv_of_isOpen (isOpen_setOf_entire_ne_zero h) hH i) hD o ne (e i) hx

theorem partialDeriv_congr_of_eventuallyEq₂ {z} (h : φ =ᶠ[𝓝 z] ψ) (i) : pd i φ z = pd i ψ z := by rw [pd, pd, h.fderiv_eq]

theorem differentiableAt_div_of_ne_zero {z} (h : DifferentiableAt ℂ G z) (h' : DifferentiableAt ℂ s z) (n : s z ≠ 0) :
    DifferentiableAt ℂ (fun v => G v / s v) z := by
  simp only [div_eq_mul_inv]; exact h.mul (h'.inv n)

theorem partialDeriv_div {z} (h : DifferentiableAt ℂ G z) (h' : DifferentiableAt ℂ s z) (n : s z ≠ 0) (i) :
    pd i (fun v => G v / s v) z = (s z * pd i G z - G z * pd i s z) / s z ^ 2 := by
  have := partialDeriv_mul (differentiableAt_div_of_ne_zero h h' n) h' i
  rw [partialDeriv_congr_of_eventuallyEq₂ (ψ := G) (by
    filter_upwards [h'.continuousAt.eventually_ne n] with y hy using div_mul_cancel₀ _ hy)] at this
  rw [this]; field_simp; ring

theorem partialDeriv_comp_add_const (i) (a z) : pd i (fun v => G (v + a)) z = pd i G (z + a) := by
  rw [pd, pd, fderiv_comp_add_right]

theorem partialDeriv_const_mul₂ {z} (h : DifferentiableAt ℂ G z) (c : ℂ) (i) :
    pd i (fun v => c * G v) z = c * pd i G z := by
  rw [pd, pd, fderiv_const_mul h]; simp

theorem partialDeriv_finset_sum {ι : Type} (S : Finset ι) {F : ι → (Fin g → ℂ) → ℂ} {z}
    (h : ∀ k ∈ S, DifferentiableAt ℂ (F k) z) (i) :
    pd i (fun v => ∑ k ∈ S, F k v) z = ∑ k ∈ S, pd i (F k) z := by
  simp only [pd]; rw [fderiv_fun_sum h]; simp

theorem partialDeriv_comp_smul (c : ℂ) (i z) : pd i (fun v => G (c • v)) z = c * pd i G (c • z) := by
  rw [pd, pd, fderiv_comp_smul]; simp

theorem differentiable_dotProduct (a : Fin g → ℂ) : Differentiable ℂ fun v : Fin g → ℂ => a ⬝ᵥ v := by
  unfold dotProduct; fun_prop

theorem partialDeriv_dotProduct (a : Fin g → ℂ) (i z) : pd i (fun v => a ⬝ᵥ v) z = a i := by
  have := (LinearMap.toContinuousLinearMap (dotProductBilin ℂ ℂ a)).fderiv (x := z)
  rw [pd]; erw [this]; simp

theorem partialDeriv_exp {z} (h : DifferentiableAt ℂ G z) (i) :
    pd i (fun v => exp (G v)) z = exp (G z) * pd i G z := by
  rw [pd, pd, h.hasFDerivAt.cexp.fderiv]; simp

noncomputable def fa (O : Mat ℂ (g + g)) (d : ℂ) (l : Fin (g + g) → ℤ) (v : Fin g → ℂ) : ℂ :=
  exp (d * ((bot O *ᵥ zc l) ⬝ᵥ (v + (1 / 2 : ℂ) • top O *ᵥ zc l)))

def ThetaFrameFunctionCondition (O : Mat ℂ (g + g)) (d M : ℕ) (G : (Fin g → ℂ) → ℂ) : Prop :=
  Differentiable ℂ G ∧ ∀ (l : Fin (g + g) → ℤ) v,
    G (v + top O *ᵥ zc (M • l)) = fa O d (M • l) v * G v

variable {d d' M M' : ℕ}

theorem th_iff : IsThetaOfSquareDegree O d M G ↔ ThetaFrameFunctionCondition O (d ^ 2) M G := by simp [IsThetaOfSquareDegree, ThetaFrameFunctionCondition, fa]

theorem ThetaFrameFunctionCondition.mul (h : ThetaFrameFunctionCondition O d M G) (h' : ThetaFrameFunctionCondition O d' M s) : ThetaFrameFunctionCondition O (d + d') M fun v => G v * s v :=
  ⟨h.1.mul h'.1, fun l v => by
    simp only [h.2, h'.2, fa, Nat.cast_add, add_mul, exp_add]; ring⟩

theorem ThetaFrameFunctionCondition.const (c : ℂ) : ThetaFrameFunctionCondition O 0 M fun _ => c := ⟨by fun_prop, fun l v => by simp [fa]⟩

theorem ThetaFrameFunctionCondition.pow (h : ThetaFrameFunctionCondition O 1 M G) (e : ℕ) : ThetaFrameFunctionCondition O e M fun v => G v ^ e := by
  induction e with
  | zero => simpa using ThetaFrameFunctionCondition.const 1
  | succ e ih => simpa only [pow_succ] using ih.mul h

theorem ThetaFrameFunctionCondition.up (h : ThetaFrameFunctionCondition O d M G) (M' : ℕ) : ThetaFrameFunctionCondition O d (M * M') G :=
  ⟨h.1, fun l v => by rw [mul_smul, h.2]⟩

theorem ThetaFrameFunctionCondition.pd (h : ThetaFrameFunctionCondition O d M G) (i l v) : pd i G (v + top O *ᵥ zc (M • l)) =
    fa O d (M • l) v * (d * (bot O *ᵥ zc (M • l)) i * G v + pd i G v) := by
  have a : ∀ a b : Fin g → ℂ, Differentiable ℂ fun v => a ⬝ᵥ (v + b) := fun a b =>
    (differentiable_dotProduct a).comp (by fun_prop)
  rw [← partialDeriv_comp_add_const]
  simp only [h.2, fa]
  rw [partialDeriv_mul ((a _ _ v).const_mul _).cexp (h.1 v), partialDeriv_exp ((a _ _ v).const_mul _),
    partialDeriv_const_mul₂ (a _ _ v), partialDeriv_comp_add_const (G := fun v => _ ⬝ᵥ v), partialDeriv_dotProduct]
  ring

theorem ThetaFrameFunctionCondition.wr (h : ThetaFrameFunctionCondition O d M G) (h' : ThetaFrameFunctionCondition O d M s) (i) :
    ThetaFrameFunctionCondition O (d + d) M fun v => s v * MumfordTateTateForms.pd i G v - G v * MumfordTateTateForms.pd i s v :=
  ⟨(h'.1.mul (differentiable_partialDeriv h.1 i)).sub (h.1.mul (differentiable_partialDeriv h'.1 i)), fun l v => by
    simp only [h.2, h'.2, h.pd, h'.pd, fa, Nat.cast_add, add_mul, exp_add]; ring⟩

def Mer (O : Mat ℂ (g + g)) (U : Set (Fin g → ℂ)) (φ : (Fin g → ℂ) → ℂ) : Prop :=
  ∃ d M G s, M ≠ 0 ∧ ThetaFrameFunctionCondition O d M G ∧ ThetaFrameFunctionCondition O d M s ∧ s ≠ 0 ∧ ∀ v ∈ U, s v * φ v = G v

theorem Quot.mer (h : Quot O U φ) : Mer O U φ :=
  let ⟨⟨_, M, G, s, _, a, b, c, e⟩, _⟩ := h
  ⟨_, M, G, s, a, th_iff.1 b, th_iff.1 c, e⟩

theorem Mer.const (c : ℂ) : Mer O U fun _ => c :=
  ⟨0, 1, _, _, one_ne_zero, .const c, .const 1, one_ne_zero, fun _ _ => one_mul c⟩

theorem Mer.mul (h : Mer O U φ) (h' : Mer O U ψ) : Mer O U fun v => φ v * ψ v := by
  obtain ⟨d, M, G, s, a, b, c, n, e⟩ := h
  obtain ⟨d', M', G', s', a', b', c', n', e'⟩ := h'
  exact ⟨_, _, _, _, mul_ne_zero a a', (b.up M').mul (mul_comm M M' ▸ b'.up M),
    (c.up M').mul (mul_comm M M' ▸ c'.up M), mul_ne_zero_of_differentiable₂ c.1 c'.1 n n', fun v hv => by
      rw [← e v hv, ← e' v hv]; ring⟩

theorem eventuallyEq_div_of_mul_eq (o : IsOpen U) (c : Differentiable ℂ s) (e : ∀ v ∈ U, s v * φ v = G v) {v}
    (hv : v ∈ U) (n : s v ≠ 0) : φ =ᶠ[𝓝 v] fun v => G v / s v := by
  filter_upwards [(o.inter (isOpen_setOf_entire_ne_zero c)).mem_nhds ⟨hv, n⟩] with y hy
  rw [← e y hy.1, mul_div_cancel_left₀ _ hy.2]

theorem Mer.pd (o : IsOpen U) (h : Mer O U φ) (i) : Mer O U (pd i φ) := by
  obtain ⟨d, M, G, s, a, b, c, n, e⟩ := h
  refine ⟨_, _, _, _, a, c.mul (b.wr c i), c.mul (c.mul c),
    mul_ne_zero_of_differentiable₂ c.1 (c.mul c).1 n (mul_ne_zero_of_differentiable₂ c.1 c.1 n n), fun v hv => ?_⟩
  by_cases k : s v = 0
  · simp [k]
  · rw [partialDeriv_congr_of_eventuallyEq₂ (eventuallyEq_div_of_mul_eq o c.1 e hv k), partialDeriv_div (b.1 v) (c.1 v) k]; field_simp

theorem Mer.common {ι : Type} (S : Finset ι) {φ : ι → (Fin g → ℂ) → ℂ} (h : ∀ k, Mer O U (φ k)) :
    ∃ d M s, M ≠ 0 ∧ ThetaFrameFunctionCondition O d M s ∧ s ≠ 0 ∧
      ∀ k ∈ S, ∃ G, ThetaFrameFunctionCondition O d M G ∧ ∀ v ∈ U, s v * φ k v = G v := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, 1, _, one_ne_zero, .const 1, one_ne_zero, by simp⟩
  | insert k S _ ih =>
    obtain ⟨d, M, G, s, a, b, c, n, e⟩ := h k
    obtain ⟨d', M', s', a', c', n', e'⟩ := ih
    refine ⟨_, _, _, mul_ne_zero a a', (c.up M').mul (mul_comm M M' ▸ c'.up M),
      mul_ne_zero_of_differentiable₂ c.1 c'.1 n n', Finset.forall_mem_insert .. |>.2 ⟨⟨_,
        (b.up M').mul (mul_comm M M' ▸ c'.up M), fun v hv => by rw [← e v hv]; ring⟩, fun k hk => ?_⟩⟩
    obtain ⟨G', b', e'⟩ := e' k hk
    exact ⟨_, (c.up M').mul (mul_comm M M' ▸ b'.up M), fun v hv => by rw [← e' v hv]; ring⟩

theorem Mer.sum {ι : Type} [Fintype ι] {φ : ι → (Fin g → ℂ) → ℂ} (h : ∀ k, Mer O U (φ k)) :
    Mer O U fun v => ∑ k, φ k v := by
  obtain ⟨d, M, s, a, c, n, e⟩ := Mer.common Finset.univ h
  choose G b e using fun k => e k (Finset.mem_univ k)
  refine ⟨d, M, fun v => ∑ k, G k v, s, a, ⟨.fun_sum fun k _ => (b k).1, fun l v => ?_⟩, c, n,
    fun v hv => ?_⟩
  · simp only [fun k => (b k).2 l v, Finset.mul_sum]
  · simp only [Finset.mul_sum, fun k => e k v hv]

end MumfordTateTateForms.AH
