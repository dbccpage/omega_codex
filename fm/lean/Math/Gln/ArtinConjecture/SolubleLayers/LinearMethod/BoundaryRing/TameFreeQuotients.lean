import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.IdentityTheorem
open Filter Topology IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Edge
open Iwasawa Chars
variable {p : ℕ} [Fact p.Prime] {α G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C]
  [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A}
  (E : Edge p G) (hι : IsPoint ι) {x y : E.𝔸 Λ} [IsAdicComplete (maximalIdeal Λ) Λ] [CompleteSpace C] [IsAlgClosed C] (z : Roots p C)

def toTame : G →ₜ* G ⧸ E.D := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩

theorem comp_toTame (ν : Chars (G ⧸ E.D) C) (d : G) (hd : d ∈ E.D) : ν.comp E.toTame d = 1 :=
  (congrArg ν ((QuotientGroup.eq_one_iff d).2 hd)).trans (map_one ν)

include hι

variable {E} in
theorem TameBasis.integ_e (B : E.TameBasis) (i) (a : Iwasawa Λ G) (f : C(E.D, C)) :
    integ ι (B.e Λ a i) f = integ ι a fun g => B.w i g * f (B.r g) := by
  obtain ⟨M, hM⟩ := hι.bdd
  refine DFunLike.congr_fun (Integ.clm_ext_int (μ := integCLM hM (B.e Λ a i)) (ν := (integCLM hM a).comp
    ⟨LinearMap.mulLeft C ((B.w i).map (Int.cast : ℤ → C)).toContinuousMap ∘ₗ (ContinuousMap.compRightAlgHom C C B.r).toLinearMap,
      (continuous_const_mul _).comp (ContinuousMap.compRightAlgHom_continuous C C B.r)⟩) fun ψ => ?_) f
  change integ ι _ (fun d => (ψ d : C)) = integ ι a fun g => (B.w i g : C) * ψ (B.r g)
  rw [integ_integral hM, B.integral_e Λ, ← integ_integral (C := C) hM]; simp

variable {E} in
theorem TameBasis.exists_measure (B : E.TameBasis) (hx : x.IsOver) : ∀ᶠ χ in E.near C, ∃ μ : C(G ⧸ E.D, C) →L[C] A,
    (∀ ν, μ (toFn ν) = E.val ι x (χ * ν.comp E.toTame)) ∧ ∀ i (φ : C(G ⧸ E.D, C)),
      (∀ g : G, χ g * φ g = B.w i g * χ (B.r g)) → μ φ = E.units.val ι (B.coeff Λ i x) (χ.comp E.incl) := by
  obtain ⟨c, m, b, hb⟩ := hx
  obtain ⟨M, H⟩ := E.exists_small C hι
  filter_upwards [H (c + 1), E.eventually_nearSet C (c + 1), E.eventually_mul_ball (E.eventually_conv hι c) one_pos,
    (E.isHom_incl.tendsto C).eventually (E.units.eventually_conv hι c)] with χ h1 h2 h3 h4
  have hM : ∀ a, ‖ι a‖ ≤ M := by simpa using h1.1 0
  have t0 := norm_pos_iff.2 (E.t_ne_zero h2)
  obtain ⟨L, hL⟩ : ∃ L : ℕ → C(G ⧸ E.D, C) →ₗ[C] A, ∀ k φ, L k φ = (E.t χ ^ (c * k + m))⁻¹ • integ ι (b k) fun g : G => χ g * φ g :=
    ⟨fun k => (E.t χ ^ (c * k + m))⁻¹ • (integCLM hM (b k)).toLinearMap ∘ₗ LinearMap.mulLeft C (toFn χ) ∘ₗ
      (ContinuousMap.compRightAlgHom C C E.toTame.toContinuousMap).toLinearMap, fun _ _ => rfl⟩
  have h5 φ k : ‖L k φ‖ ≤ ‖E.t χ‖ ^ k * (M / ‖E.t χ‖ ^ m) * ‖φ‖ := by
    have := norm_integ_of_mem (by positivity) h1.1 E.D (s := {d | d ∈ E.D ∧ E.ℓ d = 1}) (fun _ h => h.1) (χ := χ)
      (fun d hd => h2.2 d hd.1 hd.2) (f := fun g : G => χ g * φ g) (B := ‖φ‖)
      ((continuous_val χ).mul (φ.continuous.comp QuotientGroup.continuous_mk))
      (fun g => by simpa [norm_eq_one χ] using φ.norm_coe_le_norm g)
      (fun d hd g => by simp [(QuotientGroup.eq_one_iff d).2 hd, mul_assoc]) k _ (hb.mem k)
    rw [hL, norm_smul, norm_inv, norm_pow]
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by field_simp; ring)
  have h6 (φ : C(G ⧸ E.D, C)) := ((hasSum_geometric_of_lt_one t0.le (E.norm_t_lt χ)).mul_right (M / ‖E.t χ‖ ^ m)).mul_right ‖φ‖
  have h7 φ : Summable (L · φ) := .of_norm_bounded (h6 φ).summable (h5 φ)
  obtain ⟨μ, hμ⟩ : ∃ μ : C(G ⧸ E.D, C) →L[C] A, ∀ φ, μ φ = ∑' k, L k φ :=
    ⟨LinearMap.mkContinuous ⟨⟨fun φ => ∑' k, L k φ, fun a b => by simpa using (h7 a).tsum_add (h7 b)⟩,
      fun a b => by simpa using (h7 b).tsum_const_smul a⟩ _ fun φ => tsum_of_norm_bounded (h6 φ) (h5 φ), fun _ => rfl⟩
  refine ⟨μ, fun ν => ?_, fun i φ e => ?_⟩
  · have := (Bdry.Conv.hasSum (h3 _ (mem_ball_of_eq_one le_rfl (E.comp_toTame ν))) hb).tsum_eq
    rw [hμ, val, ← this, show E.t (χ * ν.comp E.toTame) = E.t χ by rw [t, Chars.mul_apply, E.comp_toTame ν _ E.γ_mem, mul_one, t]]
    exact tsum_congr fun k => hL k _
  · have := (Bdry.Conv.hasSum h4 (B.hasExp i hb)).tsum_eq
    rw [hμ, val, ← this]
    refine tsum_congr fun k => ?_
    simp only [hL, e]
    exact congrArg _ (B.integ_e hι i (b k) (toFn (χ.comp E.incl))).symm

variable (C) in
theorem exists_ratio (hx : x.IsOver) (hy : y.IsOver) (hp : x ∉ E.𝕀 Λ) : ∃ b : E.units.𝔸 Λ, b.IsOver ∧ ∀ᶠ χ in E.near C, ∀ s s' : A,
    (∀ ν : Chars G C, IsOfFinOrder ν → (∀ d ∈ E.D, ν d = 1) → s' * E.val ι y (χ * ν) = s * E.val ι x (χ * ν)) →
      s' * E.units.val ι b (χ.comp E.incl) = s := by
  obtain ⟨B⟩ := E.nonempty_tameBasis
  obtain ⟨i, hi⟩ := B.exists_isUnit hp
  obtain ⟨u, hu⟩ := hi.exists_right_inv
  have h := (B.isOver i hx).of_mul_eq_one hu
  refine ⟨_, (B.isOver i hy).mul h, ?_⟩
  filter_upwards [B.exists_measure hι hx, B.exists_measure hι hy, (E.isHom_incl.tendsto C).eventually
    ((E.units.val_one hι).and ((E.units.val_mul hι (B.isOver i hx) h).and (E.units.val_mul hι (B.isOver i hy) h)))]
    with χ ⟨μ, a, b⟩ ⟨μ', a', b'⟩ ⟨h1, h2, h3⟩ s s' H
  obtain ⟨φ, hφ⟩ : ∃ φ : C(G ⧸ E.D, C), ∀ g : G, χ g * φ g = B.w i g * χ (B.r g) := by
    have hc : Continuous fun g : G => (χ⁻¹ g : C) * (B.w i g * χ (B.r g)) := (continuous_val χ⁻¹).mul
      (((B.w i).map (Int.cast : ℤ → C)).continuous.mul ((continuous_val χ).comp (continuous_subtype_val.comp B.r.continuous)))
    refine ⟨⟨_, hc.quotient_lift (s := QuotientGroup.leftRel E.D) fun g g' e => ?_⟩, fun g => (χ g).mul_inv_cancel_left _⟩
    obtain ⟨d, rfl⟩ : ∃ d : E.D, g' = d * g := ⟨⟨_, QuotientGroup.leftRel_apply.1 e⟩, by simp⟩
    simp [B.w_mul, B.r_mul]; field_simp
  have := DFunLike.congr_fun (Integ.clm_eq_zero (μ := s' • μ' - s • μ) fun ν k => by
    simpa [a, a', sub_eq_zero] using H (ν.comp E.toTame) ((pull E.toTame).isOfFinOrder k) (E.comp_toTame ν)) φ
  have : s' * μ' φ = s * μ φ := sub_eq_zero.1 this
  rw [h3, ← b' i φ hφ, ← mul_assoc, this, b i φ hφ, mul_assoc, ← h2, hu, h1, mul_one]

theorem exists_val_ne_zero [Nontrivial A] (hx : x.IsOver) (hp : x.Primitive) :
    ∀ᶠ χ in E.near C, ∃ ν : Chars G C, IsOfFinOrder ν ∧ (∀ d ∈ E.D, ν d = 1) ∧ E.val ι x (χ * ν) ≠ 0 := by
  obtain ⟨b, -, H⟩ := E.exists_ratio C hι hx hx fun h => hp (Ideal.le_radical h)
  filter_upwards [H] with χ H
  by_contra! k
  simpa using H 1 0 fun ν a b => by simp [k ν a b]

theorem eq_ofD_mul_of_frequently_val_eq (hi : Function.Injective ι) (hx : x.IsOver) (hy : y.IsOver) {b : E.units.𝔸 Λ} (hb : b.IsOver) (δ : Chars G C)
    (h : ∀ ξ, IsOfFinOrder ξ → ∃ᶠ χ in E.along (δ * ξ), E.val ι y χ = E.units.val ι b (χ.comp E.incl) * E.val ι x χ) :
    y = E.ofD Λ b * x := by
  have k := isOver_map (.id Λ) E.isHom_incl hb
  refine E.eq_of_val_eq hι hi hy (k.mul hx) δ fun ξ e => (h ξ e).mp (E.along_le _ ?_)
  filter_upwards [E.val_mul hι k hx, E.units.val_map hι E.isHom_incl (.id Λ) hb] with χ a b c
  rw [a, b, c, RingHom.comp_id]

theorem exists_quotient (hi : Function.Injective ι) (hx : x.IsOver) (hy : y.IsOver) (hp : x.Primitive)
    {X : Set (Chars G C)} (hX : X.Nonempty) (hξ : ∀ δ ∈ X, ∀ ξ, IsOfFinOrder ξ → δ * ξ ∈ X)
    {s : ℕ → Chars G C → A} (hs : ∀ n, SeesOnly E.D (s n))
    (h : E.Far fun n δ => δ ∈ X → E.val ι y (E.θ z n * δ) = s n δ * E.val ι x (E.θ z n * δ)) :
    ∃ b : E.units.𝔸 Λ, b.IsOver ∧ y = E.ofD Λ b * x ∧
      E.Far fun n δ => δ ∈ X → E.units.val ι b ((E.θ z n * δ).comp E.incl) = s n δ := by
  obtain ⟨b, hb, H⟩ := E.exists_ratio C hι hx hy fun h => hp (Ideal.le_radical h)
  have k : E.Far fun n δ => δ ∈ X → E.units.val ι b ((E.θ z n * δ).comp E.incl) = s n δ := fun r hr => by
    filter_upwards [h r hr, E.far_of_near z H r hr] with n h H e δ hδ hX
    refine (one_mul _).symm.trans (H e δ hδ _ 1 fun ν a b => ?_)
    rw [one_mul, mul_assoc, h e _ (mul_mem_ball hr hδ (mem_ball_of_eq_one ((norm_nonneg _).trans (hδ 1 E.D.one_mem)) b))
      (hξ δ hX ν a), hs n δ ν b]
  obtain ⟨δ, hδ⟩ := hX
  exact ⟨b, hb, E.eq_ofD_mul_of_frequently_val_eq hι hi hx hy hb δ fun ξ e => (E.tendsto_along z _).frequently
    (((h.and k).frequently (δ * ξ)).mono fun n a => by rw [a.2.1 (hξ δ hδ ξ e), a.2.2 (hξ δ hδ ξ e)]), k⟩

theorem lemma4 [NormMulClass A] [NormOneClass A] (hi : Function.Injective ι) {x y : Bool → E.𝔸 Λ}
    (hx : ∀ t, (x t).IsOver) (hy : ∀ t, (y t).IsOver) (hp : ∀ t, (x t).Primitive)
    {X : Bool → Set (Chars G C)} (hξ : ∀ t, ∀ δ ∈ X t, ∀ ξ, IsOfFinOrder ξ → δ * ξ ∈ X t)
    {s : Bool → ℕ → Chars G C → A} (hs : ∀ t n, SeesOnly E.D (s t n))
    (h : ∀ t, E.Far fun n δ => δ ∈ X t → E.val ι (y t) (E.θ z n * δ) = s t n δ * E.val ι (x t) (E.θ z n * δ))
    (δ : Chars G C) (δ' : Bool → ℕ → Chars G C) {r : ℝ} (hr : r < 1) (hδ : ∀ t j, δ' t j ∈ X t ∩ ball C E.D r)
    (hlim : ∀ t, ∀ d ∈ E.D, Tendsto (fun j => (δ' t j d : C)) atTop (𝓝 (δ d)))
    (hcont : ∀ t, ∀ᶠ n in atTop, Even n → Tendsto (fun j => s t n (δ' t j)) atTop (𝓝 (s t n δ)))
    (hone : ∃ᶠ n in atTop, Even n ∧ ‖s true n δ * s false n δ‖ = 1) :
    ∃ b : Bool → E.units.𝔸 Λ, Bdry.Balanced (b true) (b false) ∧ ∀ t, (b t).IsOver ∧ y t = E.ofD Λ (b t) * x t := by
  choose b hb e H using fun t => E.exists_quotient hι z hi (hx t) (hy t) (hp t) ⟨_, (hδ t 0).1⟩ (hξ t) (hs t) (h t)
  have T := (E.isHom_incl.tendsto C).comp (E.tendsto_θ_mul z δ)
  have k t : ∀ᶠ n in atTop, Even n → E.units.val ι (b t) ((E.θ z n * δ).comp E.incl) = s t n δ := by
    filter_upwards [H t r hr, hcont t, ((E.isHom_incl.tendsto C).comp (E.tendsto_θ z)).eventually
      ((E.units.overFun_val hι (hb t)).1.approx ((affinoid_ball hr).union (.singleton (δ.comp E.incl))))] with n h1 h2 h3 e
    have := h3.tendsto (χ := fun j => (δ' t j).comp E.incl) (ψ := δ.comp E.incl)
      (.of_forall fun j => .inl fun d _ => (hδ t j).2 d.1 d.2) (.inr rfl) fun d => hlim t d.1 d.2
    exact tendsto_nhds_unique (this.congr fun j => h1 e _ (hδ t j).2 (hδ t j).1) (h2 e)
  refine ⟨b, E.units.orderZero_of_norm_val (C := C) hι rfl ((hb true).mul (hb false)) (T.frequently (hone.mp ?_)), fun t => ⟨hb t, e t⟩⟩
  filter_upwards [k true, k false, T.eventually (E.units.val_mul hι (hb true) (hb false))] with n a b c e
  rw [c, Function.comp_apply, a e.1, b e.1, e.2]

omit hι in
open Laurent in
theorem exists_quotient' {ι : Λ →+* C} (hι : IsPoint ι) (hi : Function.Injective ι) (hx : x.IsOver) (hy : y.IsOver)
    (hp : x.Primitive) (h : ∀ ν : Chars G C, IsOfFinOrder ν → (∀ d ∈ E.D, ν d = 1) →
      ∀ᶠ χ in E.near C, E.val ι y (ν * χ) * E.val ι x χ = E.val ι x (ν * χ) * E.val ι y χ) :
    ∃ b : E.units.𝔸 Λ, b.IsOver ∧ y = E.ofD Λ b * x := by
  obtain ⟨b, hb, H⟩ := E.exists_ratio C hι hx hy fun h => hp (Ideal.le_radical h)
  suffices k : ∀ δ : Chars G C, ∀ᶠ χ in E.along δ, ∀ ν : Chars G C, IsOfFinOrder ν → (∀ d ∈ E.D, ν d = 1) →
      E.val ι x χ * E.val ι y (χ * ν) = E.val ι y χ * E.val ι x (χ * ν) from
    ⟨b, hb, E.eq_ofD_mul_of_frequently_val_eq (C := C) hι hi hx hy hb 1 fun ξ _ => (((k _).and (H.filter_mono (E.along_le _))).mono
      fun χ e => (e.2 _ _ e.1).symm.trans (mul_comm _ _)).frequently⟩
  intro δ
  have := rim_neBot_of_pos p C one_pos
  obtain ⟨χ, k, e⟩ := (((E.eventually_mul_ball ((E.overFun_val (C := C) hι hx).1.ann.and (E.overFun_val hι hy).1.ann)
    one_pos).filter_mono (E.along_le δ)).and (mem_inf_of_right (mem_principal_self _))).exists
  have e : E.along δ = E.top.along (E.centre χ) := by
    rw [top_along, along_centre, along, along]; congr 3; ext ψ; exact forall₂_congr fun g h => by rw [e g h]
  have t1 : max ‖E.t χ‖ (p : ℝ)⁻¹ < 1 := max_lt (E.norm_t_lt χ) (Pow.inv_p_lt p)
  obtain ⟨w, w0, w1⟩ := (eventually_rim_lt_norm C t1).exists
  rw [max_lt_iff] at w0
  have wp := (Pow.inv_p_pos p).trans w0.2
  rw [e, eventually_along E.top_D]
  filter_upwards [eventually_rim_lt_norm C w1] with u hu ν a b
  have k1 := k 1 (one_mem_ball le_rfl)
  have k2 := k ν (mem_ball_of_eq_one le_rfl b)
  have ht : E.t (χ * ν) = E.t χ := by simp [t, b _ E.γ_mem]
  rw [mul_one] at k1
  simp only [ht, show E.centre (χ * ν) = ν * E.centre χ by rw [centre, centre, ht, mul_comm, mul_div_assoc], mul_assoc] at k2
  have hB (r : ℝ) : UnifLim.Bdd (laurentMonomials C) {x | ‖w‖ ≤ ‖x‖ ∧ ‖x‖ ≤ r} := bdd_laurentMonomials wp fun _ h => h
  obtain ⟨c, hc⟩ := Ann.exists_series (x := w) (fun r hr => ((k2.2.mono w0.1.le r hr).mul (hB r) (k1.1.mono w0.1.le r hr)).sub
    ((k2.1.mono w0.1.le r hr).mul (hB r) (k1.2.mono w0.1.le r hr))) (norm_pos_iff.1 wp) w1
  have h := (h ν a b).filter_mono (E.along_le δ)
  rw [e, eventually_along E.top_D] at h
  have c0 m := norm_le_zero_iff.1 (cauchy_norm_coeff_le_of_eventually_rim (((eventually_rim_lt_norm C w1).mono fun y h => hc y h.1.le h.2).and
    (h.mono fun _ e => norm_le_zero_iff.2 (sub_eq_zero.2 e))) m)
  have := (hc u hu.1.le hu.2).tsum_eq
  simp only [c0, zero_mul, tsum_zero] at this
  rw [mul_comm _ ν]; linear_combination -this

omit hι
variable {K : Type} [NormedField K] [NormedAlgebra C K] [CompleteSpace K] [IsUltrametricDist K] [IsAlgClosed K]

theorem exists_quotient_of_cross {ι : Λ →+* K} (hι : IsPoint ι) (z : Roots p C) (hi : Function.Injective ι) (hx : x.IsOver)
    (hy : y.IsOver) (hp : x.Primitive) (δ : Chars G C)
    (h : ∀ ν : Chars G C, IsOfFinOrder ν → (∀ d ∈ E.D, ν d = 1) → ∀ ξ, IsOfFinOrder ξ → ∃ᶠ n in atTop,
      E.val ι y (E.θ z n * (δ * ξ) * ν) * E.val ι x (E.θ z n * (δ * ξ)) =
        E.val ι x (E.θ z n * (δ * ξ) * ν) * E.val ι y (E.θ z n * (δ * ξ))) :
    ∃ b : E.units.𝔸 Λ, b.IsOver ∧ y = E.ofD Λ b * x := by
  let _ : NormedAlgebra ℚ_[p] K := .restrictScalars ℚ_[p] C K
  have iso := norm_algebraMap' (𝕜 := C) K
  have m {x : E.𝔸 Λ} (hx : x.IsOver) (ν : Chars G K) : (fun χ => E.val ι x (ν * χ)) ∈ E.valAlg K ι :=
    Algebra.subset_adjoin ⟨x, ν, hx, rfl⟩
  refine E.exists_quotient' hι hi hx hy hp fun ν a b => (E.eventually_eq_zero hι (z.map (algebraMap C K))
    (sub_mem (mul_mem (m hy ν) (m hx 1)) (mul_mem (m hx ν) (m hy 1))) (Chars.map _ iso δ) fun ξ c => ?_).mono
      fun χ e => by simpa [sub_eq_zero] using e
  obtain ⟨ν, a', rfl⟩ := exists_map_eq_of_finOrder _ iso a
  obtain ⟨ξ, c', rfl⟩ := exists_map_eq_of_finOrder _ iso c
  refine (h ν a' (fun d hd => by simpa using congrArg Units.val (b d hd)) ξ c').mono fun n e => ?_
  rw [mul_comm _ ν] at e
  simpa only [Pi.sub_apply, Pi.mul_apply, one_mul, ← E.map_θ _ iso, ← map_mul, E.val_chars_map (A := K) _ iso fun _ => rfl,
    sub_eq_zero] using e

theorem eq_const {ι : Λ →+* K} (hι : IsPoint ι) (z : Roots p C) (hi : Function.Injective ι) (hx : x.IsOver) (δ : Chars G C) (w : K)
    (h : ∀ ξ, IsOfFinOrder ξ → ∃ᶠ n in atTop, E.val ι x (E.θ z n * (δ * ξ)) = w) : ∃ a : Λ, x = algebraMap _ _ a := by
  let _ : NormedAlgebra ℚ_[p] K := .restrictScalars ℚ_[p] C K
  have iso := norm_algebraMap' (𝕜 := C) K
  have m : (fun χ : Chars G K => E.val ι x χ - w) ∈ E.valAlg K ι :=
    Subalgebra.sub_mem _ (x := E.val ι x) (Algebra.subset_adjoin ⟨x, 1, hx, by simp⟩) (Subalgebra.algebraMap_mem _ w)
  have k := E.eventually_eq_zero hι (z.map (algebraMap C K)) m (Chars.map _ iso δ) fun ξ c => by
    obtain ⟨ξ, c', rfl⟩ := exists_map_eq_of_finOrder _ iso c
    simpa only [← E.map_θ _ iso, ← map_mul, E.val_chars_map (A := K) _ iso fun _ => rfl, sub_eq_zero] using h ξ c'
  simp only [sub_eq_zero] at k
  obtain ⟨a, rfl⟩ := E.exists_measure_of_hol hι hi hx (.const w) k
  have e := (hι.hol_ev a).eq_of_near (E := E) (.const w) (((E.val_algebraMap hι).and k).mono fun χ e => (e.1 a).symm.trans e.2)
  refine ⟨integral a 1, ?_⟩
  rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G)]
  refine congrArg _ (sub_eq_zero.1 (hι.eq_zero (C := K) hi 1 fun ξ _ => ?_))
  rw [← hι.evHom_apply, map_sub, hι.evHom_apply, hι.evHom_apply, ev_algebraMap, e, ← e 1,
    ← integ_integral (C := K) hι.bdd.choose_spec]
  simp [ev_eq_integ]

end ArtinSoluble.L.Edge
