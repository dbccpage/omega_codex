import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.PoincareRecurrence.CubicThetaContraction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke
open Filter Matrix ProP.Family IsUltrametricDist
open ProP.Count (Mat)
open ProP.Reduction.Fock (toReal)

variable {g k : ℕ} {ι : ℂ ≃+* ℂ_[2]}

namespace ThetaPoincareRecurrence₂

variable {δ ρ : ℝ}

def near (hδ : δ ∈ Set.Ioc 0 1) (T : Finset (PadicAlgCl 2)) : Subring ℂ_[2] where
  carrier := {x | ∃ r ∈ Algebra.adjoin ℚ_[2] ((↑) '' (T : Set (PadicAlgCl 2)) : Set ℂ_[2]), ‖r‖ ≤ 1 ∧ ‖x - r‖ ≤ δ}
  zero_mem' := ⟨0, zero_mem _, by simp [hδ.1.le]⟩
  one_mem' := ⟨1, one_mem _, by simp [hδ.1.le]⟩
  neg_mem' := fun ⟨r, hr, h⟩ => ⟨-r, neg_mem hr, by rwa [← neg_sub', norm_neg, norm_neg]⟩
  add_mem' := fun ⟨r, hr, h₁, h₂⟩ ⟨s, hs, h₃, h₄⟩ => ⟨r + s, add_mem hr hs,
    (norm_add_le_max _ _).trans (max_le h₁ h₃), by
      rw [add_sub_add_comm]
      exact (norm_add_le_max _ _).trans (max_le h₂ h₄)⟩
  mul_mem' {x y} := fun ⟨r, hr, h₁, h₂⟩ ⟨s, hs, h₃, h₄⟩ => by
    have hy : ‖y‖ ≤ 1 := by simpa using (norm_add_le_max _ _).trans (max_le (h₄.trans hδ.2) h₃)
    refine ⟨r * s, mul_mem hr hs, by simpa using norm_mul_le_of_le h₁ h₃, norm_sub_trans (b := r * y) ?_ ?_⟩
    · simpa only [sub_mul, mul_one] using norm_mul_le_of_le h₂ hy
    · simpa only [mul_sub, one_mul] using norm_mul_le_of_le h₁ h₄

theorem eventually_mem_near (hδ : δ ∈ Set.Ioc 0 1) {x : ℂ_[2]} (hx : ‖x‖ ≤ 1) :
    ∀ᶠ T in atTop, x ∈ near hδ T := by
  obtain ⟨r, hr⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl 2)).exists_dist_lt x hδ.1
  rw [dist_eq_norm] at hr
  filter_upwards [eventually_ge_atTop {r}] with T hT
  refine ⟨r, Algebra.subset_adjoin ⟨r, by simpa using hT, rfl⟩, ?_, hr.le⟩
  rw [norm_sub_rev] at hr
  simpa only [sub_add_cancel] using (norm_add_le_max _ _).trans (max_le (hr.le.trans hδ.2) hx)

theorem exists_lt_of_mem_near {hδ : δ ∈ Set.Ioc 0 1} {T} {σ : Type} [Fintype σ] {u : ℕ → σ → ℂ_[2]}
    (h : ∀ n s, u n s ∈ near hδ T) : ∃ n n', n < n' ∧ ∀ s, ‖u n' s - u n s‖ ≤ δ := by
  let L := (Algebra.adjoin ℚ_[2] ((↑) '' (T : Set (PadicAlgCl 2)) : Set ℂ_[2])).toSubmodule
  have : FiniteDimensional ℚ_[2] L := .of_fg <| fg_adjoin_of_finite (T.finite_toSet.image _) <|
    Set.forall_mem_image.2 fun r _ => (Algebra.IsIntegral.isIntegral (R := ℚ_[2]) r).algebraMap (B := ℂ_[2])
  have := FiniteDimensional.proper ℚ_[2] L
  choose r hr h₁ h₂ using h
  let v (n s) : L := ⟨r n s, hr n s⟩
  obtain ⟨_, -, φ, hφ, H⟩ := (isCompact_closedBall (0 : σ → L) 1).tendsto_subseq (x := v) fun n =>
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 (h₁ n))
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.1 H.cauchySeq δ hδ.1
  refine ⟨φ n, φ (n + 1), hφ n.lt_succ_self, fun s =>
    norm_sub_trans (h₂ _ s) (norm_sub_trans ?_ ((norm_sub_rev _ _).trans_le (h₂ _ s)))⟩
  rw [← dist_eq_norm]
  exact (dist_le_pi_dist _ _ s).trans (hn _ n.le_succ).le

variable (ι) in
structure IsOrbit (F : ℕ → (Fin (g + g) → ℚ) → ℂ_[2]) : Prop where
  isIntegralTheta : ∀ n, IsIntegralTheta ι (F n)
  forward : ∀ m k, ∀ x ∈ depth g k, ∃ L, IsCombination (depth g k) L ∧ ∀ n, F (n + m) x = L (F n)
  backward : ∀ m k, ∀ x ∈ depth g k, ∃ L, IsCombination (depth g k) L ∧ ∀ n, F n x = L (F (n + m))

namespace IsOrbit

variable {F : ℕ → (Fin (g + g) → ℚ) → ℂ_[2]} (hF : IsOrbit ι F)
include hF

theorem mul (m : ℕ) : IsOrbit ι fun n => F (n * m) :=
  ⟨fun _ => hF.isIntegralTheta _,
    fun a k x hx => (hF.forward (a * m) k x hx).imp fun _ h => ⟨h.1, fun _ => by rw [add_mul, h.2]⟩,
    fun a k x hx => (hF.backward (a * m) k x hx).imp fun _ h => ⟨h.1, fun _ => by rw [add_mul, h.2]⟩⟩

theorem norm_sub_le (h : ∀ x ∈ depth g k, ‖F 1 x - F 0 x‖ ≤ δ) (n : ℕ) :
    ∀ x ∈ depth g k, ‖F n x - F 0 x‖ ≤ δ := by
  induction n with
  | zero => exact fun x hx => by simpa using (norm_nonneg _).trans (h x hx)
  | succ n ih =>
    refine fun x hx => norm_sub_trans ?_ (h x hx)
    obtain ⟨L, hL, H⟩ := hF.forward 1 k x hx
    rw [H n, H 0]
    exact hL.norm_sub_le ih

theorem exists_poincare_recurrence {N : ℕ} [NeZero N] (hN : division g N ≤ depth g k) (hδ : δ ∈ Set.Ioc 0 1)
    (h : ∀ x ∈ depth g k, ∃ L, IsCombination (division g N) L ∧ ∀ n, ‖F n x - L (F n)‖ ≤ δ) :
    ∃ m > 0, ∀ x ∈ depth g k, ‖F m x - F 0 x‖ ≤ δ := by
  obtain ⟨r, hr, H⟩ := exists_representatives g ι (NeZero.ne N)
  let P (u : ℕ → ℂ_[2]) := ∀ᶠ T in atTop, ∀ n, (∀ a, F n (r a) ∈ near hδ T) → u n ∈ near hδ T
  have comb {S L} (hL : IsCombination S L) (h : ∀ x ∈ S, P (F · x)) : P fun n => L (F n) := by
    obtain ⟨J, _, c, y, H, rfl⟩ := hL
    filter_upwards [eventually_all.2 fun j => (eventually_mem_near hδ (H j).1).and (h _ (H j).2)] with T hT n hn
    exact sum_mem fun j _ => mul_mem (hT j).1 ((hT j).2 n hn)
  have h₁ (x) (hx : x ∈ division g N) : P (F · x) := by
    obtain ⟨a, ζ, hζ, H⟩ := H x hx
    filter_upwards [eventually_mem_near hδ hζ.le] with T hT n hn
    exact H _ (hF.isIntegralTheta n) ▸ mul_mem hT (hn a)
  have h₂ (x) (hx : x ∈ depth g k) : P (F · x) := by
    obtain ⟨L, hL, H⟩ := h x hx
    filter_upwards [comb hL h₁] with T hT n hn
    exact (hT n hn).imp fun _ h => ⟨h.1, h.2.1, norm_sub_trans (H n) h.2.2⟩
  have h₃ (a) : P fun n => F (n + 1) (r a) := by
    obtain ⟨L, hL, H⟩ := hF.forward 1 k _ (hN (hr a))
    simpa only [H] using comb hL h₂
  obtain ⟨T, hT⟩ := (eventually_all.2 fun a =>
    (eventually_mem_near hδ ((hF.isIntegralTheta 0).norm_le (r a))).and (h₃ a)).exists
  obtain ⟨n, n', hn, h₄⟩ := exists_lt_of_mem_near (hδ := hδ) (T := T) (u := fun n a => F n (r a)) <|
    Nat.rec (fun a => (hT a).1) fun n ih a => (hT a).2 n ih
  refine ⟨n' - n, by omega, fun x hx => ?_⟩
  obtain ⟨L, hL, e⟩ := hF.backward n k x hx
  rw [e, e, zero_add, Nat.sub_add_cancel hn.le]
  refine hL.norm_sub_le fun y hy => ?_
  obtain ⟨L, hL, e⟩ := h y hy
  refine norm_sub_trans (e _) (norm_sub_trans (hL.norm_sub_le fun z hz => ?_) ((norm_sub_rev _ _).trans_le (e _)))
  obtain ⟨a, ζ, hζ, H⟩ := H z hz
  simpa only [H _ (hF.isIntegralTheta _), ← mul_sub, norm_mul, hζ, one_mul] using h₄ a

theorem exists_return_pow (hC : CubicThetaRelation₂) (hρ : 2⁻¹ ≤ ρ) (hρ' : ρ ≤ 1)
    (hu : ∀ w ∈ depth g 0, ∃ n ∈ division g 9, ‖F 0 (w + 3 • n)‖ = 1)
    (h : ∀ x ∈ depth g 0, ‖F 1 x - F 0 x‖ ≤ ρ) (k : ℕ) :
    ∃ m > 0, ∀ x ∈ depth g k, ‖F m x - F 0 x‖ ≤ ρ ^ (k + 1) := by
  have h₀ : 0 < ρ := by linarith
  have h₉ : Odd 9 := by decide
  induction k with
  | zero => exact ⟨1, one_pos, by simpa using h⟩
  | succ k ih =>
    obtain ⟨m, hm, ih⟩ := ih
    refine ((hF.mul m).exists_poincare_recurrence (δ := ρ ^ (k + 1 + 1)) (division_le_depth h₉ (k + 1))
      ⟨by positivity, pow_le_one₀ h₀.le hρ'⟩ fun x hx => ?_).elim
        fun n hn => ⟨n * m, mul_pos hn.1 hm, by simpa using hn.2⟩
    obtain ⟨s, hs, w, hw, rfl⟩ := exists_decomposition hx
    have hs' : 2 • s ∈ depth g k := by
      obtain ⟨n, rfl⟩ := hs
      exact division_le_depth h₉ k ⟨n, funext fun i => by simp; ring⟩
    obtain ⟨L, hL, H⟩ := exists_combination hC (hF.isIntegralTheta 0)
      ((division_le_depth_zero h₉).trans (depth_mono k.zero_le)) (division_le_mul 9 (by simp)) hs hs'
      (depth_mono k.zero_le hw) (hu w hw) (pow_le_of_le_one h₀.le hρ' k.succ_ne_zero) hρ
    refine ⟨L, hL, fun n => H _ (hF.isIntegralTheta _) ?_⟩
    simpa using (hF.mul m).norm_sub_le (k := k) (δ := ρ ^ (k + 1)) (by simpa using ih) n

end IsOrbit

variable {U : Mat g ℚ} {Ω : Mat g ℂ} {X : ℕ → Mat g ℂ} {κ : ℕ → ℂ} {F : (Fin (g + g) → ℚ) → ℂ_[2]}

theorem rotate_one : rotate 1 Ω = Ω := by simp [rotate]

theorem rotate_mul (U V : Mat g ℚ) : rotate (U * V) Ω = rotate U (rotate V Ω) := by
  simp only [rotate, Matrix.map_mul, transpose_mul, mul_assoc]

theorem isOddOrthogonal_pow (hU : IsOddOrthogonal U) : ∀ m : ℕ, IsOddOrthogonal (U ^ m)
  | 0 => ⟨by simp, fun i j => by by_cases h : i = j <;> simp [h]⟩
  | m + 1 => by
    have h := isOddOrthogonal_pow hU m
    refine ⟨by rw [pow_succ, transpose_mul, mul_assoc, ← mul_assoc _ _ U, h.1, one_mul, hU.1], fun i j => ?_⟩
    rw [pow_succ, mul_apply]
    push_cast
    exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l _ =>
      (norm_mul_le_of_le (h.2 i l) (hU.2 l j)).trans_eq (mul_one _)

theorem isOddOrthogonal_transpose (hU : IsOddOrthogonal U) : IsOddOrthogonal Uᵀ :=
  ⟨mul_eq_one_comm.1 hU.1, fun i j => hU.2 j i⟩

theorem isPeriodMatrix_rotate (hU : IsOddOrthogonal U) (hΩ : IsPeriodMatrix Ω) :
    IsPeriodMatrix (rotate U Ω) := by
  refine ⟨by simp only [IsSymm, rotate, transpose_mul, transpose_transpose, hΩ.1.eq, mul_assoc], ?_⟩
  convert hΩ.2.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit
    ((IsUnit.of_mul_eq_one_right _ hU.1).map (Rat.castHom ℝ).mapMatrix)) using 1
  ext
  simp [rotate, mul_apply]

theorem IsEventualTheta.eq (h : IsEventualTheta ι X κ F) {x a}
    (ha : ∀ᶠ j in atTop, ι (κ j * theta (X j) (toReal x)) = a) : F x = a :=
  ((h.eventually_eq x).and ha).exists.elim fun _ h => h.1.symm.trans h.2

theorem exists_koizumi_combination_eventually (hK : KoizumiFormula ι) (hU : IsOddOrthogonal U) {x} (hx : x ∈ depth g k) :
    ∃ L, IsCombination (depth g k) L ∧ ∀ {X κ F}, IsEventualTheta ι X κ F →
      ∀ᶠ j in atTop, ι (κ j * theta (rotate U (X j)) (toReal x)) = L F := by
  obtain ⟨J, _, c, y, h, H⟩ := hK g k U x hU hx
  refine ⟨_, ⟨J, ‹_›, fun j => ι (c j), y, h, rfl⟩, fun {X κ F} hF => ?_⟩
  filter_upwards [eventually_all.2 fun j => hF.eventually_eq (y j)] with j hj
  simp only [H _ (hF.isPeriodMatrix j), ← hj, Finset.mul_sum, map_sum, map_mul, mul_left_comm]

theorem exists_isOrbit (hK : KoizumiFormula ι) (hU : IsOddOrthogonal U) (hF : IsEventualTheta ι X κ F)
    (h₁ : ∀ x, ‖F x‖ ≤ 1) :
    ∃ H, IsOrbit ι H ∧ ∀ n, IsEventualTheta ι (fun j => rotate (U ^ n) (X j)) κ (H n) := by
  have hp := isOddOrthogonal_pow hU
  choose L hL H using fun n x => exists_koizumi_combination_eventually hK (hp n) (exists_mem_depth x).choose_spec
  have h (n) : IsEventualTheta ι (fun j => rotate (U ^ n) (X j)) κ (L n · F) :=
    ⟨fun j => isPeriodMatrix_rotate (hp n) (hF.isPeriodMatrix j), fun x => H n x hF⟩
  refine ⟨_, ⟨fun n => ⟨⟨_, _, h n⟩, fun x => (hL n x).norm_le fun y _ => h₁ y⟩, fun m k x hx => ?_,
    fun m k x hx => ?_⟩, h⟩
  · refine (exists_koizumi_combination_eventually hK (hp m) hx).imp fun _ H => ⟨H.1, fun n => (h _).eq ?_⟩
    simpa only [← rotate_mul, ← pow_add, add_comm m] using H.2 (h n)
  · refine (exists_koizumi_combination_eventually hK (isOddOrthogonal_transpose (hp m)) hx).imp fun _ H => ⟨H.1, fun n => (h _).eq ?_⟩
    simpa only [← rotate_mul, add_comm n, pow_add, ← mul_assoc, (hp m).1, one_mul] using H.2 (h (m + n))

end ThetaPoincareRecurrence₂

open ThetaPoincareRecurrence₂ in
theorem thetaPoincareRecurrence (hC : CubicThetaRelation₂) (hK : KoizumiFormula ι) : ThetaPoincareRecurrence₂ ι := by
  intro g U Ω c X κ f hU hΩ hfix hn hf h₁ hlt k ε hε
  let G (x) := ι (c * theta Ω (toReal x))
  have hG : IsEventualTheta ι (fun _ => Ω) (fun _ => c) G := ⟨fun _ => hΩ, fun _ => .of_forall fun _ => rfl⟩
  have hf : IsEventualTheta ι X κ fun x => ι (f x) := ⟨hf.1, fun x => (hf.2 x).mono fun _ => congrArg ι⟩
  obtain ⟨F, hF, H⟩ := exists_isOrbit hK hU hf h₁
  have H₀ : IsEventualTheta ι X κ (F 0) := by simpa only [pow_zero, ThetaPoincareRecurrence₂.rotate_one] using H 0
  have h₀ (x) : ι (f x) = F 0 x := hf.eq (H₀.2 x)
  simp only [map_sub, h₀] at hlt ⊢
  have hu (w) : ∃ n ∈ division g 9, ‖G (w + 3 • n)‖ = 1 := by
    obtain ⟨n, h⟩ := hn.exists_norm_eq w
    exact ⟨_, ⟨n, rfl⟩, (congrArg (fun x => ‖G (w + x)‖) (funext fun i => by simp; ring)).trans h⟩
  obtain ⟨ρ, hρ, hρ', h⟩ := exists_uniform hC (hF.isIntegralTheta 0) ⟨⟨_, _, hG⟩, hn.norm_le⟩ hu hlt
  have hu' (w) (hw : w ∈ depth g 0) : ∃ n ∈ division g 9, ‖F 0 (w + 3 • n)‖ = 1 := by
    obtain ⟨n, hn, e⟩ := hu w
    have := (h _ (add_mem hw (nsmul_mem (division_le_depth_zero (by decide) hn) 3))).trans_lt (hρ'.trans_eq e.symm)
    exact ⟨n, hn, by rw [← e, ← max_eq_right this.le, ← norm_add_eq_max_of_norm_ne_norm this.ne, sub_add_cancel]⟩
  have base (x) (hx : x ∈ depth g 0) : ‖F 1 x - F 0 x‖ ≤ ρ := by
    obtain ⟨L, hL, e⟩ := exists_koizumi_combination_eventually hK hU hx
    refine norm_sub_trans ?_ ((norm_sub_rev _ _).trans_le (h x hx))
    rw [(H 1).eq (a := L (F 0)) (by simpa only [pow_one] using e H₀), hG.eq (hfix ▸ e hG)]
    exact hL.norm_sub_le h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ'
  obtain ⟨m, hm, h⟩ := hF.exists_return_pow hC hρ hρ'.le hu' base (k + n)
  refine ⟨m, hm, fun x hx => ((H m).2 x).mono fun j hj => ?_⟩
  grw [hj, h x (depth_mono (by omega) hx), ← hn]
  exact pow_le_pow_of_le_one (by linarith) hρ'.le (by omega)

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke
