import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.AnalyticClosure

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix PowerSeries
open scoped Classical
attribute [-simp] Function.comp_apply
theorem form_eq_zero_of_weight_ne (sw : WrongSignWeight) {C U W B : Type} [Field C] [CharZero C] [AddCommGroup U] [Module C U] [FiniteDimensional C U] [Ring B] (σ : W → B) (ρ : W → Module.End C U)
    (br : ∀ w w', ∃ v, σ v = σ w * σ w' - σ w' * σ w ∧ ρ v = ρ w * ρ w' - ρ w' * ρ w) (sb : ∀ w w', ∃ v, σ v = σ w - σ w' ∧ ρ v = ρ w - ρ w') (R : U →ₗ[C] C) (k : ℕ) (k0 : 0 < k)
    (z : ∀ w, σ w = 0 → R ∘ₗ ρ w = 0) (e f h : W) (he : σ h * σ e - σ e * σ h = σ e + σ e) (hf : σ f * σ h - σ h * σ f = σ f + σ f) (ef : σ e * σ f - σ f * σ e = σ h)
    (re : R ∘ₗ ρ e = 0) (rh : R ∘ₗ ρ h = (k : C) • R) : R = 0 := by
  have m : ∀ w, σ w = 0 → ∀ x, ρ w x ∈ ⨆ w : {w // σ w = 0}, LinearMap.range (ρ w.1) := fun w a x => Submodule.mem_iSup_of_mem ⟨w, a⟩ ⟨x, rfl⟩
  have st : ∀ t, (⨆ w : {w // σ w = 0}, LinearMap.range (ρ w.1)).map (ρ t) ≤ ⨆ w : {w // σ w = 0}, LinearMap.range (ρ w.1) := fun t => by
    rw [Submodule.map_le_iff_le_comap]
    refine iSup_le ?_
    rintro w _ ⟨x, rfl⟩
    obtain ⟨v, a, b⟩ := br t w.1
    have := add_mem (m v (by simp [a, w.2]) x) (m w.1 w.2 (ρ t x))
    simpa [b] using this
  refine sw C U (ρ e) (ρ f) (ρ h) (⨆ w : {w // σ w = 0}, LinearMap.range (ρ w.1)) R k k0 (iSup_le fun w => LinearMap.range_le_ker_iff.2 (z _ w.2)) (by rintro _ (rfl | rfl | rfl) <;> exact st _) ?_ re rh
  have two : ∀ a b c, σ a * σ b - σ b * σ a = σ c + σ c → ∀ x, (ρ a * ρ b - ρ b * ρ a - ρ c - ρ c) x ∈ ⨆ w : {w // σ w = 0}, LinearMap.range (ρ w.1) := fun a b c q x => by
    obtain ⟨v, v1, v2⟩ := br a b
    obtain ⟨s, s1, s2⟩ := sb v c
    obtain ⟨t, t1, t2⟩ := sb s c
    rw [← v2, ← s2, ← t2]
    exact m t (by rw [t1, s1, v1, q]; abel) x
  rintro _ (rfl | rfl | rfl) _ ⟨x, rfl⟩
  · convert two h e e he x using 2; rw [LieRing.of_associative_ring_bracket, two_smul]; abel
  · rw [← neg_mem_iff]; convert two f h f hf x using 1; rw [LieRing.of_associative_ring_bracket, two_smul]; simp; abel
  · obtain ⟨v, v1, v2⟩ := br e f
    obtain ⟨s, s1, s2⟩ := sb v h
    rw [LieRing.of_associative_ring_bracket, ← v2, ← s2]
    exact m s (by rw [s1, v1, ef, sub_self]) x
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem corner_cocycle_apply_loop {R : Type} [CommRing R] (M : OnePunctureFrame X) (o : Fin M.C.g) (ψ χ : X.Q →* R) (η α f : X.Q → R) (v : ∀ i ≠ .inl o, ψ (M.z i) = 1 ∧ χ (M.z i) = 1) (e0 : η (M.z (.inr o)) = 0)
    (e : ∀ x y, η (x * y) = η x * χ y + ψ x * η y) (c : ∀ x y, f (x * y) = f x + ψ x * f y + η x * α y) : f M.x = (ψ (M.z (.inl o)) - 1) * f (M.z (.inr o)) + mu (η ∘ M.z) (α ∘ M.z) := by
  have e1 : η 1 = 0 := by simpa using e 1 1
  have l : ∀ l : List X.Q, (∀ y ∈ l, ψ y = 1 ∧ η y = 0) → f l.prod = (l.map f).sum := fun l h => by
    induction l with
    | nil => simpa [e1] using c 1 1
    | cons y l i => simp [c, h y (by simp), i fun z m => h z (by simp [m])]
  have k : ∀ a b : X.Q, ψ b = 1 → χ b = 1 → η b * (ψ a - χ a) = 0 → (ψ (a * b * a⁻¹ * b⁻¹) = 1 ∧ η (a * b * a⁻¹ * b⁻¹) = 0) ∧ f (a * b * a⁻¹ * b⁻¹) = (ψ a - 1) * f b + (η a * α b - η b * α a) := fun a b s t u => by
    obtain ⟨y, hy⟩ : ∃ y, y = a * b * a⁻¹ * b⁻¹ := ⟨_, rfl⟩
    have q : y * (b * a) = a * b := by rw [hy]; group
    have y1 : ψ y = 1 := ((Group.isUnit (b * a)).map ψ).mul_right_cancel (by rw [← map_mul, q, map_mul, map_mul, one_mul, mul_comm])
    have y2 : η y = 0 := ((Group.isUnit (b * a)).map χ).mul_right_cancel (by
      have := e y (b * a); rw [q, e, e, y1, s, t] at this; linear_combination u - this)
    have := c y (b * a)
    rw [q, c, c, y1, y2, s] at this
    rw [← hy]
    exact ⟨⟨y1, y2⟩, by linear_combination -this⟩
  have k' := fun i => k (M.z (.inl i)) (M.z (.inr i)) (v _ (by simp)).1 (v _ (by simp)).2 (by
    obtain rfl | u := eq_or_ne i o
    · simp [e0]
    · simp [v (.inl i) (by simpa using u)])
  rw [OnePunctureFrame.x, M.lop.1, rel, l _ (by simpa [List.mem_ofFn, Function.comp_apply] using fun i => (k' i).1), List.map_ofFn, List.sum_ofFn, mu]
  refine (Finset.sum_congr rfl fun i _ => (k' i).2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_eq_single o (fun i _ u => by simp [v (.inl i) (by simpa using u)]) (by simp)]
  rfl
theorem twisted_derivation_eq_zero_of_generators {R : Type} [Ring R] (M : OnePunctureFrame X) {f χ η : X.Q → R} (c : IsClosed {x | f x = 0}) (h : ∀ x y, f (x * y) = f x * η y + χ x * f y) (h1 : f 1 = 0) (z : ∀ i, f (M.z i) = 0) : f = 0 :=
  funext (mem_closed_submonoid_of_generators₂ X.pro X.fr ⟨⟨{x | f x = 0}, fun {x y} a b => show f _ = 0 by rw [h, a, b]; simp⟩, h1⟩ c fun i => by simpa [Function.comp_apply] using z (M.e.symm i))
variable (X) in
abbrev univariateSeriesFunctionSpace := evR X Unit (evS X)
theorem isClosed_zero_set_univariateSeriesFunction {f} (h : f ∈ univariateSeriesFunctionSpace X) : IsClosed {x | f x = 0} := by
  have : {x | f x = 0} = ⋂ I, {x | f x I = 0} := Set.ext fun x => by rw [Set.mem_iInter]; exact funext_iff
  rw [this]
  exact isClosed_iInter fun I => let ⟨_, _, _, a⟩ := h I; isClosed_eq a.1 continuous_const
theorem mul_mem_univariateSeriesFunctionSpace {f g} (a : f ∈ univariateSeriesFunctionSpace X) (b : g ∈ univariateSeriesFunctionSpace X) : f * g ∈ univariateSeriesFunctionSpace X := fun I => by
  have : (fun q => (f * g) q I) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, (fun q => f q x.1) * fun q => g q x.2 := funext fun q => by
    rw [Finset.sum_apply]; exact MvPowerSeries.coeff_mul I (f q) (g q)
  rw [this]
  exact Submodule.sum_mem _ fun x _ => k0_ac_mul (a _) (b _)
theorem coeff_derivative_univariate_series (I : Unit →₀ ℕ) : (∃ (J : Unit →₀ ℕ) (c : ℂ_[p]), ∀ f : PS p Unit, PowerSeries.derivative (R := ℂ_[p]) f I = c • f J) ∧ ∃ c : ℂ_[p], ∀ x, (C x : PS p Unit) I = c • x := by
  refine ⟨⟨Finsupp.single () (I () + 1), I () + 1, fun f => ?_⟩, if I = 0 then 1 else 0, fun x => (MvPowerSeries.coeff_C I x).trans (by simp)⟩
  have := coeff_derivative f (I ())
  rw [coeff_def (s := I) rfl, mul_comm] at this
  exact this
theorem derivative_mem_univariateSeriesFunctions {f} (a : f ∈ univariateSeriesFunctionSpace X) : (fun q => PowerSeries.derivative (R := ℂ_[p]) (f q)) ∈ univariateSeriesFunctionSpace X := fun I => by
  obtain ⟨J, c, e⟩ := (coeff_derivative_univariate_series (p := p) I).1
  simp only [e]
  exact Submodule.smul_mem _ c (a J)
theorem C_comp_mem_univariateSeriesFunctionSpace {f} (a : f ∈ evS X) : (fun q => C (f q)) ∈ univariateSeriesFunctionSpace X := fun I => by
  obtain ⟨c, e⟩ := (coeff_derivative_univariate_series (p := p) I).2
  simp only [e]
  exact Submodule.smul_mem _ c a
variable (an : LogarithmConvergenceBounds₂) (w : WordCombination X)
def tsT : (X.Q → PS p Unit) →ₗ[PS p Unit] X.Q → PS p Unit := SurfaceGroupOuterActions.M.mkL (ev_ev an w).lin.choose
theorem wordOperator_eq_coeffwise_eval {f} (a : f ∈ univariateSeriesFunctionSpace X) : tsT an w f = SurfaceGroupOuterActions.M.cf (ev w) f := funext fun q => funext fun I => congrFun ((ev_ev an w).lin.choose_spec _ (a I)).symm q
theorem wordOperator_mem_univariateSeriesFunctionSpace {f} (a : f ∈ univariateSeriesFunctionSpace X) : tsT an w f ∈ univariateSeriesFunctionSpace X := wordOperator_eq_coeffwise_eval an w a ▸ fun I => (ev_ev an w).mem (a I)
theorem tsT_derivative (f : X.Q → PS p Unit) (q) : tsT an w (fun q => PowerSeries.derivative (R := ℂ_[p]) (f q)) q = PowerSeries.derivative (R := ℂ_[p]) (tsT an w f q) := funext fun I => by
  obtain ⟨J, c, e⟩ := (coeff_derivative_univariate_series (p := p) I).1
  rw [e]
  refine .trans ?_ (congrFun ((ev_ev an w).lin.choose.map_smul c (f · J)) q)
  exact congrArg ((ev_ev an w).lin.choose · q) (funext fun y => e _)
theorem tsT_C_eq_C_ev {f} (a : f ∈ evS X) (q) : tsT an w (fun q => C (f q)) q = C (ev w f q) := funext fun I => by
  obtain ⟨c, e⟩ := (coeff_derivative_univariate_series (p := p) I).2
  rw [e, (ev_ev an w).lin.choose_spec _ a]
  refine .trans ?_ (congrFun ((ev_ev an w).lin.choose.map_smul c f) q)
  exact congrArg ((ev_ev an w).lin.choose · q) (funext fun y => e _)
theorem wordOperator_coderivation_eq_sum {κ : Type} [Fintype κ] (m : X.Q → X.Q → X.Q) (R : X.Q → X.Q → Prop) (r : ∀ e x y, R x y → X.κ e (m x y) = m (X.κ e x) (X.κ e y) ∧ R (X.κ e x) (X.κ e y))
    (u v : κ → X.Q → PS p Unit) {f} (a : ∀ k, u k ∈ univariateSeriesFunctionSpace X ∧ v k ∈ univariateSeriesFunctionSpace X) (b : f ∈ univariateSeriesFunctionSpace X) (c : ∀ x y, R x y → f (m x y) = ∑ k, u k x * v k y) (x y) (s : R x y) :
    tsT an w f (m x y) = ∑ k, (tsT an w (u k) x * v k y + u k x * tsT an w (v k) y) := funext fun I => by
  have q : ∀ a b : PS p Unit, MvPowerSeries.coeff I (a * b) = ∑ j : Finset.HasAntidiagonal.antidiagonal I, a j.1.1 * b j.1.2 := fun a b =>
    (MvPowerSeries.coeff_mul I a b).trans (Finset.sum_coe_sort _ fun j : _ × _ => a j.1 * b j.2).symm
  have := (ev_ev an w).cop (κ × Finset.HasAntidiagonal.antidiagonal I) m R r (fun j q => u j.1 q j.2.1.1) (fun j q => v j.1 q j.2.1.2) (f · I) (fun j => ⟨(a _).1 _, (a _).2 _⟩) (b I) (fun x y s => by
    change MvPowerSeries.coeff I (f _) = _
    rw [c x y s, map_sum, Fintype.sum_prod_type]; simp only [q]) x y s
  rw [wordOperator_eq_coeffwise_eval an w b]
  refine this.trans (Eq.symm ?_)
  change MvPowerSeries.coeff I (∑ k, _) = _
  rw [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, q, q, wordOperator_eq_coeffwise_eval an w (a k).1, wordOperator_eq_coeffwise_eval an w (a k).2, Finset.sum_add_distrib]
  rfl
theorem one_mem_univariateSeriesFunctionSpace : (1 : X.Q → PS p Unit) ∈ univariateSeriesFunctionSpace X := C_comp_mem_univariateSeriesFunctionSpace (f := 1) ⟨1, 0, zero_lt_one, continuous_const, fun l y => by
  have : ∀ (l : List X.Q) y, IteratedDifference₂ l (1 : X.F) y = 0 ^ l.length := fun l => by induction l <;> simp [IteratedDifference₂, *]
  simp [this]⟩
theorem wordOperator_mul_apply {f g} (a : f ∈ univariateSeriesFunctionSpace X) (b : g ∈ univariateSeriesFunctionSpace X) (q) : tsT an w (f * g) q = tsT an w f q * g q + f q * tsT an w g q := by
  simpa using wordOperator_coderivation_eq_sum an w (κ := Unit) (fun x _ => x) Eq (fun _ _ _ e => ⟨rfl, e ▸ rfl⟩) (fun _ => f) (fun _ => g) (fun _ => ⟨a, b⟩) (mul_mem_univariateSeriesFunctionSpace a b) (fun x y e => by simp [e]) q q rfl
theorem wordOperator_one : tsT an w 1 = 0 := funext fun q => by simpa using wordOperator_mul_apply an w one_mem_univariateSeriesFunctionSpace one_mem_univariateSeriesFunctionSpace q
theorem wordOperator_corner_cocycle {f ψ η α} (a : f ∈ univariateSeriesFunctionSpace X) (b : ψ ∈ univariateSeriesFunctionSpace X) (c : η ∈ univariateSeriesFunctionSpace X) (d : α ∈ univariateSeriesFunctionSpace X) (h : ∀ x y, f (x * y) = f x + ψ x * f y + η x * α y) (x y) :
    tsT an w f (x * y) = tsT an w f x + (tsT an w ψ x * f y + ψ x * tsT an w f y) + (tsT an w η x * α y + η x * tsT an w α y) := by
  simpa [Fin.sum_univ_three, wordOperator_one] using wordOperator_coderivation_eq_sum an w (· * ·) (fun _ _ => True) (fun _ _ _ _ => ⟨map_mul _ _ _, trivial⟩) ![f, ψ, η] ![1, f, α]
    (fun k => by fin_cases k <;> simp [*, one_mem_univariateSeriesFunctionSpace]) a (fun x y _ => by simp [h, Fin.sum_univ_three]) x y trivial
end ProPGrothendieck.SurfaceGroupOuterActions.K
