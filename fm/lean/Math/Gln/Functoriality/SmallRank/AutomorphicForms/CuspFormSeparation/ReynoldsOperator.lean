import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.Statement
open MvPolynomial LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E2
theorem char_indep {κ : Type} (T : Finset κ) (w : κ → ℝ) (b : κ → ℂ)
    (h : ∀ s : ℂ, ∑ m ∈ T, Complex.exp (s * w m) * b m = 0) (w0 : ℝ) :
    ∑ m ∈ T with w m = w0, b m = 0 := by
  classical
  let χ : ℝ → Multiplicative ℂ →* ℂ := fun x =>
    ⟨⟨fun s => Complex.exp (s.toAdd * x), by simp⟩, fun s t => by simp [add_mul, Complex.exp_add]⟩
  have hi : Function.Injective χ := fun x y e => by
    have := congrArg (fun f : Multiplicative ℂ →* ℂ => ‖f (.ofAdd 1)‖) e
    simpa [χ, Complex.norm_exp] using this
  have li := (linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp χ hi
  refine linearIndependent_iff'.1 li (insert w0 (T.image w)) (fun x => ∑ m ∈ T with w m = x, b m) ?_ w0
    (Finset.mem_insert_self _ _)
  funext s
  rw [Pi.zero_apply, ← h s.toAdd, Finset.sum_apply, ← Finset.sum_fiberwise_of_maps_to (t := insert w0 (T.image w)) (g := w)
    fun m hm => Finset.mem_insert_of_mem (Finset.mem_image_of_mem w hm)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Function.comp]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [(Finset.mem_filter.1 hm).2, mul_comm]; rfl
theorem cpow_eq {q : ℝ} (hq : 1 < q) (s : ℂ) : (q : ℂ) ^ s = Complex.exp (s * Real.log q) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by linarith : q ≠ 0)), Complex.ofReal_log (by linarith),
    mul_comm]
theorem ev_ne {τ : Type} {q : τ → ℝ} (hq : ∀ j, 1 < q j) {P : MvPolynomial τ ℂ} (hP : P ≠ 0) :
    ∃ z : τ → ℂ, eval (fun j => (q j : ℂ) ^ z j) P ≠ 0 := by
  by_contra h
  push Not at h
  refine hP (funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl) fun x hx => ?_)
  rw [map_zero, ← h fun j => Complex.log (x j) / Real.log (q j)]
  congr 2; funext j
  rw [cpow_eq (hq j), div_mul_cancel₀ _ (by exact_mod_cast (Real.log_pos (hq j)).ne'),
    Complex.exp_log (hx j trivial)]
section loc
variable {σ J : Type} [Fintype σ] [Finite J] (q : ℝ) (π : J → Equiv.Perm σ) (c : J → σ → ℂ)
def gm (j : J) (z : σ → ℂ) : σ → ℂ := fun i => z (π j i) + c j i
def Gam : Type := Set.range fun j z => powerPoint q (gm π c j z)
instance : Fintype (Gam q π c) := by unfold Gam; exact Fintype.ofFinite _
theorem gm_surj (j) : Function.Surjective (gm π c j) := fun z =>
  ⟨fun i => z ((π j).symm i) - c j ((π j).symm i), funext fun i => by simp [gm]⟩
def Cl : Prop := ∀ j j', ∃ j'', ∀ z i, powerPoint q (gm π c j' (gm π c j z)) i = powerPoint q (gm π c j'' z) i
variable {q π c}
theorem exists_perm (h : Cl q π c) (j) : ∃ e : Gam q π c ≃ Gam q π c, ∀ Φ, (e Φ).1 = Φ.1 ∘ gm π c j := by
  let f : Gam q π c → Gam q π c := fun Φ => ⟨Φ.1 ∘ gm π c j, by
    obtain ⟨_, j', rfl⟩ := Φ
    obtain ⟨j'', e⟩ := h j j'
    exact ⟨j'', funext fun z => funext fun i => (e z i).symm⟩⟩
  exact ⟨.ofBijective f (Finite.injective_iff_bijective.1 fun a b e => Subtype.ext
    ((gm_surj π c j).injective_comp_right (congrArg Subtype.val e))), fun _ => rfl⟩
theorem ofReal_cpow_add (hq : 1 < q) (a b : ℂ) : (q : ℂ) ^ (a + b) = q ^ a * q ^ b :=
  Complex.cpow_add _ _ (by exact_mod_cast (by linarith : q ≠ 0))
variable (q π c) in
def av (m : σ → ℕ) (z : σ → ℂ) : ℂ := ∑ Φ : Gam q π c, ∏ i, Φ.1 z i ^ m i
theorem reynoldsAverage_invariant (h : Cl q π c) (m j z) : av q π c m (gm π c j z) = av q π c m z := by
  obtain ⟨e, he⟩ := exists_perm h j
  rw [av, av, ← e.sum_comp fun Φ => ∏ i, Φ.1 z i ^ m i]; simp [he]
theorem laurent_av (hq : 1 < q) (m) : Laurent q (av q π c m) := by
  choose j hj using fun Φ : Gam q π c => Φ.2
  refine ⟨∑ Φ : Gam q π c, ∏ i, (X (π (j Φ) i) * C ((q : ℂ) ^ c (j Φ) i)) ^ m i, 0, fun z => ?_⟩
  simp [av, ← hj, powerPoint, gm, ofReal_cpow_add hq]
theorem reynoldsAverage_add_const (hq : 1 < q) (m z) (s : ℂ) : av q π c m (fun i => z i + s) =
    Complex.exp (s * ((∑ i, m i : ℕ) * Real.log q : ℝ)) * av q π c m z := by
  rw [av, av, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  obtain ⟨_, j, rfl⟩ := Φ
  have : ∀ i, powerPoint q (gm π c j fun i => z i + s) i = q ^ s * powerPoint q (gm π c j z) i := fun i => by
    simp only [powerPoint, gm, ← ofReal_cpow_add hq]; congr 1; ring
  simp only [this, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [cpow_eq hq, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring
end loc
theorem alg {ι : Type} [Fintype ι] [DecidableEq ι] {σ J : ι → Type} [∀ v, Fintype (σ v)] [∀ v, Finite (J v)]
    {q : ι → ℝ} (hq : ∀ v, 1 < q v) (π : ∀ v, J v → Equiv.Perm (σ v)) (c : ∀ v, J v → σ v → ℂ)
    (hcl : ∀ v, Cl (q v) (π v) (c v)) (hid : ∀ v, ∃ j, π v j = 1 ∧ c v j = 0) (Y : Set (∀ v, σ v → ℂ))
    {P : MvPolynomial (Σ v, σ v) ℂ} (hP : P ≠ 0)
    (hY : ∀ y ∈ Y, ∀ s : ℂ, eval (fun j => (q j.1 : ℂ) ^ (y j.1 j.2 + s)) P = 0) :
    ∃ (κ : Type) (K : Finset κ) (co : κ → ℂ) (a : κ → ∀ v, (σ v → ℂ) → ℂ) (d : κ → ι → ℝ) (w : ℝ),
      (∀ m v, Laurent (q v) (a m v) ∧ (∀ j z, a m v (gm (π v) (c v) j z) = a m v z) ∧
        ∀ z, a m v (fun i => z i + 1) = d m v * a m v z) ∧ (∀ m ∈ K, ∏ v, d m v = w) ∧
      (∀ y ∈ Y, ∑ m ∈ K, co m * ∏ v, a m v (y v) = 0) ∧ ∃ z : ∀ v, σ v → ℂ, ∑ m ∈ K, co m * ∏ v, a m v (z v) ≠ 0 := by
  classical
  let G := ∀ v, Gam (q v) (π v) (c v)
  choose j hj using fun (Φ : G) v => (Φ v).2
  let ev : (∀ v, σ v → ℂ) → MvPolynomial (Σ v, σ v) ℂ →+* ℂ := fun z => eval fun i => (q i.1 : ℂ) ^ z i.1 i.2
  let evG : G → (∀ v, σ v → ℂ) → MvPolynomial (Σ v, σ v) ℂ →+* ℂ := fun Φ z => eval fun i => (Φ i.1).1 (z i.1) i.2
  have e1 : ∀ Φ z, evG Φ z = ev fun v => gm (π v) (c v) (j Φ v) (z v) := fun Φ z => by
    simp only [evG, ev, ← hj]; rfl
  let τ : G → MvPolynomial (Σ v, σ v) ℂ := fun Φ => aeval (fun i : Σ v, σ v =>
    (X ⟨i.1, π i.1 (j Φ i.1) i.2⟩ * C ((q i.1 : ℂ) ^ c i.1 (j Φ i.1) i.2) : MvPolynomial (Σ v, σ v) ℂ)) P
  have e2 : ∀ Φ z, ev z (τ Φ) = evG Φ z P := fun Φ z => by
    rw [e1]
    simp only [τ, ev, aeval_def, eval₂_comp_left, gm, ofReal_cpow_add (hq _)]
    show _ = eval₂ (RingHom.id ℂ) _ P
    congr 1
    · ext x; simp
    · ext i; simp
  have ne : ∀ Q : MvPolynomial (Σ v, σ v) ℂ, Q ≠ 0 → ∃ z, ev z Q ≠ 0 := fun Q hQ => by
    obtain ⟨z, hz⟩ := ev_ne (q := fun i : Σ v, σ v => q i.1) (fun i => hq _) hQ
    exact ⟨fun v i => z ⟨v, i⟩, hz⟩
  let N := ∏ Φ, τ Φ
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun Φ _ h => by
    obtain ⟨z, hz⟩ := ne P hP
    choose z' hz' using fun v => gm_surj (π v) (c v) (j Φ v) (z v)
    have := e2 Φ z'
    simp only [h, map_zero, e1, hz'] at this
    exact hz this.symm
  have eN : ∀ z, ev z N = ∏ Φ, evG Φ z P := fun z => by simp only [N, map_prod, e2]
  clear_value N τ
  have e3 : ∀ Ψ z, evG Ψ z N = ev z N := fun Ψ z => by
    choose e he using fun v => exists_perm (hcl v) (j Ψ v)
    rw [e1, eN z, eN fun v => gm (π v) (c v) (j Ψ v) (z v), ← (Equiv.piCongrRight e).prod_comp fun Φ => evG Φ z P]
    refine Finset.prod_congr rfl fun Φ _ => ?_
    simp [evG, he]
  let a : ((Σ v, σ v) →₀ ℕ) → ∀ v, (σ v → ℂ) → ℂ := fun m v => av (q v) (π v) (c v) fun i => m ⟨v, i⟩
  have e4 : ∀ z, ∑ m ∈ N.support, N.coeff m * ∏ v, a m v (z v) = Fintype.card G * ev z N := fun z => by
    have : ∑ Ψ, evG Ψ z N = Fintype.card G * ev z N := by simp [e3]
    rw [← this]
    simp only [evG, eval_eq', a, av, Fintype.prod_sum, Finset.mul_sum, Fintype.prod_sigma]
    exact Finset.sum_comm
  choose j0 hj0 using hid
  let Φ0 : G := fun v => ⟨_, j0 v, rfl⟩
  have e0 : ∀ z, evG Φ0 z = ev z := fun z => by simp [evG, ev, Φ0, gm, hj0, powerPoint]
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨Φ0⟩).ne'
  let wv : ((Σ v, σ v) →₀ ℕ) → ι → ℝ := fun m v => (∑ i, m ⟨v, i⟩ : ℕ) * Real.log (q v)
  have e5 : ∀ y ∈ Y, ∀ s : ℂ, ∑ m ∈ N.support, Complex.exp (s * (∑ v, wv m v : ℝ)) *
      (N.coeff m * ∏ v, a m v (y v)) = 0 := fun y hy s => by
    have h0 : ev (fun v i => y v i + s) N = 0 := by
      rw [eN fun v i => y v i + s]
      refine Finset.prod_eq_zero (Finset.mem_univ Φ0) ?_
      rw [e0 fun v i => y v i + s]; exact hY y hy s
    have := e4 fun v i => y v i + s
    rw [h0, mul_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [a, reynoldsAverage_add_const (hq _), Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, wv,
      Complex.ofReal_sum]
    ring
  obtain ⟨z, hz⟩ := ne N hN
  have hz' := mul_ne_zero hG hz
  rw [← e4, ← Finset.sum_fiberwise_of_maps_to (g := fun m => ∑ v, wv m v) fun m hm =>
    Finset.mem_image_of_mem (fun m => ∑ v, wv m v) hm] at hz'
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz'
  refine ⟨_, N.support.filter fun m => ∑ v, wv m v = w, fun m => N.coeff m, a, fun m v => Real.exp (wv m v),
    Real.exp w, fun m v => ⟨laurent_av (hq v) _, reynoldsAverage_invariant (hcl v) _, fun z => ?_⟩, fun m hm => ?_,
    fun y hy => char_indep _ _ _ (e5 y hy) w, z, hw⟩
  · simp only [a, reynoldsAverage_add_const (hq _), one_mul, wv, Complex.ofReal_exp]
  · rw [← Real.exp_sum, (Finset.mem_filter.1 hm).2]
end SymplecticTransfer.E2
