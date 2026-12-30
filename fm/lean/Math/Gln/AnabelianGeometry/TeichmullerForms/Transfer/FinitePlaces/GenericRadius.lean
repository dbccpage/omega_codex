import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.GenericDisc
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Norms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
open Filter

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} (C : Coordinates W d)

namespace GenericDisc
open MvPolynomial (aeval pderiv)
variable {v : AbsoluteValue Qbar ℝ} {w : AbsoluteValue W ℝ} {x : Fin d → W} {a : Fin d → Qbar} {f g : W}

theorem coeff_le (hw : IsGauss v x w) (Q : MvPolynomial (Fin d) Qbar) (α : Fin d →₀ ℕ) :
    v (Q.coeff α) ≤ w (aeval x Q) := by
  rw [hw.apply_aeval]
  refine le_ciSup (f := fun α => v (Q.coeff α)) ⟨∑ β ∈ Q.support, v (Q.coeff β), ?_⟩ α
  rintro _ ⟨β, rfl⟩
  by_cases h : Q.coeff β = 0
  · simp only [h, map_zero]; positivity
  · exact Finset.single_le_sum (f := fun α => v (Q.coeff α)) (fun _ _ => v.nonneg _) (by simpa using h)

theorem apply_monomial (hw : IsGauss v x w) (α : Fin d →₀ ℕ) (c : Qbar) :
    w (aeval x (MvPolynomial.monomial α c)) = v c := by
  refine le_antisymm ?_ (by simpa using coeff_le hw (.monomial α c) α)
  rw [hw.apply_aeval]
  refine ciSup_le fun β => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs <;> simp

theorem apply_algebraMap (hw : IsGauss v x w) (c : Qbar) : w (algebraMap Qbar W c) = v c := by
  simpa using apply_monomial hw 0 c

theorem deriv_aeval (hx : ∀ i j, C.D i (x j) = if i = j then 1 else 0) (i : Fin d)
    (Q : MvPolynomial (Fin d) Qbar) : C.D i (aeval x Q) = aeval x (pderiv i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => by_cases h : i = j <;> simp_all

theorem deriv_aeval_le (hv : IsAbove v ℓ) (hw : IsGauss v (fun i => C.x i - algebraMap Qbar W (a i)) w)
    (i : Fin d) (Q : MvPolynomial (Fin d) Qbar) : w (C.D i (aeval C.x Q)) ≤ w (aeval C.x Q) := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin d) Qbar,
      aeval C.x Q = aeval (fun i => C.x i - algebraMap Qbar W (a i)) P :=
    ⟨MvPolynomial.bind₁ (fun i => .X i + .C (a i)) Q, by simp [MvPolynomial.aeval_bind₁]⟩
  rw [hP, deriv_aeval C (by simp [C.D_x]), hw.apply_aeval (pderiv i P)]
  refine ciSup_le fun α => le_trans ?_ (coeff_le hw P (α + .single i 1))
  rw [MvPolynomial.coeff_pderiv, map_mul, ← Nat.cast_succ]
  exact mul_le_of_le_one_right (v.nonneg _) (hv.isNonarchimedean.apply_natCast_le_one (by simp) (by simp))

theorem deriv_le (hv : IsAbove v ℓ) (hw : IsGauss v (fun i => C.x i - algebraMap Qbar W (a i)) w)
    (i : Fin d) (hf : f ∈ IntermediateField.adjoin Qbar (Set.range C.x)) : w (C.D i f) ≤ w f := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff Qbar C.x f).1 hf
  have hP := deriv_aeval_le C hv hw i P
  have hQ := deriv_aeval_le C hv hw i Q
  generalize aeval C.x P = f at *
  generalize aeval C.x Q = g at *
  have : w (g * C.D i f - f * C.D i g) ≤ w g * w f := by
    rw [sub_eq_add_neg]
    refine (hw.isNonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; gcongr
    · rw [w.map_neg, map_mul, mul_comm]; gcongr
  simp only [Derivation.leibniz_div, smul_eq_mul, map_mul, map_pow, map_inv₀, map_div₀]
  calc _ ≤ (w g)⁻¹ ^ 2 * (w g * w f) := by gcongr
    _ = _ := by field_simp

def GrowthLE (ℓ κ : ℕ) (f : W) : Prop :=
  ∀ v, IsAbove v ℓ → ∀ (a : Fin d → Qbar) (R : ℝ), 2 ≤ R → (∀ i, v (a i) ≤ R) →
    ∀ w, IsGauss v (fun i => C.x i - algebraMap Qbar W (a i)) w → w f ≤ R ^ κ

variable {C} in
theorem GrowthLE.mono {κ κ' : ℕ} (h : GrowthLE C ℓ κ f) (hκ : κ ≤ κ') : GrowthLE C ℓ κ' f :=
  fun v hv a R hR ha w hw => (h v hv a R hR ha w hw).trans (pow_le_pow_right₀ (by linarith) hκ)

variable {C} in
theorem GrowthLE.mul {κ κ' : ℕ} (h : GrowthLE C ℓ κ f) (h' : GrowthLE C ℓ κ' g) :
    GrowthLE C ℓ (κ + κ') (f * g) := fun v hv a R hR ha w hw => by
  rw [map_mul, pow_add]
  exact mul_le_mul (h v hv a R hR ha w hw) (h' v hv a R hR ha w hw) (w.nonneg _) (by positivity)

theorem growthLE_algebraMap (ℓ : ℕ) (c : Qbar) : ∃ κ, GrowthLE C ℓ κ (algebraMap Qbar W c) := by
  have hc : c • (1 : W) ∈ sections ⊤ {1} := Submodule.smul_mem _ c (mem_sections_of_mem rfl (one_mem _))
  obtain ⟨n, hn, h⟩ := exists_dominated (Set.finite_singleton _) (Set.singleton_nonempty _) hc
  obtain ⟨κ, hκ⟩ := pow_unbounded_of_one_lt ((ℓ : ℝ)⁻¹ ^ padicValNat ℓ n)⁻¹ one_lt_two
  refine ⟨κ, fun v hv a R hR _ w hw => ?_⟩
  obtain ⟨z⟩ : Nonempty (Point W) := inferInstance
  obtain ⟨_, rfl, f, -, hf, hz⟩ := (h v).1 hv.isNonarchimedean z
  rw [mul_one] at hf
  rw [← hf, z.value_smul, z.value_one, mul_one,
    apply_natCast hv.isNonarchimedean hv.prime hv.apply_eq hn.ne'] at hz
  rw [apply_algebraMap hw]
  exact hz.trans (hκ.le.trans (by gcongr))

theorem growthLE_aeval (ℓ : ℕ) (Q : MvPolynomial (Fin d) Qbar) : ∃ κ, GrowthLE C ℓ κ (aeval C.x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using growthLE_algebraMap C ℓ c
  | add P Q hP hQ =>
    obtain ⟨κ, h⟩ := hP
    obtain ⟨κ', h'⟩ := hQ
    refine ⟨κ + κ', fun v hv a R hR ha w hw => ?_⟩
    rw [map_add]
    exact (hw.isNonarchimedean _ _).trans
      (max_le (h.mono (by omega) v hv a R hR ha w hw) (h'.mono (by omega) v hv a R hR ha w hw))
  | mul_X P i hP =>
    obtain ⟨κ, h⟩ := hP
    rw [map_mul, MvPolynomial.aeval_X]
    refine ⟨κ + 1, h.mul fun v hv a R hR ha w hw => ?_⟩
    have h₁ : w (C.x i - algebraMap Qbar W (a i)) = 1 := by
      simpa [MvPolynomial.aeval_monomial] using apply_monomial hw (.single i 1) 1
    have := hw.isNonarchimedean (C.x i - algebraMap Qbar W (a i)) (algebraMap Qbar W (a i))
    rw [sub_add_cancel, h₁, apply_algebraMap hw] at this
    rw [pow_one]
    exact this.trans (max_le (by linarith) (ha i))

theorem growthLE_inv_aeval (ℓ : ℕ) (Q : MvPolynomial (Fin d) Qbar) :
    ∃ κ, GrowthLE C ℓ κ (aeval C.x Q)⁻¹ := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ α, Q.coeff α ≠ 0 → α.degree ≤ n :=
    ⟨Q.totalDegree, fun α h => MvPolynomial.le_totalDegree (by simpa using h)⟩
  induction n using Nat.strong_induction_on generalizing Q with | _ n ih =>
  by_cases! h : ∀ α i, Q.coeff (α + .single i 1) = 0
  · have : Q = .C (Q.coeff 0) := by
      ext α
      induction α using multiIndex_induction with
      | zero => simp
      | succ α i _ => rw [h, MvPolynomial.coeff_C, if_neg (Ne.symm (by simp))]
    rw [this]
    simpa using growthLE_algebraMap C ℓ (Q.coeff 0)⁻¹
  obtain ⟨α, i, h⟩ := h
  have hd (β) (hβ : Q.coeff (β + .single i 1) ≠ 0) : β.degree + 1 ≤ n := by
    simpa only [map_add, Finsupp.degree_single] using hn _ hβ
  obtain ⟨κ, hκ⟩ := ih (n - 1) (by have := hd α h; omega) (pderiv i Q) fun β hβ => by
    rw [MvPolynomial.coeff_pderiv] at hβ
    have := hd β (left_ne_zero_of_mul hβ)
    omega
  have h₀ : aeval C.x (pderiv i Q) ≠ 0 := fun h₀ => mul_ne_zero h (Nat.cast_add_one_ne_zero (α i)) (by
    rw [← MvPolynomial.coeff_pderiv, C.isTranscendenceBasis.1.eq_zero_of_aeval_eq_zero _ h₀]; simp)
  refine ⟨κ, fun v hv a R hR ha w hw => le_trans ?_ (hκ v hv a R hR ha w hw)⟩
  rw [map_inv₀, map_inv₀]
  exact inv_anti₀ (w.pos h₀) (deriv_aeval C C.D_x i Q ▸ deriv_aeval_le C hv hw i Q)

theorem eventually_growthLE (ℓ : ℕ) (hf : f ∈ IntermediateField.adjoin Qbar (Set.range C.x)) :
    ∀ᶠ κ in atTop, GrowthLE C ℓ κ f := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff Qbar C.x f).1 hf
  obtain ⟨κ, h⟩ := growthLE_aeval C ℓ P
  obtain ⟨κ', h'⟩ := growthLE_inv_aeval C ℓ Q
  rw [div_eq_mul_inv]
  exact eventually_atTop.2 ⟨_, fun _ => (h.mul h').mono⟩

theorem exists_spanning (K : IntermediateField Qbar W) [Algebra.IsAlgebraic K W]
    {Z : IntermediateField Qbar W} (hZ : Z.FG) : ∃ (L : IntermediateField Qbar W) (n : ℕ) (e : Fin n → W),
    K ≤ L ∧ Z ≤ L ∧ (∀ k, e k ∈ L) ∧ ∀ b ∈ L, ∃ c : Fin n → W, (∀ k, c k ∈ K) ∧ b = ∑ k, c k * e k := by
  obtain ⟨S, rfl⟩ := hZ
  obtain ⟨L, hS, _⟩ : ∃ L : IntermediateField K W, (S : Set W) ⊆ L ∧ FiniteDimensional K L :=
    ⟨_, IntermediateField.subset_adjoin _ _,
      IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _⟩
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin (R := K) (M := L)
  refine ⟨L.restrictScalars Qbar, n, fun k => e k, fun b hb => L.algebraMap_mem ⟨b, hb⟩,
    IntermediateField.adjoin_le_iff.2 hS, fun k => (e k).2, fun b hb => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (he.ge (x := ⟨b, hb⟩) trivial)
  exact ⟨fun k => c k, fun k => (c k).2, (congrArg L.val hc.symm).trans (map_sum _ _ _)⟩

end GenericDisc

open GenericDisc in
theorem exists_radius (ℓ : ℕ) {Z : IntermediateField Qbar W} (hZ : Z.FG) :
    ∃ c > 0, ∃ κ : ℕ, ∀ v, IsAbove v ℓ → ∀ (a : Fin d → Qbar) (R : ℝ), 1 ≤ R → (∀ i, v (a i) ≤ R) →
      ∀ w, IsGauss v (fun i => C.x i - algebraMap Qbar W (a i)) w →
        ∀ b ∈ Z, HasRadius C w (c / R ^ κ) b := by
  rcases ℓ.eq_zero_or_pos with rfl | hℓ
  · exact ⟨1, one_pos, 0, fun v hv => (Nat.not_prime_zero hv.prime).elim⟩
  have := C.isAlgebraic
  have hx (i) : C.x i ∈ IntermediateField.adjoin Qbar (Set.range C.x) :=
    IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  obtain ⟨L, n, e, hKL, hZL, he, hL⟩ := exists_spanning (.adjoin Qbar (Set.range C.x)) hZ
  choose A hA hD using fun i k => hL _ (C.D_mem (fun j => hKL (hx j)) i (he k))
  obtain ⟨κ, hκ⟩ := (eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun l =>
    eventually_growthLE C ℓ (hA i k l)).exists
  refine ⟨(2 ^ κ)⁻¹ / ℓ, by positivity, κ, fun v hv a R hR ha w hw b hb => ?_⟩
  obtain ⟨c, hc, rfl⟩ := hL b (hZL hb)
  rw [show (2 ^ κ)⁻¹ / ℓ / R ^ κ = ((2 * R) ^ κ)⁻¹ / ℓ by rw [mul_pow]; field_simp]
  refine hasRadius_of_system C hw.isNonarchimedean hv.prime
    (by simpa [hv.apply_eq] using GenericDisc.apply_algebraMap hw ℓ) (by positivity) hx (fun b hb i => ?_)
    e A hA (fun i k l => ?_) hD c hc <;> rw [inv_inv]
  · exact (deriv_le C hv hw i hb).trans (le_mul_of_one_le_right (w.nonneg _) (one_le_pow₀ (by linarith)))
  · exact hκ i k l v hv a _ (by linarith) (fun i => by linarith [ha i]) w hw

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
