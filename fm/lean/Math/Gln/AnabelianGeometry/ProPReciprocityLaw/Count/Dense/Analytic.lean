import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Logarithm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Dense
open Filter Matrix

variable {l r : ℕ} {K Γ : Type} [NormedField K] [Group Γ] [Fact l.Prime] [Algebra ℤ_[l] K]

def IsStable (P : Submodule ℤ_[l] (Γ → K)) : Prop :=
  P.FG ∧ ∀ γ, ∀ f ∈ P, ∃ f' ∈ P, ∀ x, f (x * γ) = f x + l * f' x

lemma IsStable.sup {P Q : Submodule ℤ_[l] (Γ → K)} (hP : IsStable P) (hQ : IsStable Q) :
    IsStable (P ⊔ Q) := by
  refine ⟨hP.1.sup hQ.1, fun γ f hf => ?_⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨p', hp', ep⟩ := hP.2 γ p hp
  obtain ⟨q', hq', eq⟩ := hQ.2 γ q hq
  exact ⟨p' + q', Submodule.add_mem_sup hp' hq', fun x => by simp only [Pi.add_apply, ep, eq]; ring⟩

lemma IsStable.mul {P Q : Submodule ℤ_[l] (Γ → K)} (hP : IsStable P) (hQ : IsStable Q) :
    IsStable (P * Q) := by
  refine ⟨hP.1.mul hQ.1, fun γ f hf => Submodule.mul_induction_on hf (fun p hp q hq => ?_) ?_⟩
  · obtain ⟨p', hp', ep⟩ := hP.2 γ p hp
    obtain ⟨q', hq', eq⟩ := hQ.2 γ q hq
    exact ⟨p' * q + (p + l • p') * q', add_mem (Submodule.mul_mem_mul hp' hq)
      (Submodule.mul_mem_mul (add_mem hp (nsmul_mem hp' l)) hq'), fun x => by simp [ep, eq]; ring⟩
  · rintro p q ⟨p', hp', ep⟩ ⟨q', hq', eq⟩
    exact ⟨p' + q', add_mem hp' hq', fun x => by simp only [Pi.add_apply, ep, eq]; ring⟩

variable (l K Γ) in
def analytic : Subalgebra K (Γ → K) where
  carrier := {f | ∃ P : Submodule ℤ_[l] (Γ → K), IsStable P ∧ f ∈ P}
  add_mem' := fun ⟨_, hP, hp⟩ ⟨_, hQ, hq⟩ => ⟨_, hP.sup hQ, Submodule.add_mem_sup hp hq⟩
  mul_mem' := fun ⟨_, hP, hp⟩ ⟨_, hQ, hq⟩ => ⟨_, hP.mul hQ, Submodule.mul_mem_mul hp hq⟩
  algebraMap_mem' c := ⟨_, ⟨Submodule.fg_span_singleton (algebraMap K (Γ → K) c), fun γ f hf => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    exact ⟨0, zero_mem _, by simp⟩⟩, Submodule.mem_span_singleton_self _⟩

lemma IsCongruence.mem_analytic {ρ : Γ →* Mat r K} (h : IsCongruence l ρ) (a b : Fin r) :
    (fun x => ρ x a b) ∈ analytic l K Γ := by
  obtain ⟨O, hO, hρ⟩ := h.exists_order
  let φ : O →ₗ[ℤ_[l]] Γ → K := LinearMap.pi fun x =>
    entryLinearMap ℤ_[l] K a b ∘ₗ LinearMap.mulLeft ℤ_[l] (ρ x) ∘ₗ O.val.toLinearMap
  have hφ (T x) : φ T x = (ρ x * T.val) a b := rfl
  refine ⟨LinearMap.range φ, ⟨Submodule.fg_range φ, ?_⟩, 1, funext fun x => by simp [hφ]⟩
  rintro γ _ ⟨T, rfl⟩
  obtain ⟨S, hS⟩ := hρ γ
  refine ⟨_, ⟨S * T, rfl⟩, fun x => ?_⟩
  rw [← map_natCast (algebraMap ℤ_[l] K), ← Algebra.smul_def]
  simp [hφ, hS, mul_add, add_mul, mul_assoc]

variable [NormSMulClass ℤ_[l] K]

variable (K) in
lemma exists_formula (hl : l ≠ 2) (M : Type) [AddCommGroup M] [Module ℤ_[l] M] [Module.Finite ℤ_[l] M] :
    ∃ d : ℕ, ∀ S U : Module.End ℤ_[l] M, 1 + (l : ℤ_[l]) • S = U → ∃ c : Fin (d + 1) → K,
      (∀ k, ‖c k‖ ≤ (l : ℝ) ^ d) ∧ ∀ (φ : M →ₗ[ℤ_[l]] K) (f : M),
        HasSlope l (fun n => φ ((U ^ n) f)) (∑ k, c k * φ ((U ^ k.val) f)) := by
  have h0 : (l : K) ≠ 0 := prime_ne_zero
  obtain ⟨d, hd⟩ := exists_degree_bound l (Module.End ℤ_[l] M)
  refine ⟨d, fun S U hU => ?_⟩
  obtain ⟨T, hT, -, hφ⟩ := exists_logarithm K hl S
  have hmem : (l : ℤ_[l]) ^ d • T ∈ Algebra.adjoin ℤ_[l] {U} := by
    obtain ⟨c, rfl⟩ := hd S T hT
    rw [Finset.smul_sum]
    refine sum_mem fun k _ => ?_
    rw [smul_comm, ← pow_sub_mul_pow _ k.is_le, mul_smul, ← smul_pow, eq_sub_of_add_eq' hU]
    exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _
      (pow_mem (sub_mem (Algebra.self_mem_adjoin_singleton _ _) (one_mem _)) _) _) _
  obtain ⟨c, hc⟩ := hd U _ hmem
  refine ⟨fun k => algebraMap ℤ_[l] K (l * c k) / l ^ d, fun k => norm_div_prime_pow_le _ le_rfl,
    fun φ f => ?_⟩
  have h1 := congrArg (fun T => φ (T f)) hc
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum] at h1
  simp only [Algebra.smul_def, map_pow, map_natCast] at h1
  have h2 : HasSlope l (fun n => φ ((U ^ n) f)) (l * φ (T f)) := hU ▸ hφ (φ ∘ₗ LinearMap.applyₗ f)
  convert h2 using 1
  simp only [map_mul, map_natCast, div_mul_eq_mul_div, mul_assoc]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← h1]
  field_simp

lemma IsStable.exists_formula (hl : l ≠ 2) {P : Submodule ℤ_[l] (Γ → K)} (hP : IsStable P) :
    ∃ d : ℕ, ∀ γ, ∃ c : Fin (d + 1) → K, (∀ k, ‖c k‖ ≤ (l : ℝ) ^ d) ∧
      ∀ f ∈ P, ∀ x, HasSlope l (fun n => f (x * γ ^ n)) (∑ k, c k * f (x * γ ^ k.val)) := by
  have : Module.Finite ℤ_[l] P := .of_fg hP.1
  have h0 : (l : K) ≠ 0 := prime_ne_zero
  obtain ⟨d, hd⟩ := Dense.exists_formula K hl P
  refine ⟨d, fun γ => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Module.End ℤ_[l] P, ∀ f x,
      (S f).val x = (l : K)⁻¹ * (f.val (x * γ) - f.val x) :=
    ⟨LinearMap.restrict ((l : K)⁻¹ • (LinearMap.funLeft ℤ_[l] K (· * γ) - .id)) fun f hf => by
      obtain ⟨f', hf', e⟩ := hP.2 γ f hf
      convert hf'
      ext x
      simp [e, h0], fun _ _ => rfl⟩
  generalize hU : 1 + (l : ℤ_[l]) • S = U
  have hpow (n : ℕ) (f : P) (x : Γ) : ((U ^ n) f).val x = f.val (x * γ ^ n) := by
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, ih, ← hU]
      change f.val _ + (l : ℤ_[l]) • (S f).val _ = _
      simp [Algebra.smul_def, hS, h0, pow_succ, mul_assoc]
  obtain ⟨c, hc, h⟩ := hd S U hU
  exact ⟨c, hc, fun f hf x => by simpa [hpow] using h (LinearMap.proj x ∘ₗ P.subtype) ⟨f, hf⟩⟩

theorem eventually_norm_slope_le [IsUltrametricDist K] (hl : l ≠ 2) {t : Set (Γ → K)} (ht : t.Finite)
    (h : t ⊆ analytic l K Γ) : ∀ᶠ C in atTop, ∀ f ∈ Submodule.span K t, ∀ x γ a,
      HasSlope l (fun n => f (x * γ ^ n)) a → ∃ n : ℕ, ‖a‖ ≤ C * ‖f (x * γ ^ n)‖ := by
  obtain ⟨P, hP, htP⟩ : ∃ P : Submodule ℤ_[l] (Γ → K), IsStable P ∧ t ⊆ P := by
    induction t, ht using Set.Finite.induction_on with
    | empty => exact ⟨⊥, ⟨Submodule.fg_bot, by simp⟩, by simp⟩
    | insert _ _ ih =>
      obtain ⟨⟨P, hP, hp⟩, h⟩ := Set.insert_subset_iff.1 h
      obtain ⟨Q, hQ, hq⟩ := ih h
      exact ⟨_, hP.sup hQ, Set.insert_subset (Submodule.mem_sup_left hp)
        fun _ hf => Submodule.mem_sup_right (hq hf)⟩
  obtain ⟨d, hd⟩ := hP.exists_formula hl
  filter_upwards [eventually_ge_atTop ((l : ℝ) ^ d)] with C hC f hf x γ a ha
  obtain ⟨c, hc, hslope⟩ := hd γ
  have : HasSlope l (fun n => f (x * γ ^ n)) (∑ k, c k * f (x * γ ^ k.val)) := by
    clear ha
    induction hf using Submodule.span_induction with
    | mem f hf => exact hslope f (htP hf) x
    | zero => simpa using hasSlope_const (0 : K)
    | add f f' _ _ h h' => simpa [mul_add, Finset.sum_add_distrib] using h.add h'
    | smul z f _ h => simpa [Finset.mul_sum, mul_left_comm] using h.const_mul z
  obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le .univ fun k => c k * f (x * γ ^ k.val)
  exact ⟨k, by grw [ha.unique this, hk, norm_mul, hc, hC]⟩

end MainClauses.AnabelianReciprocity.ProP.Count.Dense
