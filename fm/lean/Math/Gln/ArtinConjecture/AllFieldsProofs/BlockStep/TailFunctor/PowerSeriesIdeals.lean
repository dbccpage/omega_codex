import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CoefficientDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.AdicTailFunctor

open ArtinAllFields.EF.BlockStep₂ MvPowerSeries

variable (𝔒 : Type) [CommRing 𝔒]

def J (a b : ℕ) : Ideal (DiscRing₂ 𝔒) := Ideal.span {DiscRing₂.s 𝔒 ^ a, DiscRing₂.γ 𝔒 ^ b}

variable {𝔒}

theorem s_def : DiscRing₂.s 𝔒 = X 0 := rfl
theorem γ_def : DiscRing₂.γ 𝔒 = X 1 := rfl

theorem coeff_X_pow_mul' (i : Fin 2) (k : ℕ) (x : DiscRing₂ 𝔒) (m : Fin 2 →₀ ℕ) :
    coeff m ((X i : DiscRing₂ 𝔒) ^ k * x) = if k ≤ m i then coeff (m - Finsupp.single i k) x else 0 := by
  rw [X_pow_eq, coeff_monomial_mul, one_mul]
  exact if_congr Finsupp.single_le_iff rfl rfl

theorem coeff_X_pow_mul_add (i : Fin 2) (k : ℕ) (x : DiscRing₂ 𝔒) (m : Fin 2 →₀ ℕ) :
    coeff (m + Finsupp.single i k) ((X i : DiscRing₂ 𝔒) ^ k * x) = coeff m x := by
  rw [coeff_X_pow_mul', if_pos (by simp), add_tsub_cancel_right]

@[simp] theorem sub_single_zero_apply_zero (m : Fin 2 →₀ ℕ) (k : ℕ) : ((m - Finsupp.single (0 : Fin 2) k : Fin 2 →₀ ℕ) 0) = m 0 - k := by
  simp [Finsupp.tsub_apply]
@[simp] theorem sub_single_zero_apply_one (m : Fin 2 →₀ ℕ) (k : ℕ) : ((m - Finsupp.single (0 : Fin 2) k : Fin 2 →₀ ℕ) 1) = m 1 := by
  simp [Finsupp.tsub_apply, Finsupp.single_apply]
@[simp] theorem sub_single_one_apply_zero (m : Fin 2 →₀ ℕ) (k : ℕ) : ((m - Finsupp.single (1 : Fin 2) k : Fin 2 →₀ ℕ) 0) = m 0 := by
  simp [Finsupp.tsub_apply, Finsupp.single_apply]
@[simp] theorem sub_single_one_apply_one (m : Fin 2 →₀ ℕ) (k : ℕ) : ((m - Finsupp.single (1 : Fin 2) k : Fin 2 →₀ ℕ) 1) = m 1 - k := by
  simp [Finsupp.tsub_apply]
@[simp] theorem add_single_zero_apply_zero (m : Fin 2 →₀ ℕ) (k : ℕ) : ((m + Finsupp.single (0 : Fin 2) k : Fin 2 →₀ ℕ) 0) = m 0 + k := by
  simp
@[simp] theorem add_single_zero_apply_one (m : Fin 2 →₀ ℕ) (k : ℕ) : ((m + Finsupp.single (0 : Fin 2) k : Fin 2 →₀ ℕ) 1) = m 1 := by
  simp [Finsupp.single_apply]
@[simp] theorem add_single_one_apply_zero (m : Fin 2 →₀ ℕ) (k : ℕ) : ((m + Finsupp.single (1 : Fin 2) k : Fin 2 →₀ ℕ) 0) = m 0 := by
  simp [Finsupp.single_apply]
@[simp] theorem add_single_one_apply_one (m : Fin 2 →₀ ℕ) (k : ℕ) : ((m + Finsupp.single (1 : Fin 2) k : Fin 2 →₀ ℕ) 1) = m 1 + k := by
  simp

theorem fin2_ext {m m' : Fin 2 →₀ ℕ} (h0 : m 0 = m' 0) (h1 : m 1 = m' 1) : m = m' := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem mem_J_iff {a b : ℕ} {x : DiscRing₂ 𝔒} :
    x ∈ J 𝔒 a b ↔ ∀ m : Fin 2 →₀ ℕ, m 0 < a → m 1 < b → coeff m x = 0 := by
  constructor
  · intro hx
    rw [J, Ideal.mem_span_pair] at hx
    obtain ⟨u, v, rfl⟩ := hx
    intro m ha hb
    rw [map_add, mul_comm u, mul_comm v, s_def, γ_def, coeff_X_pow_mul', coeff_X_pow_mul',
      if_neg (by omega), if_neg (by omega), add_zero]
  · intro h
    classical
    let y : DiscRing₂ 𝔒 := (fun m : Fin 2 →₀ ℕ => if m 0 < a then coeff m x else 0 : (Fin 2 →₀ ℕ) → 𝔒)
    have hy : ∀ m, coeff m y = if m 0 < a then coeff m x else 0 := fun m => rfl
    have h1 : (X 0 : DiscRing₂ 𝔒) ^ a ∣ x - y := by
      rw [X_pow_dvd_iff]; intro m hm; rw [map_sub, hy, if_pos hm, sub_self]
    have h2 : (X 1 : DiscRing₂ 𝔒) ^ b ∣ y := by
      rw [X_pow_dvd_iff]; intro m hm; rw [hy]; split_ifs with h0
      · exact h m h0 hm
      · rfl
    obtain ⟨u, hu⟩ := h1
    obtain ⟨v, hv⟩ := h2
    rw [J, Ideal.mem_span_pair]
    refine ⟨u, v, ?_⟩
    rw [s_def, γ_def, mul_comm u, mul_comm v, ← hu, ← hv]
    ring

theorem J_mono {a a' b b' : ℕ} (ha : a' ≤ a) (hb : b' ≤ b) : J 𝔒 a b ≤ J 𝔒 a' b' := by
  intro x hx
  rw [mem_J_iff] at hx ⊢
  intro m h1 h2
  exact hx m (by omega) (by omega)

theorem s_pow_mem (a b : ℕ) : DiscRing₂.s 𝔒 ^ a ∈ J 𝔒 a b := Ideal.subset_span (by simp)
theorem γ_pow_mem (a b : ℕ) : DiscRing₂.γ 𝔒 ^ b ∈ J 𝔒 a b := Ideal.subset_span (by simp)
theorem s_mem (b : ℕ) : DiscRing₂.s 𝔒 ∈ J 𝔒 1 b := by simpa using s_pow_mem (𝔒 := 𝔒) 1 b
theorem J_zero (a : ℕ) : J 𝔒 a 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one]; simpa using γ_pow_mem (𝔒 := 𝔒) a 0

theorem s_pow_mul_mem {a b k : ℕ} {x : DiscRing₂ 𝔒} (hx : x ∈ J 𝔒 a b) :
    DiscRing₂.s 𝔒 ^ k * x ∈ J 𝔒 (a + k) b := by
  rw [mem_J_iff] at hx ⊢
  intro m h1 h2
  rw [s_def, coeff_X_pow_mul']
  split_ifs with hk
  · exact hx _ (by simp; omega) (by simpa using h2)
  · rfl

theorem of_s_pow_mul_mem {a b k : ℕ} {x : DiscRing₂ 𝔒} (hx : DiscRing₂.s 𝔒 ^ k * x ∈ J 𝔒 (a + k) b) :
    x ∈ J 𝔒 a b := by
  rw [mem_J_iff] at hx ⊢
  intro m h1 h2
  have := hx (m + Finsupp.single 0 k) (by simp; omega) (by simpa using h2)
  rwa [s_def, coeff_X_pow_mul_add] at this

theorem γ_pow_mul_mem {a b k : ℕ} {x : DiscRing₂ 𝔒} (hx : x ∈ J 𝔒 a b) :
    DiscRing₂.γ 𝔒 ^ k * x ∈ J 𝔒 a (b + k) := by
  rw [mem_J_iff] at hx ⊢
  intro m h1 h2
  rw [γ_def, coeff_X_pow_mul']
  split_ifs with hk
  · exact hx _ (by simpa using h1) (by simp; omega)
  · rfl

theorem of_γ_pow_mul_mem {a b k : ℕ} {x : DiscRing₂ 𝔒} (hx : DiscRing₂.γ 𝔒 ^ k * x ∈ J 𝔒 a (b + k)) :
    x ∈ J 𝔒 a b := by
  rw [mem_J_iff] at hx ⊢
  intro m h1 h2
  have := hx (m + Finsupp.single 1 k) (by simpa using h1) (by simp; omega)
  rwa [γ_def, coeff_X_pow_mul_add] at this

theorem γ_mul_mem {a b : ℕ} {x : DiscRing₂ 𝔒} (hx : x ∈ J 𝔒 a b) : DiscRing₂.γ 𝔒 * x ∈ J 𝔒 a (b + 1) := by
  simpa using γ_pow_mul_mem (k := 1) hx

theorem of_γ_mul_mem {a b : ℕ} {x : DiscRing₂ 𝔒} (hx : DiscRing₂.γ 𝔒 * x ∈ J 𝔒 a (b + 1)) : x ∈ J 𝔒 a b :=
  of_γ_pow_mul_mem (k := 1) (by simpa using hx)

theorem of_C_mul_mem [IsDomain 𝔒] {a b : ℕ} {c : 𝔒} (hc : c ≠ 0) {x : DiscRing₂ 𝔒}
    (hx : MvPowerSeries.C c * x ∈ J 𝔒 a b) : x ∈ J 𝔒 a b := by
  rw [mem_J_iff] at hx ⊢
  intro m h1 h2
  have := hx m h1 h2
  rw [coeff_C_mul] at this
  exact (mul_eq_zero.1 this).resolve_left hc

theorem I_eq : DiscRing₂.I 𝔒 = J 𝔒 1 1 := by
  ext x
  rw [mem_J_iff, DiscRing₂.I, RingHom.mem_ker]
  constructor
  · intro h m h1 h2
    have : m = 0 := fin2_ext (by simp; omega) (by simp; omega)
    rw [this, coeff_zero_eq_constantCoeff]
    exact h
  · intro h
    have := h 0 (by simp) (by simp)
    rwa [coeff_zero_eq_constantCoeff] at this

theorem J_eq_sup (a b : ℕ) : J 𝔒 a b = Ideal.span {DiscRing₂.s 𝔒 ^ a} ⊔ Ideal.span {DiscRing₂.γ 𝔒 ^ b} := by
  rw [J, Ideal.span_insert]

theorem I_pow_le (a b : ℕ) : DiscRing₂.I 𝔒 ^ (a + b) ≤ J 𝔒 a b := by
  rw [I_eq, J_eq_sup, J_eq_sup, pow_one, pow_one]
  refine Ideal.sup_pow_add_le_pow_sup_pow.trans ?_
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow]

def T (a : ℕ) (x : DiscRing₂ 𝔒) : DiscRing₂ 𝔒 :=
  (fun m : Fin 2 →₀ ℕ => if m 0 < a then coeff m x else 0 : (Fin 2 →₀ ℕ) → 𝔒)

theorem coeff_T (a : ℕ) (x : DiscRing₂ 𝔒) (m : Fin 2 →₀ ℕ) :
    coeff m (T a x) = if m 0 < a then coeff m x else 0 := rfl

def Γ (x : DiscRing₂ 𝔒) : DiscRing₂ 𝔒 :=
  (fun m : Fin 2 →₀ ℕ => coeff (m + Finsupp.single 1 1) x : (Fin 2 →₀ ℕ) → 𝔒)

theorem coeff_Γ (x : DiscRing₂ 𝔒) (m : Fin 2 →₀ ℕ) : coeff m (Γ x) = coeff (m + Finsupp.single 1 1) x := rfl

theorem T_add (a : ℕ) (x y : DiscRing₂ 𝔒) : T a (x + y) = T a x + T a y := by
  ext m; simp only [coeff_T, map_add]; split_ifs <;> simp

theorem T_C_mul (a : ℕ) (c : 𝔒) (x : DiscRing₂ 𝔒) : T a (MvPowerSeries.C c * x) = MvPowerSeries.C c * T a x := by
  ext m; simp only [coeff_T, coeff_C_mul]; split_ifs <;> simp

theorem Γ_add (x y : DiscRing₂ 𝔒) : Γ (x + y) = Γ x + Γ y := by
  ext m; simp only [coeff_Γ, map_add]

theorem Γ_C_mul (c : 𝔒) (x : DiscRing₂ 𝔒) : Γ (MvPowerSeries.C c * x) = MvPowerSeries.C c * Γ x := by
  ext m; simp only [coeff_Γ, coeff_C_mul]

theorem T_mem {a b : ℕ} {x : DiscRing₂ 𝔒} (hx : x ∈ J 𝔒 a b) : T a x ∈ J 𝔒 (a + 1) b := by
  rw [mem_J_iff] at hx ⊢
  intro m h1 h2
  rw [coeff_T]
  split_ifs with h
  · exact hx m h h2
  · rfl

theorem T_sub_mem (a b : ℕ) (x : DiscRing₂ 𝔒) : T a x - x ∈ J 𝔒 a b := by
  rw [mem_J_iff]
  intro m h1 _
  rw [map_sub, coeff_T, if_pos h1, sub_self]

theorem T_s_pow (a k : ℕ) (x : DiscRing₂ 𝔒) : T (a + k) (DiscRing₂.s 𝔒 ^ k * x) = DiscRing₂.s 𝔒 ^ k * T a x := by
  ext m
  rw [coeff_T, s_def, coeff_X_pow_mul', coeff_X_pow_mul', coeff_T, sub_single_zero_apply_zero]
  split_ifs <;> first | rfl | omega

theorem T_γ (a : ℕ) (x : DiscRing₂ 𝔒) : T a (DiscRing₂.γ 𝔒 * x) = DiscRing₂.γ 𝔒 * T a x := by
  rw [← pow_one (DiscRing₂.γ 𝔒)]
  ext m
  rw [coeff_T, γ_def, coeff_X_pow_mul', coeff_X_pow_mul', coeff_T, sub_single_one_apply_zero]
  split_ifs <;> first | rfl | omega

theorem Γ_mem {a b : ℕ} {x : DiscRing₂ 𝔒} (hx : x ∈ J 𝔒 a (b + 1)) : Γ x ∈ J 𝔒 a b := by
  rw [mem_J_iff] at hx ⊢
  intro m h1 h2
  rw [coeff_Γ]
  exact hx _ (by simpa using h1) (by simp; omega)

theorem Γ_γ (x : DiscRing₂ 𝔒) : Γ (DiscRing₂.γ 𝔒 * x) = x := by
  ext m
  rw [coeff_Γ, ← pow_one (DiscRing₂.γ 𝔒), γ_def, coeff_X_pow_mul_add]

theorem Γ_s_pow (k : ℕ) (x : DiscRing₂ 𝔒) : Γ (DiscRing₂.s 𝔒 ^ k * x) = DiscRing₂.s 𝔒 ^ k * Γ x := by
  ext m
  rw [coeff_Γ, s_def, coeff_X_pow_mul', coeff_X_pow_mul', coeff_Γ, add_single_one_apply_zero]
  have e : m + Finsupp.single 1 1 - Finsupp.single 0 k = m - Finsupp.single 0 k + Finsupp.single 1 1 :=
    fin2_ext (by simp [Finsupp.tsub_apply, Finsupp.single_apply])
      (by simp [Finsupp.tsub_apply, Finsupp.single_apply])
  rw [e]

theorem T_Γ (a : ℕ) (x : DiscRing₂ 𝔒) : T a (Γ x) = Γ (T a x) := by
  ext m
  rw [coeff_T, coeff_Γ, coeff_Γ, coeff_T, add_single_one_apply_zero]

end ArtinAllFieldsProofs.AdicTailFunctor
