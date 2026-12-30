import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecompositionStatement

namespace AbsoluteGrothendieck

section
variable {p m : ℕ} {u : ℤ} {S : Type} [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  {A : Subring S} {ζ : ℕ → Sˣ} {γ : S ≃+* S} {r ρ C₂ : ℝ}

theorem tateDecompositionHyp_norm_one_le (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) : ‖(1 : S)‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := h.2.2.2.1 0
  calc ‖(1 : S)‖ = ‖(ζ 0 : S) * (((ζ 0)⁻¹ : Sˣ) : S)‖ := by rw [Units.mul_inv]
    _ ≤ ‖(ζ 0 : S)‖ * ‖(((ζ 0)⁻¹ : Sˣ) : S)‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem tateDecompositionHyp_norm_units_pow_le (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (x : Sˣ)
    (hx : ‖(x : S)‖ ≤ 1) (n : ℕ) : ‖((x ^ n : Sˣ) : S)‖ ≤ 1 := by
  rw [Units.val_pow_eq_pow_val]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]; exact tateDecompositionHyp_norm_one_le h
  · exact (norm_pow_le' _ hn).trans (pow_le_one₀ (norm_nonneg _) hx)

theorem tateDecompositionHyp_norm_units_zpow_le (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (x : Sˣ)
    (hx : ‖(x : S)‖ ≤ 1) (hx' : ‖((x⁻¹ : Sˣ) : S)‖ ≤ 1) (z : ℤ) : ‖((x ^ z : Sˣ) : S)‖ ≤ 1 := by
  rcases z with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact tateDecompositionHyp_norm_units_pow_le h x hx n
  · rw [zpow_negSucc, ← inv_pow]; exact tateDecompositionHyp_norm_units_pow_le h _ hx' _

theorem units_zpow_mem_of_mem_of_inv_mem (x : Sˣ) (hx : (x : S) ∈ A) (hx' : ((x⁻¹ : Sˣ) : S) ∈ A) (z : ℤ) :
    ((x ^ z : Sˣ) : S) ∈ A := by
  rcases z with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]; exact A.pow_mem hx n
  · rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]; exact A.pow_mem hx' _

theorem compatible_root_add_pow_pow (hζ : ∀ n, ζ (n + 1) ^ p = ζ n) (a b : ℕ) :
    ζ (a + b) ^ (p ^ b) = ζ a := by
  induction b with
  | zero => simp
  | succ b ih => rw [← add_assoc, pow_succ', pow_mul, hζ, ih]

theorem zpow_eq_zpow_emod_mul_zpow_ediv {G : Type} [Group G] (x : G) (N P : ℤ) :
    x ^ N = x ^ (N % P) * (x ^ P) ^ (N / P) := by
  rw [← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]

theorem tateIndexUnit_eq_zpow (t : tateIndex p) :
    (tateIndexUnit p m ζ t : S) = ((ζ (m + t.1) ^ ((t.2.1 : ℕ) : ℤ) : Sˣ) : S) := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val]; rfl

theorem eq_zero_of_hasSum_tateIndexUnit_mul_zero (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) :
    ∀ a : tateIndex p → S, (∀ t, a t ∈ A) →
      HasSum (fun t => tateIndexUnit p m ζ t * a t) 0 → ∀ t, a t = 0 := h.2.2.2.2.2.2.2.2.1

theorem tateDecompositionHyp_norm_map (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) : ∀ x, ‖γ x‖ = ‖x‖ := h.2.2.2.2.2.2.2.2.2.1

theorem gamma_mem_subring_of_tateDecompositionHyp (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) : ∀ a ∈ A, γ a ∈ A := h.2.2.2.2.2.2.2.2.2.2.1

theorem gamma_zeta_eq_zpow_of_tateDecompositionHyp (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) :
    ∀ n, γ (ζ n : S) = ((ζ n ^ (1 + (p : ℤ) ^ m * u) : Sˣ) : S) := h.2.2.2.2.2.2.2.2.2.2.2.1

theorem E_mul_norm (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂)
    (t : tateIndex p) (x : S) : ‖tateIndexUnit p m ζ t * x‖ = ‖x‖ := by
  obtain ⟨h1, h2⟩ := h.2.2.2.1 (m + t.1)
  have hE : (tateIndexUnit p m ζ t : S) = ((ζ (m + t.1) ^ (t.2.1 : ℕ) : Sˣ) : S) := by
    rw [Units.val_pow_eq_pow_val]; rfl
  have hw : ‖((ζ (m + t.1) ^ (t.2.1 : ℕ) : Sˣ) : S)‖ ≤ 1 := tateDecompositionHyp_norm_units_pow_le h _ h1 _
  have hw' : ‖(((ζ (m + t.1) ^ (t.2.1 : ℕ))⁻¹ : Sˣ) : S)‖ ≤ 1 := by
    rw [← inv_pow]; exact tateDecompositionHyp_norm_units_pow_le h _ h2 _
  rw [hE]
  apply le_antisymm
  · calc _ ≤ _ := norm_mul_le _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  · calc ‖x‖ = ‖(((ζ (m + t.1) ^ (t.2.1 : ℕ))⁻¹ : Sˣ) : S) *
          (((ζ (m + t.1) ^ (t.2.1 : ℕ) : Sˣ) : S) * x)‖ := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ ≤ _ := norm_mul_le _ _
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hw' (norm_nonneg _)
      _ = _ := one_mul _

noncomputable def tateComponents (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (x : S) :
    tateIndex p → S :=
  Classical.choose (h.2.2.2.2.2.2.2.1 x)

theorem tateComponents_mem (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (x : S)
    (t : tateIndex p) : tateComponents h x t ∈ A :=
  (Classical.choose_spec (h.2.2.2.2.2.2.2.1 x)).1 t

theorem tateComponents_hasSum (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (x : S) :
    HasSum (fun t => tateIndexUnit p m ζ t * tateComponents h x t) x :=
  (Classical.choose_spec (h.2.2.2.2.2.2.2.1 x)).2.1

theorem tateComponents_le (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (x : S)
    (t : tateIndex p) : ‖tateComponents h x t‖ ≤ C₂ * ‖x‖ :=
  (Classical.choose_spec (h.2.2.2.2.2.2.2.1 x)).2.2 t

theorem tateComponents_unique (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) {x : S}
    {a : tateIndex p → S} (ha : ∀ t, a t ∈ A)
    (hs : HasSum (fun t => tateIndexUnit p m ζ t * a t) x) : a = tateComponents h x := by
  have hs' : HasSum (fun t => tateIndexUnit p m ζ t * (a t - tateComponents h x t)) 0 := by
    have := hs.sub (tateComponents_hasSum h x)
    rw [sub_self] at this
    simp only [mul_sub]
    exact this
  have hd := eq_zero_of_hasSum_tateIndexUnit_mul_zero h (fun t => a t - tateComponents h x t)
    (fun t => A.sub_mem (ha t) (tateComponents_mem h x t)) hs'
  funext t
  exact sub_eq_zero.mp (hd t)

theorem tateComponents_add (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (x y : S) :
    tateComponents h (x + y) = tateComponents h x + tateComponents h y := by
  refine (tateComponents_unique h (a := tateComponents h x + tateComponents h y)
    (fun t => A.add_mem (tateComponents_mem h x t) (tateComponents_mem h y t)) ?_).symm
  convert (tateComponents_hasSum h x).add (tateComponents_hasSum h y) using 1
  funext t
  rw [Pi.add_apply, mul_add]

theorem tateComponents_zero (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) :
    tateComponents h 0 = 0 := by
  refine (tateComponents_unique h (a := 0) (fun _ => A.zero_mem) ?_).symm
  convert (hasSum_zero : HasSum (fun _ : tateIndex p => (0 : S)) 0) using 1
  funext t
  rw [Pi.zero_apply, mul_zero]

noncomputable def tateComponentHom (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂)
    (t : tateIndex p) : S →+ S where
  toFun x := tateComponents h x t
  map_zero' := by rw [tateComponents_zero h]; rfl
  map_add' x y := by rw [tateComponents_add h]; rfl

theorem tateComponents_hasSum_map (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) {ι : Type}
    {f : ι → S} {x : S} (hf : HasSum f x) (t : tateIndex p) :
    HasSum (fun i => tateComponents h (f i) t) (tateComponents h x t) := by
  have hc : Continuous (tateComponentHom h t) :=
    AddMonoidHomClass.continuous_of_bound _ |C₂| (fun x =>
      (tateComponents_le h x t).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
  exact hf.map (tateComponentHom h t) hc

theorem tateComponents_E_mul (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂)
    (t : tateIndex p) {a : S} (ha : a ∈ A) :
    tateComponents h (tateIndexUnit p m ζ t * a) t = a ∧
      ∀ s, s ≠ t → tateComponents h (tateIndexUnit p m ζ t * a) s = 0 := by
  classical
  have key := tateComponents_unique h (a := fun s => if s = t then a else 0)
    (x := tateIndexUnit p m ζ t * a)
    (fun s => by split_ifs; exacts [ha, A.zero_mem])
    (by
      convert hasSum_ite_eq t (tateIndexUnit p m ζ t * a) using 1
      funext s
      split_ifs with hs
      · rw [hs]
      · rw [mul_zero])
  refine ⟨?_, fun s hs => ?_⟩
  · rw [← key]; simp
  · rw [← key]; simp [hs]

theorem inX_iff (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (x : S) :
    hasZeroTateComponent p m A ζ x ↔ tateComponents h x (tateIndexZero p) = 0 := by
  constructor
  · rintro ⟨a, ha, hs, h0⟩
    rw [← tateComponents_unique h ha hs]; exact h0
  · intro h0
    exact ⟨tateComponents h x, tateComponents_mem h x, tateComponents_hasSum h x, h0⟩

theorem tateComponents_map (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (δ : S →+* S)
    (hδc : Continuous δ) (hA : ∀ a ∈ A, δ a ∈ A)
    (τ : tateIndex p ≃ tateIndex p) (d : tateIndex p → S) (hd : ∀ s, d s ∈ A)
    (hE : ∀ s, δ (tateIndexUnit p m ζ s) = tateIndexUnit p m ζ (τ s) * d s) (x : S)
    (s : tateIndex p) :
    tateComponents h (δ x) (τ s) = d s * δ (tateComponents h x s) := by
  have hs1 := (tateComponents_hasSum h x).map δ hδc
  have hs2 : HasSum (fun s => tateIndexUnit p m ζ s *
      (d (τ.symm s) * δ (tateComponents h x (τ.symm s)))) (δ x) := by
    rw [← τ.hasSum_iff]
    convert hs1 using 1
    funext s
    simp only [Function.comp_apply, Equiv.symm_apply_apply, map_mul, hE, mul_assoc]
  have key := tateComponents_unique h
    (fun s => A.mul_mem (hd _) (hA _ (tateComponents_mem h x _))) hs2
  rw [← key]
  simp only [Equiv.symm_apply_apply]

theorem toNat_mul_emod_pow_lt_and_not_dvd {q : ℕ} (hp : q.Prime) {χ : ℤ} (hc : IsCoprime (q : ℤ) χ) (j k : ℕ)
    (hk : k < q ^ j ∧ (0 < j → ¬ q ∣ k)) :
    ((χ * k) % (q : ℤ) ^ j).toNat < q ^ j ∧ (0 < j → ¬ q ∣ ((χ * k) % (q : ℤ) ^ j).toNat) := by
  have hpj : (0 : ℤ) < (q : ℤ) ^ j := pow_pos (by exact_mod_cast hp.pos) j
  have h0 := Int.emod_nonneg (χ * k) hpj.ne'
  have h1 := Int.emod_lt_of_pos (χ * k) hpj
  have he : ((((χ * k) % (q : ℤ) ^ j).toNat : ℕ) : ℤ) = (χ * k) % (q : ℤ) ^ j :=
    Int.toNat_of_nonneg h0
  refine ⟨?_, fun hj hdvd => ?_⟩
  · rw [← he] at h1; exact_mod_cast h1
  · have h2 : (q : ℤ) ∣ (((χ * k) % (q : ℤ) ^ j).toNat : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    rw [he] at h2
    have h3 : (q : ℤ) ∣ χ * k := by
      rw [← Int.emod_add_mul_ediv (χ * k) ((q : ℤ) ^ j)]
      exact dvd_add h2 (dvd_mul_of_dvd_left (dvd_pow_self _ hj.ne') _)
    have hpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd h3 with h4 | h4
    · exact hpZ.not_isUnit (hc.isUnit_of_dvd' dvd_rfl h4)
    · exact hk.2 hj (Int.natCast_dvd_natCast.mp h4)

theorem eq_of_toNat_mul_emod_pow_eq {q : ℕ} (hp : q.Prime) {χ : ℤ} (hc : IsCoprime (q : ℤ) χ) (j k₁ k₂ : ℕ)
    (h₁ : k₁ < q ^ j) (h₂ : k₂ < q ^ j)
    (he : ((χ * k₁) % (q : ℤ) ^ j).toNat = ((χ * k₂) % (q : ℤ) ^ j).toNat) : k₁ = k₂ := by
  have hpj : (0 : ℤ) < (q : ℤ) ^ j := pow_pos (by exact_mod_cast hp.pos) j
  have e1 := Int.toNat_of_nonneg (Int.emod_nonneg (χ * k₁) hpj.ne')
  have e2 := Int.toNat_of_nonneg (Int.emod_nonneg (χ * k₂) hpj.ne')
  have hmod : χ * k₁ ≡ χ * k₂ [ZMOD (q : ℤ) ^ j] := by
    unfold Int.ModEq; rw [← e1, ← e2, he]
  have hdvd : (q : ℤ) ^ j ∣ χ * ((k₂ : ℤ) - k₁) := by rw [mul_sub]; exact Int.ModEq.dvd hmod
  have hd2 : (q : ℤ) ^ j ∣ ((k₂ : ℤ) - k₁) := hc.pow_left.dvd_of_dvd_mul_left hdvd
  have hk : (k₁ : ℤ) ≡ k₂ [ZMOD (q : ℤ) ^ j] := Int.modEq_iff_dvd.mpr hd2
  unfold Int.ModEq at hk
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h₁),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h₂)] at hk
  exact_mod_cast hk

theorem exists_one_add_pow_eq_add_sq_mul (x : ℤ) (n : ℕ) : ∃ Q : ℤ, (1 + x) ^ n = 1 + n * x + x ^ 2 * Q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    exact ⟨n + Q * (1 + x), by rw [pow_succ, hQ]; push_cast; ring⟩

theorem one_add_pow_mul_pow_lifting_exponent {q a : ℕ} (ha : 2 ≤ a) (w : ℤ) (hw : ¬ (q : ℤ) ∣ w) (i : ℕ) :
    ∃ w' : ℤ, ¬ (q : ℤ) ∣ w' ∧ (1 + (q : ℤ) ^ a * w) ^ (q ^ i) = 1 + (q : ℤ) ^ (a + i) * w' := by
  induction i with
  | zero => exact ⟨w, hw, by simp⟩
  | succ i ih =>
    obtain ⟨w₁, hw₁, he⟩ := ih
    obtain ⟨Q, hQ⟩ := exists_one_add_pow_eq_add_sq_mul ((q : ℤ) ^ (a + i) * w₁) q
    obtain ⟨b, hb⟩ : ∃ b, a + i = b + 2 := ⟨a + i - 2, by omega⟩
    refine ⟨w₁ + (q : ℤ) * ((q : ℤ) ^ b * w₁ ^ 2 * Q), fun hd => hw₁ ?_, ?_⟩
    · have := dvd_sub hd (dvd_mul_right (q : ℤ) ((q : ℤ) ^ b * w₁ ^ 2 * Q))
      simpa using this
    · rw [pow_succ, pow_mul, he, hQ, show a + (i + 1) = b + 3 by omega, hb]
      ring

theorem gamma_zpow (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (n : ℕ) (z : ℤ) :
    γ ((ζ n ^ z : Sˣ) : S) = ((ζ n ^ ((1 + (p : ℤ) ^ m * u) * z) : Sˣ) : S) := by
  have hU : Units.map (γ : S →+* S).toMonoidHom (ζ n) = ζ n ^ (1 + (p : ℤ) ^ m * u) :=
    Units.ext (by rw [Units.coe_map]; exact gamma_zeta_eq_zpow_of_tateDecompositionHyp h n)
  rw [zpow_mul, ← hU, ← map_zpow, Units.coe_map]
  rfl

theorem iter_zpow (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (n N : ℕ) (z : ℤ) :
    (⇑γ)^[n] ((ζ N ^ z : Sˣ) : S) = ((ζ N ^ ((1 + (p : ℤ) ^ m * u) ^ n * z) : Sˣ) : S) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, gamma_zpow h, ← mul_assoc, ← pow_succ']

theorem tateDecompositionHyp_iterate_mem (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (n : ℕ) (a : S)
    (ha : a ∈ A) : (⇑γ)^[n] a ∈ A := by
  induction n with
  | zero => simpa using ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact gamma_mem_subring_of_tateDecompositionHyp h _ ih

theorem gamma_cont (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) : Continuous γ :=
  AddMonoidHomClass.continuous_of_bound γ 1 (fun x => by rw [tateDecompositionHyp_norm_map h, one_mul])

theorem gamma_comp [Fact p.Prime] (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) :
    ∃ σ : tateIndex p ≃ tateIndex p, ∃ c : tateIndex p → S,
      (∀ t, (σ t).1 = t.1) ∧ (∀ t, c t ∈ A ∧ ‖c t‖ ≤ 1) ∧
      (∀ t, γ (tateIndexUnit p m ζ t) = tateIndexUnit p m ζ (σ t) * c t) ∧
      ∀ x t, tateComponents h (γ x) (σ t) = c t * γ (tateComponents h x t) := by
  classical
  have hp : p.Prime := Fact.out
  have hm : 2 ≤ m := h.1
  have hc : IsCoprime (p : ℤ) (1 + (p : ℤ) ^ m * u) :=
    ⟨-((p : ℤ) ^ (m - 1) * u), 1, by rw [← pow_sub_one_mul (by omega : m ≠ 0) (p : ℤ)]; ring⟩
  let g : ∀ j : ℕ, {k : ℕ // k < p ^ j ∧ (0 < j → ¬ p ∣ k)} →
      {k : ℕ // k < p ^ j ∧ (0 < j → ¬ p ∣ k)} :=
    fun j k => ⟨(((1 + (p : ℤ) ^ m * u) * k.1) % (p : ℤ) ^ j).toNat,
      toNat_mul_emod_pow_lt_and_not_dvd hp hc j k.1 k.2⟩
  have hg : ∀ j, Function.Injective (g j) := fun j k₁ k₂ he =>
    Subtype.ext (eq_of_toNat_mul_emod_pow_eq hp hc j k₁.1 k₂.1 k₁.2.1 k₂.2.1 (congrArg Subtype.val he))
  have hfin : ∀ j : ℕ, Finite {k : ℕ // k < p ^ j ∧ (0 < j → ¬ p ∣ k)} := fun j =>
    Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : Fin (p ^ j)))
      (fun a b hab => Subtype.ext (congrArg Fin.val hab))
  let σ : tateIndex p ≃ tateIndex p :=
    Equiv.sigmaCongrRight (fun j => haveI := hfin j; Equiv.ofBijective (g j) (hg j).bijective_of_finite)
  let c : tateIndex p → S := fun t =>
    ((ζ m ^ (((1 + (p : ℤ) ^ m * u) * (t.2.1 : ℕ)) / (p : ℤ) ^ t.1) : Sˣ) : S)
  have hcA : ∀ t, c t ∈ A ∧ ‖c t‖ ≤ 1 := fun t =>
    ⟨units_zpow_mem_of_mem_of_inv_mem _ h.2.2.2.2.1 h.2.2.2.2.2.1 _,
      tateDecompositionHyp_norm_units_zpow_le h _ (h.2.2.2.1 m).1 (h.2.2.2.1 m).2 _⟩
  have hE : ∀ t, γ (tateIndexUnit p m ζ t) = tateIndexUnit p m ζ (σ t) * c t := by
    intro t
    have hpj : (0 : ℤ) < (p : ℤ) ^ t.1 := pow_pos (by exact_mod_cast hp.pos) _
    have hz : ζ (m + t.1) ^ ((p : ℤ) ^ t.1) = ζ m := by
      rw [show (p : ℤ) ^ t.1 = ((p ^ t.1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
        compatible_root_add_pow_pow h.2.2.1]
    rw [tateIndexUnit_eq_zpow, tateIndexUnit_eq_zpow, gamma_zpow h, ← Units.val_mul,
      zpow_eq_zpow_emod_mul_zpow_ediv (ζ (m + t.1)) _ ((p : ℤ) ^ t.1), hz]
    have hσk : (((σ t).2.1 : ℕ) : ℤ) = ((1 + (p : ℤ) ^ m * u) * (t.2.1 : ℕ)) % (p : ℤ) ^ t.1 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpj.ne')
    have hσt : (σ t).1 = t.1 := rfl
    rw [hσk, hσt]
  refine ⟨σ, c, fun t => rfl, hcA, hE, fun x t => ?_⟩
  exact tateComponents_map h (γ : S →+* S) (gamma_cont h) (gamma_mem_subring_of_tateDecompositionHyp h) σ c
    (fun t => (hcA t).1) hE x t

theorem iter_E [Fact p.Prime] (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂) (n : ℕ) :
    ∃ τ : tateIndex p ≃ tateIndex p, ∃ d : tateIndex p → S,
      (∀ s, d s ∈ A) ∧
      ∀ s, (⇑γ)^[n] (tateIndexUnit p m ζ s) = tateIndexUnit p m ζ (τ s) * d s := by
  obtain ⟨σ, c, -, hc, hσE, -⟩ := gamma_comp h
  induction n with
  | zero => exact ⟨Equiv.refl _, fun _ => 1, fun _ => A.one_mem, fun s => by simp⟩
  | succ n ih =>
    obtain ⟨τ, d, hd, hE⟩ := ih
    refine ⟨τ.trans σ, fun s => c (τ s) * γ (d s),
      fun s => A.mul_mem (hc _).1 (gamma_mem_subring_of_tateDecompositionHyp h _ (hd s)), fun s => ?_⟩
    rw [Function.iterate_succ_apply', hE, map_mul, hσE, Equiv.trans_apply, mul_assoc]

theorem gamma_iter_comp [Fact p.Prime] (h : tateDecompositionHyp p m u S A ζ γ r ρ C₂)
    (t : tateIndex p) (ht : 0 < t.1) :
    ∃ v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (⇑γ)^[p ^ (t.1 - 1)] (tateIndexUnit p m ζ t) =
        tateIndexUnit p m ζ t * ((ζ 1 ^ v : Sˣ) : S) ∧
      ∀ x, tateComponents h ((⇑γ)^[p ^ (t.1 - 1)] x) t =
        ((ζ 1 ^ v : Sˣ) : S) * (⇑γ)^[p ^ (t.1 - 1)] (tateComponents h x t) := by
  have hp : p.Prime := Fact.out
  have hm : 2 ≤ m := h.1
  have hζ := h.2.2.1
  obtain ⟨w, hw, hχ⟩ := one_add_pow_mul_pow_lifting_exponent (q := p) hm u h.2.1 (t.1 - 1)
  have hk : ¬ (p : ℤ) ∣ ((t.2.1 : ℕ) : ℤ) := fun hd => t.2.2.2 ht (Int.natCast_dvd_natCast.mp hd)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  set n := p ^ (t.1 - 1) with hn
  set v : ℤ := ((t.2.1 : ℕ) : ℤ) * w with hv
  refine ⟨v, fun hd => (hpZ.dvd_or_dvd hd).elim hk hw, ?_⟩
  have hz1 : ζ 1 = ζ (m + t.1) ^ (p ^ (m + (t.1 - 1))) := by
    have := compatible_root_add_pow_pow hζ 1 (m + (t.1 - 1))
    rw [show 1 + (m + (t.1 - 1)) = m + t.1 by omega] at this
    exact this.symm
  have hU : ζ (m + t.1) ^ ((1 + (p : ℤ) ^ m * u) ^ n * ((t.2.1 : ℕ) : ℤ)) =
      ζ (m + t.1) ^ ((t.2.1 : ℕ) : ℤ) * ζ 1 ^ v := by
    rw [hχ, hz1, ← zpow_natCast (ζ (m + t.1)) (p ^ (m + (t.1 - 1))), ← zpow_mul, ← zpow_add]
    congr 1
    rw [hv]; push_cast; ring
  have hEv : (⇑γ)^[n] (tateIndexUnit p m ζ t) = tateIndexUnit p m ζ t * ((ζ 1 ^ v : Sˣ) : S) := by
    rw [tateIndexUnit_eq_zpow, iter_zpow h, hU, Units.val_mul]
  refine ⟨hEv, fun x => ?_⟩
  have hz1m : ζ 1 = ζ m ^ (p ^ (m - 1)) := by
    have := compatible_root_add_pow_pow hζ 1 (m - 1)
    rw [show 1 + (m - 1) = m by omega] at this
    exact this.symm
  have hz1A : ((ζ 1 : Sˣ) : S) ∈ A := by
    rw [hz1m, Units.val_pow_eq_pow_val]; exact A.pow_mem h.2.2.2.2.1 _
  have hzetaInvMem : (((ζ 1)⁻¹ : Sˣ) : S) ∈ A := by
    rw [hz1m, ← inv_pow, Units.val_pow_eq_pow_val]; exact A.pow_mem h.2.2.2.2.2.1 _
  have hvA : ((ζ 1 ^ v : Sˣ) : S) ∈ A := units_zpow_mem_of_mem_of_inv_mem _ hz1A hzetaInvMem v
  obtain ⟨τ, d, hd, hE⟩ := iter_E h n
  have hδ : ⇑((γ : S →+* S) ^ n) = (⇑γ)^[n] := by rw [RingHom.coe_pow]; rfl
  have hmap := tateComponents_map h ((γ : S →+* S) ^ n)
    (by rw [hδ]; exact (gamma_cont h).iterate n)
    (by rw [hδ]; exact tateDecompositionHyp_iterate_mem h n) τ d hd (by rw [hδ]; exact hE) x t
  rw [hδ] at hmap
  have h1 := (tateComponents_E_mul h t hvA).1
  rw [← hEv, hE t] at h1
  by_cases hτ : τ t = t
  · rw [hτ] at h1 hmap
    rw [(tateComponents_E_mul h t (hd t)).1] at h1
    rw [hmap, h1]
  · have h2 := (tateComponents_E_mul h (τ t) (hd t)).2 t (Ne.symm hτ)
    rw [h1] at h2
    have h01 : (0 : S) = 1 := by
      rw [← Units.mul_inv (ζ 1 ^ v), h2, zero_mul]
    have := subsingleton_of_zero_eq_one h01
    exact Subsingleton.elim _ _

end

end AbsoluteGrothendieck
