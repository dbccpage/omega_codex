import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwist
import Gln.ForMathlib.Compatibility.MemLp
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
open RankinSelbergTheory.S1 (eX dX)
namespace DeterminantTwist₂
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem det_bd (𝕜 : Type) [RCLike 𝕜] : ∃ A : ℝ, 1 ≤ A ∧ ∀ (M : SquareMatrix₇ n 𝕜) (T : ℝ), ‖M‖ ≤ T → 1 ≤ T →
    ‖M.det‖ ≤ A * T ^ n := by
  have ent : ∀ (M : SquareMatrix₇ n 𝕜) a b, ‖M a b‖ ≤ ‖M‖ := fun M a b => by
    rw [Matrix.linfty_opNorm_def]
    have h1 : ‖M a b‖₊ ≤ ∑ j, ‖M a j‖₊ :=
      Finset.single_le_sum (f := fun j => ‖M a j‖₊) (fun _ _ => bot_le) (Finset.mem_univ b)
    have h2 : ∑ j, ‖M a j‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖M i j‖₊ :=
      Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ a)
    exact_mod_cast h1.trans h2
  refine ⟨n.factorial, by exact_mod_cast Nat.one_le_iff_ne_zero.2 n.factorial_ne_zero, fun M T hM hT => ?_⟩
  have hx : ∀ a b, ‖M a b‖ ≤ T := fun a b => (ent M a b).trans hM
  have : ‖M.det‖ ≤ ∑ σ : Equiv.Perm (Fin n), T ^ n := by
    rw [Matrix.det_apply']
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [norm_mul, norm_prod]
    have e : ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [e, one_mul]
    calc ∏ i, ‖M (σ i) i‖ ≤ ∏ i : Fin n, T :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hx _ _
      _ = T ^ n := by simp
  refine this.trans (le_of_eq ?_)
  simp [Finset.card_univ, Fintype.card_perm]
theorem ht_one (h : ArchimedeanGL₃ K n) : 1 ≤ ArchimedeanWhittakerTheory.ht h := by
  have := norm_nonneg (rI h); have := norm_nonneg (rI h⁻¹); unfold ArchimedeanWhittakerTheory.ht; linarith
theorem ht_inv (h : ArchimedeanGL₃ K n) : ArchimedeanWhittakerTheory.ht h⁻¹ = ArchimedeanWhittakerTheory.ht h := by
  unfold ArchimedeanWhittakerTheory.ht; rw [inv_inv]; ring
theorem ab_up : ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ h : ArchimedeanGL₃ K n, abI (adelicDet ((h, 1) : GK K n)) ≤ C * ArchimedeanWhittakerTheory.ht h ^ N := by
  obtain ⟨A, A1, hA⟩ := det_bd (n := n) ℝ
  obtain ⟨A', A1', hA'⟩ := det_bd (n := n) ℂ
  let d := Fintype.card (RP K) + 2 * Fintype.card (CP K)
  refine ⟨(max A A') ^ d, n * d, one_le_pow₀ (A1.trans (le_max_left _ _)), fun h => ?_⟩
  set T := ArchimedeanWhittakerTheory.ht h
  have T1 : 1 ≤ T := ht_one h
  have hr : ‖rI h‖ ≤ T := by
    have := norm_nonneg (rI h⁻¹); simp only [T, ArchimedeanWhittakerTheory.ht]; linarith
  set S := max A A' * T ^ n with hS
  have S0 : 0 ≤ S := by have := A1.trans (le_max_left A A'); positivity
  have b1 : ∀ w, |(h.1 w).val.det| ≤ S := fun w => by
    have m : ‖(h.1 w).val‖ ≤ T := ((norm_le_pi_norm (rI h).1 w).trans (norm_fst_le _)).trans hr
    have := hA (h.1 w).val T m T1
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [hS]; gcongr; exact le_max_left _ _
  have b2 : ∀ w, ‖(h.2 w).val.det‖ ≤ S := fun w => by
    have m : ‖(h.2 w).val‖ ≤ T := ((norm_le_pi_norm (rI h).2 w).trans (norm_snd_le _)).trans hr
    refine (hA' (h.2 w).val T m T1).trans ?_
    rw [hS]; gcongr; exact le_max_right _ _
  rw [ab_fin]
  have p1 : ∏ w, |(h.1 w).val.det| ≤ S ^ Fintype.card (RP K) := by
    calc _ ≤ ∏ w : RP K, S := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun w _ => b1 w
      _ = _ := by simp
  have p2 : ∏ w, ‖(h.2 w).val.det‖ ^ 2 ≤ (S ^ 2) ^ Fintype.card (CP K) := by
    calc _ ≤ ∏ w : CP K, S ^ 2 := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => by
          have := b2 w; gcongr
      _ = _ := by simp
  calc _ ≤ S ^ Fintype.card (RP K) * (S ^ 2) ^ Fintype.card (CP K) :=
        mul_le_mul p1 p2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = max A A' ^ d * T ^ (n * d) := by
        rw [hS, ← pow_mul, ← pow_add, mul_pow, ← pow_mul]
theorem rpow_le_pow_ceil_mul {b C T : ℝ} {N : ℕ} {y : ℝ} (hy : 0 ≤ y) (b0 : 0 ≤ b) (C1 : 1 ≤ C) (T1 : 1 ≤ T) (h : b ≤ C * T ^ N) :
    b ^ y ≤ C ^ ⌈y⌉₊ * T ^ (N * ⌈y⌉₊) := by
  have o : 1 ≤ C * T ^ N := one_le_mul_of_one_le_of_one_le C1 (one_le_pow₀ T1)
  calc b ^ y ≤ (C * T ^ N) ^ y := Real.rpow_le_rpow b0 h hy
    _ ≤ (C * T ^ N) ^ (⌈y⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le o (Nat.le_ceil y)
    _ = _ := by rw [Real.rpow_natCast, mul_pow, ← pow_mul]
theorem norm_absDetPow (x : ℝ) (g : GK K n) : ‖cx x g‖ = abI (adelicDet g) ^ x := by
  have p := ideleNorm_pos₂ (adelicDet g)
  rw [cx, ← Complex.ofReal_cpow p.le, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos p _)]
theorem exists_norm_absDetPow_le_height (x : ℝ) : ∃ (C : ℝ) (N : ℕ), ∀ h : ArchimedeanGL₃ K n, ‖cx x ((h, 1) : GK K n)‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N := by
  obtain ⟨C, N, C1, hC⟩ := ab_up (K := K) (n := n)
  rcases le_total 0 x with hx | hx
  · exact ⟨_, _, fun h => by
      rw [norm_absDetPow]; exact rpow_le_pow_ceil_mul hx (ideleNorm_pos₂ _).le C1 (ht_one h) (hC h)⟩
  · refine ⟨C ^ ⌈-x⌉₊, N * ⌈-x⌉₊, fun h => ?_⟩
    have e : abI (adelicDet ((h, 1) : GK K n)) ^ x = abI (adelicDet ((h⁻¹, 1) : GK K n)) ^ (-x) := by
      have : ((h⁻¹, 1) : GK K n) = ((h, 1) : GK K n)⁻¹ := by simp
      rw [this, adelicDet_inv, ideleNorm_inv, Real.inv_rpow (ideleNorm_pos₂ _).le, Real.rpow_neg (ideleNorm_pos₂ _).le, inv_inv]
    have := hC h⁻¹
    rw [ht_inv] at this
    rw [norm_absDetPow, e]
    exact rpow_le_pow_ceil_mul (neg_nonneg.2 hx) (ideleNorm_pos₂ _).le C1 (ht_one h) this
theorem moderate_mulFn_absDetPow (x : ℝ) {φ : Fa K n} (h : Mod φ) : Mod (mulFn (cx x) φ) := fun g => by
  obtain ⟨C, N, hφ⟩ := h g
  obtain ⟨C0, N0, h0⟩ := exists_norm_absDetPow_le_height (K := K) (n := n) x
  refine ⟨‖cx x g‖ * C0 * C, N0 + N, fun y => ?_⟩
  rw [mulFn_absDetPow_apply, absDetPow_mul, norm_mul, norm_mul]
  have q : 0 ≤ C0 * ArchimedeanWhittakerTheory.ht y ^ N0 := (norm_nonneg _).trans (h0 y)
  calc _ ≤ ‖cx x g‖ * (C0 * ArchimedeanWhittakerTheory.ht y ^ N0) * (C * ArchimedeanWhittakerTheory.ht y ^ N) := by
        have := hφ y; have := h0 y
        gcongr
    _ = _ := by rw [pow_add]; ring
theorem atInfinitePlaces_imp_two {P Q R : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop} (hp : AtI P) (hq : AtI Q)
    (h : ∀ (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n), P 𝕜 j → Q 𝕜 j → R 𝕜 j) : AtI R :=
  ⟨fun w => h _ _ (hp.1 w) (hq.1 w), fun w => ⟨h _ _ (hp.2 w).1 (hq.2 w).1, h _ _ (hp.2 w).2 (hq.2 w).2⟩⟩
theorem pre_mulFn_absDetPow (x : ℝ) {φ : Fa K n} (h : Pre φ) : Pre (mulFn (cx x) φ) :=
  { toFin' := ⟨sm_mulFn_cx x h.sm, exists_open_fix_mulFn_absDetPow x h.lev, finiteUnder_mulFn_absDetPow x (by
      rintro _ ⟨k, hk, rfl⟩; exact cx_eq_one_of_mem_KI x hk) h.kf⟩
    inv := mulFn_absDetPow_rational_invariant x h.inv
    mod := moderate_mulFn_absDetPow x h.mod }
theorem isAdelicLieCompactSubmodule_twist (x : ℝ) {U : Submodule ℂ (Fa K n)} (hU : IsAdelicLieCompactSubmodule U) (hs : ∀ φ ∈ U, RankinSelbergTheory.Sm φ) : IsAdelicLieCompactSubmodule (tw x U) := by
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨a, b, c⟩ := hU φ hφ
  have mem : ∀ {ψ : Fa K n}, ψ ∈ U → mulFn (cx x) ψ ∈ tw x U := fun h => Submodule.mem_map_of_mem h
  refine ⟨atInfinitePlaces_imp_two flow a fun 𝕜 _ j hf ha X => ?_, fun k hk => ?_, fun h => ?_⟩
  · obtain ⟨Y, hY⟩ := hf X
    show lieDerivativeAlong j X (mulFn (cx x) φ) ∈ tw x U
    have e : lieDerivativeAlong j X (mulFn (cx x) φ) =
        mulFn (cx x) (lieDerivativeAlong j X φ) + dX Y (cx x) 1 • mulFn (cx x) φ := by
      funext g
      rw [lie_of hY (sm_mulFn_cx x (hs φ hφ)), dX_mulFn_cx x Y (hs φ hφ)]
      show _ = cx x g * lieDerivativeAlong j X φ g + dX Y (cx x) 1 * (cx x g * φ g)
      rw [lie_of hY (hs φ hφ)]
    rw [e]
    exact Submodule.add_mem _ (mem (ha X)) (Submodule.smul_mem _ _ (mem hφ))
  · show rt (k, 1) (mulFn (cx x) φ) ∈ tw x U
    rw [rt_mulFn_cx]; exact Submodule.smul_mem _ _ (mem (b k hk))
  · show rt (1, h) (mulFn (cx x) φ) ∈ tw x U
    rw [rt_mulFn_cx]; exact Submodule.smul_mem _ _ (mem (c h))
theorem cm_tw (x : ℝ) {V : Submodule ℂ (Fa K n)} (h : CM V) : CM (tw x V) := by
  obtain ⟨⟨st, ne, irr⟩, hp⟩ := h
  have hp' : ∀ φ ∈ tw x V, Pre φ ∧ IsCuspidalFunction φ := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨pre_mulFn_absDetPow x (hp φ hφ).1, csp_mulFn_cx x (hp φ hφ).2⟩
  have bot : ∀ y : ℝ, tw y (⊥ : Submodule ℂ (Fa K n)) = ⊥ := fun y => Submodule.map_bot _
  refine ⟨⟨isAdelicLieCompactSubmodule_twist x st fun φ h => (hp φ h).1.sm, fun e => ne ?_, fun Q hQ sQ => ?_⟩, hp'⟩
  · rw [← tw_tw x V, e, bot]
  · have q1 : tw (-x) Q ≤ V := by
      have := tw_mono (-x) hQ
      rwa [tw_tw] at this
    have q2 : IsAdelicLieCompactSubmodule (tw (-x) Q) := isAdelicLieCompactSubmodule_twist (-x) sQ fun φ h => (hp' φ (hQ h)).1.sm
    rcases irr _ q1 q2 with e | e
    · left; rw [← tw_tw' x Q, e, bot]
    · right; rw [← tw_tw' x Q, e]
end DeterminantTwist₂
theorem twP : TwP := fun K _ _ n hn x V =>
  ⟨DeterminantTwist₂.cm_tw x, DeterminantTwist₂.tw_tw x V, fun om _ h => DeterminantTwist₂.exists_hasUnitaryCentralCharacter_twist hn h⟩
end AutomorphicRepComparison
