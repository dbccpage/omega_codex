import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateTensors.CyclotomicSummandLemmas

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {J : Type} [Fintype J] [DecidableEq J]

lemma addCyclotomicSummand_level (X : GalRep K n) {C C' c ν ν' : ℝ} {N : ℕ} (hN : (3 : ℝ) ≤ N)
    (hC : C ≤ C') (hc0 : 0 < c) (hcC : c ≤ C') (hν : ν ≤ ν') (hν0 : 0 ≤ ν')
    (Lv : Level X C c ν N) : Nonempty (Level (addCyclotomicSummand X) C' c ν' N) := by
  have hN3 : 3 ≤ N := by exact_mod_cast hN
  have hN0 : N ≠ 0 := by omega
  haveI : NeZero N := ⟨hN0⟩
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    have h3 : (2.7182818286 : ℝ) ≤ 3 := by norm_num
    linarith
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hC'0 : 0 ≤ C' := by linarith
  have hexp1 : ∀ k : ℕ, Real.exp (C * Real.log N ^ k) ≤ Real.exp (C' * Real.log N ^ k) :=
    fun k => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC (pow_nonneg hlog0 k))
  have hone : ∀ k : ℕ, 1 ≤ Real.exp (C' * Real.log N ^ k) := fun k =>
    Real.one_le_exp (mul_nonneg hC'0 (pow_nonneg hlog0 k))
  have hc3 : Real.exp c ≤ Real.exp (C' * Real.log N ^ 3) := by
    apply Real.exp_le_exp.mpr
    have : 1 ≤ Real.log N ^ 3 := one_le_pow₀ hlog1
    nlinarith
  haveI := Lv.nf
  have hp := isPrimitiveRoot_exp_one_div_real N hN0
  let z : Lv.L := ⟨ee (1 / (N : ℝ)), Lv.zeta⟩
  have hzc : (z : ℂ) = ee (1 / (N : ℝ)) := rfl
  have hzN : z ^ N = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one, hzc]
    exact hp.pow_eq_one
  have hzint : IsIntegral ℤ z :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hN0) (by rw [hzN]; exact isIntegral_one)
  let zO : 𝓞 Lv.L := ⟨z, hzint⟩
  have hzO : ∀ k : ℕ, (((zO ^ k : 𝓞 Lv.L) : Lv.L) : ℂ) = ee (1 / (N : ℝ)) ^ k := by
    intro k
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow, SubmonoidClass.coe_pow]
    rfl
  have h1c : (((1 : 𝓞 Lv.L) : Lv.L) : ℂ) = 1 := by
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_one, OneMemClass.coe_one]
  have hz0 : (z : ℂ) ≠ 0 := by rw [hzc]; exact Complex.exp_ne_zero _
  have hzO0 : zO ≠ 0 := by
    intro h
    have h1 := hzO 1
    rw [pow_one, h, NumberField.RingOfIntegers.coe_eq_algebraMap, map_zero,
      ZeroMemClass.coe_zero, pow_one] at h1
    exact hz0 (by rw [hzc]; exact h1.symm)
  have hσz : ∀ (σ : Lv.L →+* ℂ) (k : ℕ), ‖σ ((zO ^ k : 𝓞 Lv.L) : Lv.L)‖ = 1 := by
    intro σ k
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow, norm_pow]
    have : ‖σ (algebraMap (𝓞 Lv.L) Lv.L zO)‖ = 1 := by
      apply Complex.norm_eq_one_of_pow_eq_one _ hN0
      rw [← map_pow]
      show σ (z ^ N) = 1
      rw [hzN, map_one]
    rw [this, one_pow]
  have hmem : ∀ (i : Fin n) (P : Fin (n + 1) → ZMod N),
      P ∈ (Lv.Good i ×ˢ (Finset.univ : Finset (ZMod N))).map (zmodSnocEmbedding N) →
        Fin.init P ∈ Lv.Good i := by
    intro i P hP
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hP
    rw [zmodSnocEmbedding_apply, Fin.init_snoc]
    exact (Finset.mem_product.mp hq).1
  refine ⟨{
    L := Lv.L
    nf := Lv.nf
    gal := Lv.gal
    ext := Lv.ext
    through := ?through
    zeta := Lv.zeta
    deg := le_trans Lv.deg (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC hlog0))
    small := ?small
    Q₁ := fun a P => Fin.lastCases (motive := fun _ => 𝓞 Lv.L) (zO ^ (P (Fin.last n)).val)
      (fun i => Lv.Q₁ i (Fin.init P)) a
    Q₂ := fun a P => Fin.lastCases (motive := fun _ => 𝓞 Lv.L) 1
      (fun i => Lv.Q₂ i (Fin.init P)) a
    Q₁_ne := ?Q₁_ne
    Q₂_ne := ?Q₂_ne
    house₁ := ?house₁
    house₂ := ?house₂
    equiv := ?equiv
    α := fun a x => Fin.lastCases (motive := fun _ => ℂ) (ee (x (Fin.last n)))
      (fun i => Lv.α i (Fin.init x)) a
    β := fun a x => Fin.lastCases (motive := fun _ => ℂ) 1 (fun i => Lv.β i (Fin.init x)) a
    Good := fun a => Fin.lastCases (motive := fun _ => Finset (Fin (n + 1) → ZMod N))
      Finset.univ (fun i => (Lv.Good i ×ˢ (Finset.univ : Finset (ZMod N))).map (zmodSnocEmbedding N)) a
    share := ?share
    val := ?val
    low := ?low
    near := ?near
    fourα := ?fourα
    fourβ := ?fourβ }⟩
  case through =>
    intro γ hγ
    have hfix : γ (ee (1 / (N : ℝ))) = ee (1 / (N : ℝ)) := hγ z
    have hval : (X.χ N γ).val = 1 := by
      have h1 := X.χ_spec N hN0 γ
      rw [hfix] at h1
      have h2 : ee (1 / (N : ℝ)) ^ 1 = ee (1 / (N : ℝ)) ^ (X.χ N γ).val := by
        rw [pow_one]; exact h1
      exact (hp.pow_inj (by omega) (ZMod.val_lt _) h2).symm
    have hχ : X.χ N γ = 1 := by
      rw [← ZMod.natCast_zmod_val (X.χ N γ), hval, Nat.cast_one]
    show cyclotomicSummandMatrix X N γ = 1
    simp only [cyclotomicSummandMatrix, MonoidHom.coe_mk, OneHom.coe_mk, hχ, Lv.through γ hγ, one_smul,
      fromBlocks_one, reindex_apply, submatrix_one_equiv]
  case small =>
    obtain ⟨ω, hli, hb⟩ := Lv.small
    exact ⟨ω, hli, fun b σ => le_trans (hb b σ)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC hlog0))⟩
  case Q₁_ne =>
    intro a
    induction a using Fin.lastCases with
    | last => intro P; simp only [Fin.lastCases_last]; exact pow_ne_zero _ hzO0
    | cast i => intro P; simp only [Fin.lastCases_castSucc]; exact Lv.Q₁_ne i _
  case Q₂_ne =>
    intro a
    induction a using Fin.lastCases with
    | last => intro P; simp only [Fin.lastCases_last]; exact one_ne_zero
    | cast i => intro P; simp only [Fin.lastCases_castSucc]; exact Lv.Q₂_ne i _
  case house₁ =>
    intro a
    induction a using Fin.lastCases with
    | last => intro P σ; simp only [Fin.lastCases_last]; rw [hσz]; exact hone 4
    | cast i =>
      intro P σ; simp only [Fin.lastCases_castSucc]; exact le_trans (Lv.house₁ i _ σ) (hexp1 4)
  case house₂ =>
    intro a
    induction a using Fin.lastCases with
    | last =>
      intro P σ
      simp only [Fin.lastCases_last]
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_one, map_one, norm_one]
      exact hone 4
    | cast i =>
      intro P σ; simp only [Fin.lastCases_castSucc]; exact le_trans (Lv.house₂ i _ σ) (hexp1 4)
  case equiv =>
    intro a
    induction a using Fin.lastCases with
    | last =>
      intro P γ
      simp only [Fin.lastCases_last]
      rw [addCyclotomicSummand_mulVec, Fin.snoc_last, hzO, hzO, h1c, div_one, div_one, map_pow,
        X.χ_spec N hN0 γ, ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hp.pow_eq_one]
    | cast i =>
      intro P γ
      simp only [Fin.lastCases_castSucc]
      rw [addCyclotomicSummand_mulVec, Fin.init_snoc]
      exact Lv.equiv i (Fin.init P) γ
  case share =>
    intro a
    induction a using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
      push_cast
      have : 0 ≤ (N : ℝ) ^ (n + 1) := by positivity
      nlinarith
    | cast i =>
      simp only [Fin.lastCases_castSucc, Finset.card_map, Finset.card_product, Finset.card_univ,
        ZMod.card]
      push_cast
      have h1 := Lv.share i
      have hNn : 0 ≤ (N : ℝ) ^ n := by positivity
      calc (1 - ν') * (N : ℝ) ^ (n + 1) = ((1 - ν') * (N : ℝ) ^ n) * N := by ring
        _ ≤ (Lv.Good i).card * N := by
          apply mul_le_mul_of_nonneg_right _ hNpos.le
          exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hNn) h1
  case val =>
    intro a
    induction a using Fin.lastCases with
    | last =>
      intro P _
      simp only [Fin.lastCases_last]
      rw [hzO, h1c, one_mul, div_one, circleExp_one_div_pow₂]
      rfl
    | cast i =>
      intro P hP
      simp only [Fin.lastCases_castSucc] at hP ⊢
      exact Lv.val i (Fin.init P) (hmem i P hP)
  case low =>
    intro a
    induction a using Fin.lastCases with
    | last =>
      intro P _
      simp only [Fin.lastCases_last]
      rw [norm_one, Real.exp_le_one_iff]
      have := pow_nonneg hlog0 3
      nlinarith
    | cast i =>
      intro P hP
      simp only [Fin.lastCases_castSucc] at hP ⊢
      refine le_trans (Real.exp_le_exp.mpr ?_) (Lv.low i (Fin.init P) (hmem i P hP))
      have := mul_le_mul_of_nonneg_right hC (pow_nonneg hlog0 3)
      linarith
  case near =>
    intro a
    induction a using Fin.lastCases with
    | last =>
      intro P _
      simp only [Fin.lastCases_last]
      rw [mul_one, sub_self, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    | cast i =>
      intro P hP
      simp only [Fin.lastCases_castSucc] at hP ⊢
      exact Lv.near i (Fin.init P) (hmem i P hP)
  case fourα =>
    intro a
    induction a using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact fourier_bound_last_variable hc3
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      exact fourier_bound_extend_variable (hexp1 3) (Real.exp_pos _).le _ (Lv.fourα i)
  case fourβ =>
    intro a
    induction a using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact four_const_one_of_one_le (hone 3)
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      exact fourier_bound_extend_variable (hexp1 3) (Real.exp_pos _).le _ (Lv.fourβ i)

theorem level_add (X : GalRep K n) : ∃ X' : GalRep K (n + 1), X'.χ = X.χ ∧
    (∀ N γ, X'.r N γ = reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (X.r N γ) 0 0 (X.χ N γ • (1 : Mat (ZMod N) 1)))) ∧
    ∀ l l', TorsionData X l l' → TorsionData X' l l' := by
  refine ⟨addCyclotomicSummand X, rfl, fun N γ => rfl, ?_⟩
  rintro l l' ⟨C, c, ν, hc, hν, hL⟩
  refine ⟨max C (max 3 c), c, fun N => max (ν N) 0, hc, ?_, ?_⟩
  · have := hν.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using this
  · intro a b hab
    have h3 : (3 : ℝ) ≤ ((l ^ a * l' ^ b : ℕ) : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hab
    obtain ⟨Lv⟩ := hL a b (le_trans (le_max_left _ _) hab)
    exact addCyclotomicSummand_level X h3 (le_max_left _ _) hc
      (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _) (le_max_right _ _) Lv

end MumfordTateTateForms
