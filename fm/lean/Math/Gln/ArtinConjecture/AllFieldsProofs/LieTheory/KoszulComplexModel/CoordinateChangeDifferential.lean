import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.CoordinateChangeDefs
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace ArtinAllFieldsLemmas.ExteriorMinorKoszul
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosC

variable {ι ι' : Type} [LinearOrder ι] [LinearOrder ι']

theorem lam_eq (A : Matrix ι ι' ℂ) {n : ℕ} {S : Finset ι} {T : Finset ι'} (hS : S.card = n) (hT : T.card = n) :
    MinorMatrix₂ A S T = (A.submatrix (S.orderEmbOfFin hS) (T.orderEmbOfFin hT)).det := by
  subst hS
  simp [MinorMatrix₂, hT]

theorem lam_ne (A : Matrix ι ι' ℂ) {S : Finset ι} {T : Finset ι'} (h : S.card ≠ T.card) : MinorMatrix₂ A S T = 0 := by
  simp only [MinorMatrix₂, Matrix.of_apply]
  exact dif_neg (fun e => h e.symm)

theorem card_erase_emb {k : ℕ} {U : Finset ι} (hU : U.card = k + 1) (p : Fin (k + 1)) :
    (U.erase (U.orderEmbOfFin hU p)).card = k := by
  rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem U hU p)]; omega

theorem emb_erase {k : ℕ} {U : Finset ι} (hU : U.card = k + 1) (p : Fin (k + 1)) :
    (U.orderEmbOfFin hU) ∘ p.succAbove = (U.erase (U.orderEmbOfFin hU p)).orderEmbOfFin (card_erase_emb hU p) := by
  apply Finset.orderEmbOfFin_unique
  · intro x
    simp only [Function.comp_apply, Finset.mem_erase]
    exact ⟨fun e => p.succAbove_ne x ((U.orderEmbOfFin hU).injective e), Finset.orderEmbOfFin_mem U hU _⟩
  · exact (U.orderEmbOfFin hU).strictMono.comp p.strictMono_succAbove

theorem filter_card {k : ℕ} {U : Finset ι} (hU : U.card = k) (p : Fin k) :
    (U.filter (· < U.orderEmbOfFin hU p)).card = (p : ℕ) := by
  have h : U.filter (· < U.orderEmbOfFin hU p) = (Finset.Iio p).map (U.orderEmbOfFin hU).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨hx, hlt⟩
      have : x ∈ Set.range (U.orderEmbOfFin hU) := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨q, rfl⟩ := this
      exact ⟨q, (U.orderEmbOfFin hU).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem U hU q, (U.orderEmbOfFin hU).strictMono hq⟩
  rw [h, Finset.card_map, Fin.card_Iio]

theorem col_expand (A : Matrix ι ι' ℂ) {k : ℕ} {S : Finset ι} {T : Finset ι'} (hS : S.card = k + 1) (hT : T.card = k) (j : ι') :
    ∑ i : Fin (k + 1), (-1 : ℂ) ^ (i : ℕ) * A (S.orderEmbOfFin hS i) j * MinorMatrix₂ A (S.erase (S.orderEmbOfFin hS i)) T =
      if j ∈ T then 0 else (-1 : ℂ) ^ ((insert j T).filter (· < j)).card * MinorMatrix₂ A S (insert j T) := by
  have hm : ∀ i : Fin (k + 1), MinorMatrix₂ A (S.erase (S.orderEmbOfFin hS i)) T =
      (A.submatrix ((S.orderEmbOfFin hS) ∘ i.succAbove) (T.orderEmbOfFin hT)).det := fun i => by
    rw [lam_eq A (card_erase_emb hS i) hT, emb_erase]
  simp only [hm]
  by_cases hj : j ∈ T
  · rw [if_pos hj]
    have hr : j ∈ Set.range (T.orderEmbOfFin hT) := by rw [Finset.range_orderEmbOfFin]; exact hj
    obtain ⟨q, hq⟩ := hr
    have h := Matrix.det_succ_column_zero (A.submatrix (S.orderEmbOfFin hS) (Fin.cons j (T.orderEmbOfFin hT)))
    have hz : (A.submatrix (S.orderEmbOfFin hS) (Fin.cons j (T.orderEmbOfFin hT))).det = 0 :=
      Matrix.det_zero_of_column_eq (Fin.succ_ne_zero q).symm (fun i => by simp [hq])
    rw [hz] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h.symm
    rw [Matrix.submatrix_submatrix]
    simp [Function.comp_def]
  · rw [if_neg hj]
    have hU : (insert j T).card = k + 1 := by rw [Finset.card_insert_of_notMem hj, hT]
    have hr : j ∈ Set.range ((insert j T).orderEmbOfFin hU) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self j T
    obtain ⟨p, hp⟩ := hr
    have he : ((insert j T).orderEmbOfFin hU) ∘ p.succAbove = T.orderEmbOfFin hT := by
      rw [emb_erase]
      congr 2 <;> rw [hp, Finset.erase_insert hj]
    have hc : ((insert j T).filter (· < j)).card = (p : ℕ) := by
      have h := filter_card hU p
      rw [hp] at h
      exact h
    rw [hc, lam_eq A hS hU, Matrix.det_succ_column _ p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.submatrix_submatrix, he, Matrix.submatrix_apply, hp, pow_add]
    have hsq : (-1 : ℂ) ^ (p : ℕ) * (-1 : ℂ) ^ (p : ℕ) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-((-1 : ℂ) ^ (i : ℕ) * A (S.orderEmbOfFin hS i) j *
      (A.submatrix ((S.orderEmbOfFin hS) ∘ i.succAbove) (T.orderEmbOfFin hT)).det)) * hsq

theorem key [Fintype ι'] (A : Matrix ι ι' ℂ) (x : ι' → ℂ) (c : ι) (hx : ∀ s, ∑ j, A s j * x j = if s = c then 1 else 0)
    (S : Finset ι) (T : Finset ι') :
    ∑ j, x j * (if j ∈ T then 0 else (-1 : ℂ) ^ ((insert j T).filter (· < j)).card * MinorMatrix₂ A S (insert j T)) =
      if c ∈ S then (-1 : ℂ) ^ (S.filter (· < c)).card * MinorMatrix₂ A (S.erase c) T else 0 := by
  by_cases hS : S.card = T.card + 1
  · simp only [← col_expand A hS rfl, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i : Fin (T.card + 1), ∑ j, x j * ((-1 : ℂ) ^ (i : ℕ) * A (S.orderEmbOfFin hS i) j * MinorMatrix₂ A (S.erase (S.orderEmbOfFin hS i)) T)
        = if S.orderEmbOfFin hS i = c then (-1 : ℂ) ^ (S.filter (· < c)).card * MinorMatrix₂ A (S.erase c) T else 0 := fun i => by
      have : ∀ j, x j * ((-1 : ℂ) ^ (i : ℕ) * A (S.orderEmbOfFin hS i) j * MinorMatrix₂ A (S.erase (S.orderEmbOfFin hS i)) T)
          = ((-1 : ℂ) ^ (i : ℕ) * MinorMatrix₂ A (S.erase (S.orderEmbOfFin hS i)) T) * (A (S.orderEmbOfFin hS i) j * x j) :=
        fun j => by ring
      simp only [this, ← Finset.mul_sum, hx]
      split_ifs with h
      · subst h; rw [filter_card hS i, mul_one]
      · rw [mul_zero]
    simp only [this]
    by_cases hc : c ∈ S
    · rw [if_pos hc]
      have hr : c ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hc
      obtain ⟨i, hi⟩ := hr
      rw [Finset.sum_eq_single i]
      · rw [if_pos hi]
      · intro b _ hb; exact if_neg fun e => hb ((S.orderEmbOfFin hS).injective (e.trans hi.symm))
      · simp
    · rw [if_neg hc]
      exact Finset.sum_eq_zero fun i _ => if_neg fun (e : S.orderEmbOfFin hS i = c) => hc (e ▸ Finset.orderEmbOfFin_mem S hS i)
  · have h1 : ∀ j, j ∉ T → MinorMatrix₂ A S (insert j T) = 0 := fun j hj => lam_ne A (by rw [Finset.card_insert_of_notMem hj]; exact hS)
    rw [Finset.sum_eq_zero fun j _ => by split_ifs with hj <;> simp [h1, hj]]
    split_ifs with hc
    · rw [lam_ne A (by rw [Finset.card_erase_of_mem hc]; have := Finset.card_pos.2 ⟨c, hc⟩; omega), mul_zero]
    · rfl

theorem minor_mul_koszul_entry [Fintype ι'] {δ : Type} [Fintype δ] [DecidableEq δ] (A : Matrix ι ι' ℂ) (D : ι' → Matrix δ δ ℂ)
    (S : Finset ι) (T : Finset ι') (r t : δ) :
    (Matrix.kroneckerMap (· * ·) (MinorMatrix₂ A) (1 : Matrix δ δ ℂ) * koszulOperatorMatrix D) (S, r) (T, t) =
      ∑ j, (if j ∈ T then 0 else (-1 : ℂ) ^ ((insert j T).filter (· < j)).card * MinorMatrix₂ A S (insert j T)) * D j r t := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [koszulOperatorMatrix, Matrix.of_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm' (s' := fun j => Finset.univ.filter (fun U => j ∈ U)) (t' := Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_filter]
  by_cases hj : j ∈ T
  · rw [if_pos hj]
    refine Finset.sum_eq_zero fun U _ => ?_
    split_ifs with h1 h2
    · exact absurd hj (h2 ▸ Finset.notMem_erase j U)
    all_goals rfl
  · rw [if_neg hj, Finset.sum_eq_single (insert j T)]
    · rw [if_pos (Finset.mem_insert_self j T), if_pos (Finset.erase_insert hj).symm]; ring
    · intro U _ hU
      split_ifs with h1 h2
      · exact absurd (by rw [h2, Finset.insert_erase h1]) hU
      all_goals rfl
    · simp

theorem koszul_mul_minor_entry [Fintype ι] {δ : Type} [Fintype δ] [DecidableEq δ] (A : Matrix ι ι' ℂ) (F : ι → Matrix δ δ ℂ)
    (S : Finset ι) (T : Finset ι') (r t : δ) :
    (koszulOperatorMatrix F * Matrix.kroneckerMap (· * ·) (MinorMatrix₂ A) (1 : Matrix δ δ ℂ)) (S, r) (T, t) =
      ∑ c, (if c ∈ S then (-1 : ℂ) ^ (S.filter (· < c)).card * MinorMatrix₂ A (S.erase c) T else 0) * F c r t := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [koszulOperatorMatrix, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

end ArtinAllFieldsLemmas.ExteriorMinorKoszul

open ArtinAllFieldsLemmas.ExteriorMinorKoszul ArtinAllFieldsProofs.P3_11.KosC in
theorem ArtinAllFieldsProofs.P3_11.koszulDifferentialChangeBasis_holds : ArtinAllFieldsProofs.P3_11.KoszulDifferentialChangeBasis := by
  unfold ArtinAllFieldsProofs.P3_11.KoszulDifferentialChangeBasis
  intro κ κ' δ _ _ _ _ _ _ Pn Pm h1 _ F
  ext ⟨S, r⟩ ⟨T, t⟩
  rw [minor_mul_koszul_entry, koszul_mul_minor_entry]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← key Pmᵀ (fun j => Pn c j) c ?_ S T, Finset.sum_mul]
  · exact Finset.sum_congr rfl fun j _ => by ring
  · intro s
    have := congrFun (congrFun h1 c) s
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.transpose_apply]
    simpa [mul_comm, eq_comm] using this
