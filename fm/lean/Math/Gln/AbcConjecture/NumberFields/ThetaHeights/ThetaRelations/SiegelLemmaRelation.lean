module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Expansion
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.MonomialCount
public import Gln.AbcConjecture.NumberFields.Preliminaries.LinearAlgebra.SiegelLemma
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Symmetry.Composition
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Symmetry.SameType

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Relations

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem card_siegelIndex_eq (g : ℕ) : Fintype.card (SiegelIndex g) = relDim g := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm, relDim]

private theorem isFormOfDegree_pow {d : ℕ} {F : BaseRing g} (hF : IsFormOfDegree d F) (e : ℕ) :
    IsFormOfDegree (d * e) (F ^ e) := by
  induction e with
  | zero => simpa using isFormOfDegree_algebraMap (g := g) 1
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hF

private theorem isFormOfDegree_prod {ι : Type*} (s : Finset ι) (d : ι → ℕ) (F : ι → BaseRing g)
    (hF : ∀ i ∈ s, IsFormOfDegree (d i) (F i)) : IsFormOfDegree (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFormOfDegree_algebraMap (g := g) 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem intSeries_monomial (hM : 0 < M) {ι : Type} [Fintype ι] (Y : ι → BaseRing g) (w e : ι → ℕ)
    {H E W : ℕ} (hH : 1 ≤ H) (hser : ∀ i, IntSeries M (w i) H E (Y i)) (hwe : ∑ i, w i * e i = W)
    (hde : ∑ i, e i ≤ W) :
    IntSeries M W (2 ^ (relDim g * Fintype.card ι) * (2 ^ relDim g * H) ^ W)
      ((E + relDim g) * W + relDim g * Fintype.card ι) (∏ i, Y i ^ e i) := by
  have h := intSeries_prod hM Finset.univ (fun i => w i * e i)
    (fun i => (2 ^ Fintype.card (SiegelIndex g) * H) ^ e i) (fun i => (E + Fintype.card (SiegelIndex g)) * e i)
    (fun i => Y i ^ e i) fun i _ => (hser i).pow hM (e i)
  rw [hwe, card_siegelIndex_eq] at h
  refine h.mono ?_ ?_
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card ι)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.2 (by positivity)) hde)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm (Fintype.card ι)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hde) _

private theorem card_twistKey (hM : 0 < M) :
    haveI : NeZero (8 * M ^ 2) := ⟨by positivity⟩
    Fintype.card (TwistKey g M) = keyCount g M := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  simp only [TwistKey, Characteristic, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, keyCount]
  ring_nf

theorem exists_relation_of_twists (hM : 0 < M) {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → BaseRing g)
    (Y : TwistKey g M → ι → BaseRing g) (w : ι → ℕ) {k H E C : ℕ} (i₀ : ι)
    (hcard : relDim g + 2 ≤ Fintype.card ι) (hi₀ : w i₀ = 1) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ k) (hH : 1 ≤ H)
    (hC : 1 ≤ C) (hX : ∀ i, X i ∈ modularRing g M ∧ IsFormOfDegree (w i) (X i))
    (hY : ∀ (Γ : ThetaSymmetry g M) (i : ι), Γ.pullback (Y Γ.typeKey i) = X i)
    (hser : ∀ κ i, IntSeries M (w i) H E (Y κ i)) (hvan : SlopeVanishing g M C) :
    ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ P.totalDegree ≤ systemWeight g M (Fintype.card ι) k C ∧
      ∑ a ∈ P.support, (P.coeff a).natAbs ≤ systemHeight g M (Fintype.card ι) k H E C ∧ aeval X P = 0 := by
  classical
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = systemSide g M r k C := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = systemWeight g M r k C := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = C * (W + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = systemEntry g M r k H E C := ⟨_, rfl⟩
  rw [← hr, ← hW]
  have hk : 1 ≤ k := hi₀ ▸ (hw i₀).2
  have hr1 : 1 ≤ r := by omega
  have hS' : S = 2 * (keyCount g M * (8 * M ^ 2)) * (3 * C * k * r) ^ relDim g := by
    rw [hS, systemSide]
    ring
  have hkey : 0 < keyCount g M := by
    unfold keyCount
    have := Nat.factorial_pos (M ^ (2 * g))
    positivity
  have hSpos : 1 ≤ S := by
    rw [hS']
    have : 0 < 3 * C * k * r := by positivity
    have := pow_pos this (relDim g)
    have : 0 < 8 * M ^ 2 := by positivity
    nlinarith [Nat.mul_le_mul hkey this]
  have hWS : W = r * k * (S - 1) := by rw [hW, hS, systemWeight]
  have hsub : Fintype.card {j // j ≠ i₀} = r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hr]
  have hsum : ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ W := by
    calc ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ ∑ _j : {j // j ≠ i₀}, k * (S - 1) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hw j).2
      _ = (r - 1) * (k * (S - 1)) := by rw [Finset.sum_const, Finset.card_univ, hsub, smul_eq_mul]
      _ ≤ W := by rw [hWS, mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le r 1)
  set e := fillExponent w i₀ W (S - 1)
  have hwe : ∀ a, ∑ i, w i * e a i = W := fun a => weight_fillExponent hi₀ hsum a
  have hde : ∀ a, ∑ i, e a i ≤ W := fun a => degree_fillExponent (fun i => (hw i).1) hi₀ hsum a
  have hmon : ∀ κ a, IntSeries M W (2 ^ (relDim g * r) * (2 ^ relDim g * H) ^ W)
      ((E + relDim g) * W + relDim g * r) (∏ i, Y κ i ^ e a i) := fun κ a => by
    rw [hr]
    exact intSeries_monomial hM (Y κ) w (fun i => e a i) hH (hser κ) (hwe a) (hde a)
  choose wt hwt using fun κ a m => (hmon κ a).2.2 m
  let dec : (SiegelIndex g → Fin (2 * T + 1)) → SiegelIndex g → ℤ := fun i p => (i p : ℤ) - T
  let Mat : Matrix (TwistKey g M × (SiegelIndex g → Fin (2 * T + 1)) × Fin (8 * M ^ 2))
      ({j // j ≠ i₀} → Fin (S - 1 + 1)) ℤ := fun x a =>
    if exponentTrace (dec x.2.1) ≤ (T : ℤ) then wt x.1 a (dec x.2.1) x.2.2 else 0
  have hMat : ∀ x a, |Mat x a| ≤ (A : ℤ) := by
    rintro ⟨κ, i, j⟩ a
    simp only [Mat]
    split_ifs with htr
    · obtain ⟨-, hb⟩ := hwt κ a (dec i)
      have htn : (exponentTrace (dec i)).toNat + 1 ≤ T + 1 := by omega
      calc |wt κ a (dec i) j| ≤ ∑ j', |wt κ a (dec i) j'| :=
            Finset.single_le_sum (f := fun j' => |wt κ a (dec i) j'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
        _ ≤ _ := hb
        _ ≤ (A : ℤ) := by
          rw [hA, systemEntry, ← hW, ← hT]
          exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htn _)
    · simp
  have hcol : Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) = S ^ (r - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hsub, Nat.sub_add_cancel hSpos]
  have hrows : 2 * Fintype.card (TwistKey g M × (SiegelIndex g → Fin (2 * T + 1)) × Fin (8 * M ^ 2)) ≤
      Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) := by
    rw [hcol, Fintype.card_prod (TwistKey g M), card_twistKey hM, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, card_siegelIndex_eq, hT, hWS, hS']
    have h := two_mul_rows_le (relDim g) r k C (keyCount g M * (8 * M ^ 2)) (by omega) hk hC
    calc _ = 2 * (keyCount g M * (8 * M ^ 2) * (2 * (C * (r * k * (2 * (keyCount g M * (8 * M ^ 2)) *
          (3 * C * k * r) ^ relDim g - 1) + 1)) + 1) ^ relDim g) := by ring
      _ ≤ _ := h
  obtain ⟨c, hc0, hcM, hcb⟩ := AbcNumberFields.Preliminaries₃.exists_ne_zero_int_vec_abs_le Mat A hMat hrows Fintype.card_pos
  rw [hcol] at hcb
  let P : MvPolynomial ι ℤ := ∑ a, monomial (e a) (c a)
  have he_inj : Function.Injective e := fillExponent_injective w i₀ W (S - 1)
  have hcoeff : ∀ b, P.coeff (e b) = c b := fun b => by
    simp only [P, coeff_sum, coeff_monomial, he_inj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsupp : P.support ⊆ Finset.univ.image e := fun b hb => by
    rw [mem_support_iff] at hb
    by_contra hn
    refine hb ?_
    simp only [P, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun a _ =>
      ite_eq_right_iff.2 fun h => absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, h⟩) hn
  have haeval : aeval X P = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
    simp only [P, map_sum, aeval_monomial]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _, Int.cast_smul_eq_zsmul, zsmul_eq_mul, eq_intCast]
  refine ⟨P, fun hP => ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 hc0
    exact hb (by rw [← hcoeff b, hP]; simp)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hde a
  · calc ∑ b ∈ P.support, (P.coeff b).natAbs ≤ ∑ b ∈ Finset.univ.image e, (P.coeff b).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ = ∑ a, (c a).natAbs := by
          rw [Finset.sum_image fun a _ b _ h => he_inj h]
          simp only [hcoeff]
      _ ≤ ∑ _a : {j // j ≠ i₀} → Fin (S - 1 + 1), S ^ (r - 1) * (A + 1) := Finset.sum_le_sum fun a _ => by
          have h := hcb a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
      _ = systemHeight g M r k H E C := by
          rw [Finset.sum_const, Finset.card_univ, hcol, smul_eq_mul, systemHeight, ← hS, ← hA, mul_assoc]
  ·
    have hmemX : ∀ a, ∏ i, X i ^ e a i ∈ modularRing g M ∧ IsFormOfDegree W (∏ i, X i ^ e a i) := fun a => by
      refine ⟨Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hX i).1 _, ?_⟩
      have h := isFormOfDegree_prod Finset.univ (fun i => w i * e a i) (fun i => X i ^ e a i)
        fun i _ => isFormOfDegree_pow (hX i).2 (e a i)
      rwa [hwe a] at h
    rw [haeval]
    refine hvan W _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (hmemX a)))
      fun Γ G _ hG m hm => ?_
    have hpull : Γ.pullback (∑ a, (c a : ℂ) • ∏ i, Y Γ.typeKey i ^ e a i) = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
      simp only [map_sum, map_smul, map_prod, map_pow, hY]
    rw [Γ.pullback_injective (hG.trans hpull.symm), map_sum]
    simp only [map_smul, smul_eq_mul]
    by_cases hadm : IsAdmissibleExponent m
    · have hmT : exponentTrace m ≤ (T : ℤ) := by rw [hT]; push_cast; exact hm
      have hbox : ∀ p, |m p| ≤ (T : ℤ) := abs_le_of_isAdmissibleExponent hadm hmT
      let i : SiegelIndex g → Fin (2 * T + 1) := fun p =>
        ⟨(m p + T).toNat, by have := abs_le.1 (hbox p); omega⟩
      have hdec : dec i = m := funext fun p => by
        have := abs_le.1 (hbox p)
        simp only [dec, i]
        omega
      have hrow : ∀ j, ∑ a, wt Γ.typeKey a m j * c a = 0 := fun j => by
        have h := congrFun hcM (Γ.typeKey, i, j)
        simp only [mulVec, dotProduct, Mat, hdec, hmT, ite_true, Pi.zero_apply] at h
        exact h
      simp only [fun a => (hwt Γ.typeKey a m).1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := congrArg (fun z : ℤ => (z : ℂ) * levelRoot M ^ (j : ℕ)) (hrow j)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, zero_mul, Finset.sum_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [(hmon Γ.typeKey a).1.seriesCoeff_eq_zero_of_not_admissible hM W hadm, mul_zero]

end AbcNumberFields.ThetaHeights.Relations
