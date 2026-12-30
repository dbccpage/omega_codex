import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.LocalMeanOne
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs

theorem sub_low {N : ℕ} (I T : Finset (Fin N)) (m : ℕ) (hI : ∀ i, i ∈ I ↔ i.val < m) (hc : T.card = I.card) :
    ∑ i ∈ I, (i.val : ℤ) ≤ ∑ i ∈ T, (i.val : ℤ) := by
  have h1 := Finset.sum_sdiff_sub_sum_sdiff (s₂ := T) (s₁ := I) (f := fun i : Fin N => (i.val : ℤ))
  have hk : (T \ I).card = (I \ T).card := by
    have a := Finset.card_sdiff_add_card_inter T I
    have b := Finset.card_sdiff_add_card_inter I T
    rw [Finset.inter_comm] at b; omega
  have h2 : ((T \ I).card : ℤ) * m ≤ ∑ i ∈ T \ I, (i.val : ℤ) := by
    have := Finset.card_nsmul_le_sum (T \ I) (fun i : Fin N => (i.val : ℤ)) (m : ℤ) (fun i hi => by
      have := (hI i).not.1 (Finset.mem_sdiff.1 hi).2; push_neg at this; exact_mod_cast this)
    simpa using this
  have h3 : ∑ i ∈ I \ T, (i.val : ℤ) ≤ ((I \ T).card : ℤ) * m := by
    have := Finset.sum_le_card_nsmul (I \ T) (fun i : Fin N => (i.val : ℤ)) (m : ℤ) (fun i hi => by
      have := (hI i).1 (Finset.mem_sdiff.1 hi).1; exact_mod_cast this.le)
    simpa using this
  rw [hk] at h2
  linarith

theorem sub_high {N : ℕ} (J T : Finset (Fin N)) (m : ℕ) (hJ : ∀ i, i ∈ J ↔ m < i.val) (hc : T.card = J.card) :
    ∑ i ∈ T, (i.val : ℤ) ≤ ∑ i ∈ J, (i.val : ℤ) := by
  have h1 := Finset.sum_sdiff_sub_sum_sdiff (s₂ := J) (s₁ := T) (f := fun i : Fin N => (i.val : ℤ))
  have hk : (T \ J).card = (J \ T).card := by
    have a := Finset.card_sdiff_add_card_inter T J
    have b := Finset.card_sdiff_add_card_inter J T
    rw [Finset.inter_comm] at b; omega
  have h2 : ((J \ T).card : ℤ) * (m + 1) ≤ ∑ i ∈ J \ T, (i.val : ℤ) := by
    have := Finset.card_nsmul_le_sum (J \ T) (fun i : Fin N => (i.val : ℤ)) ((m : ℤ) + 1) (fun i hi => by
      have := (hJ i).1 (Finset.mem_sdiff.1 hi).1; push_cast; omega)
    simpa using this
  have h3 : ∑ i ∈ T \ J, (i.val : ℤ) ≤ ((T \ J).card : ℤ) * (m + 1) := by
    have := Finset.sum_le_card_nsmul (T \ J) (fun i : Fin N => (i.val : ℤ)) ((m : ℤ) + 1) (fun i hi => by
      have := (hJ i).not.1 (Finset.mem_sdiff.1 hi).2; push_neg at this; push_cast; omega)
    simpa using this
  rw [hk] at h3
  linarith

theorem card_filter_gt_eq_card_filter_lt (n : ℕ) : (Finset.univ.filter fun i : Fin (2 * n + 1) => n < i.val).card =
    (Finset.univ.filter fun i : Fin (2 * n + 1) => i.val < n).card := by
  have : (Finset.univ.filter fun i : Fin (2 * n + 1) => n < i.val) =
      (Finset.univ.filter fun i : Fin (2 * n + 1) => i.val < n).map Fin.revPerm.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, Fin.revPerm_symm,
      Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [this, Finset.card_map]


theorem sum_low_mix {n : ℕ} (μ ν : Fin n → ℤ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) => i.val < n), UnitaryLift.mix μ ν i = ∑ i, μ i := by
  have e : (Finset.univ.filter fun i : Fin (2 * n + 1) => i.val < n) =
      Finset.univ.map (Fin.castLEEmb (by omega : n ≤ 2 * n + 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨a, rfl⟩; exact a.isLt
  rw [e, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [UnitaryLift.mix, Fin.castLEEmb_apply]

theorem sum_high_mix {n : ℕ} (μ ν : Fin n → ℤ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) => n < i.val), UnitaryLift.mix μ ν i = -∑ i, ν i := by
  have hle : n ≤ 2 * n + 1 := by omega
  have hv : ∀ i : Fin n, (Fin.rev (Fin.castLE hle i)).val = 2 * n - i.val := fun i => by
    simp only [Fin.val_rev, Fin.val_castLE]; omega
  have e : (Finset.univ.filter fun i : Fin (2 * n + 1) => n < i.val) =
      Finset.univ.map ((Fin.castLEEmb hle).trans Fin.revPerm.toEmbedding) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.trans_apply,
      Fin.castLEEmb_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    constructor
    · intro h
      refine ⟨⟨2 * n - i.val, by have := i.isLt; omega⟩, Fin.ext ?_⟩
      rw [hv]; simp only; have := i.isLt; omega
    · rintro ⟨a, rfl⟩; rw [hv]; have := a.isLt; omega
  rw [e, Finset.sum_map, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  simp only [Function.Embedding.trans_apply, Fin.castLEEmb_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply]
  unfold UnitaryLift.mix
  rw [dif_neg (by rw [hv]; omega), dif_neg (by rw [hv]; omega)]
  congr 2; exact Fin.ext (by simp only; rw [hv]; omega)

theorem weight_sum_le_sum_abs_exponent_SU {n : ℕ} (μ ν : Fin n → ℤ) (b : Fin (2 * n + 1) → ℤ) (σ τ : Equiv.Perm (Fin (2 * n + 1))) (c : ℤ)
    (h : ∀ j, b j + UnitaryLift.mix μ ν (σ j) - (σ j).val + (τ j).val = c) :
    ∑ i, μ i + ∑ i, ν i ≤ ∑ j, |b j| := by
  set I := Finset.univ.filter (fun i : Fin (2 * n + 1) => i.val < n) with hI
  set J := Finset.univ.filter (fun i : Fin (2 * n + 1) => n < i.val) with hJ
  set P := Finset.univ.filter (fun j : Fin (2 * n + 1) => (σ j).val < n) with hP
  set Q := Finset.univ.filter (fun j : Fin (2 * n + 1) => n < (σ j).val) with hQ
  have eP : ∀ f : Fin (2 * n + 1) → ℤ, ∑ j ∈ P, f (σ j) = ∑ i ∈ I, f i := fun f =>
    Finset.sum_equiv σ (fun j => by simp [hP, hI]) (fun _ _ => rfl)
  have eQ : ∀ f : Fin (2 * n + 1) → ℤ, ∑ j ∈ Q, f (σ j) = ∑ i ∈ J, f i := fun f =>
    Finset.sum_equiv σ (fun j => by simp [hQ, hJ]) (fun _ _ => rfl)
  have cP : P.card = I.card := Finset.card_equiv σ (fun j => by simp [hP, hI])
  have cQ : Q.card = J.card := Finset.card_equiv σ (fun j => by simp [hQ, hJ])
  have cIJ : J.card = I.card := card_filter_gt_eq_card_filter_lt n
  have tP : ∑ j ∈ P, ((τ j).val : ℤ) = ∑ i ∈ P.map τ.toEmbedding, (i.val : ℤ) := by
    rw [Finset.sum_map]; rfl
  have tQ : ∑ j ∈ Q, ((τ j).val : ℤ) = ∑ i ∈ Q.map τ.toEmbedding, (i.val : ℤ) := by
    rw [Finset.sum_map]; rfl
  have lowP := sub_low I (P.map τ.toEmbedding) n (fun i => by simp [hI]) (by rw [Finset.card_map, cP])
  have highQ := sub_high J (Q.map τ.toEmbedding) n (fun i => by simp [hJ]) (by rw [Finset.card_map, cQ, cIJ])
  have sP : ∑ j ∈ P, (b j + UnitaryLift.mix μ ν (σ j) - (σ j).val + (τ j).val) = P.card * c := by
    rw [Finset.sum_congr rfl fun j _ => h j]; simp
  have sQ : ∑ j ∈ Q, (b j + UnitaryLift.mix μ ν (σ j) - (σ j).val + (τ j).val) = Q.card * c := by
    rw [Finset.sum_congr rfl fun j _ => h j]; simp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at sP sQ
  rw [eP (fun i => UnitaryLift.mix μ ν i), eP (fun i => (i.val : ℤ)), sum_low_mix, tP] at sP
  rw [eQ (fun i => UnitaryLift.mix μ ν i), eQ (fun i => (i.val : ℤ)), sum_high_mix, tQ] at sQ
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  have hab : ∑ j ∈ Q, b j - ∑ j ∈ P, b j ≤ ∑ j, |b j| := by
    have h1 : ∑ j ∈ Q, b j ≤ ∑ j ∈ Q, |b j| := Finset.sum_le_sum fun j _ => le_abs_self _
    have h2 : -∑ j ∈ P, b j ≤ ∑ j ∈ P, |b j| := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun j _ => neg_le_abs _
    have h3 : ∑ j ∈ P ∪ Q, |b j| ≤ ∑ j, |b j| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
    rw [Finset.sum_union hPQ] at h3
    linarith
  rw [cP] at sP; rw [cQ, cIJ] at sQ
  linarith

def monoSU {n : ℕ} (b : Fin (2 * n + 1) → ℤ) (θ : Fin (2 * n) → ℝ) : ℂ := ∏ j, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) j ^ b j

def wSU (n : ℕ) (θ : Fin (2 * n) → ℝ) : ℂ :=
  (((‖weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ^ 2 : ℝ)) : ℂ)

theorem integral_monoSU_mul_schur_eq_zero {n : ℕ} (b : Fin (2 * n + 1) → ℤ) (μ ν : UnitaryLift.Dom n)
    (h : ∑ j, |b j| < ∑ i, μ.1 i + ∑ i, ν.1 i) :
    ∫ θ, monoSU b θ * (SymplecticTransfer.schur (UnitaryLift.mix μ.1 ν.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * wSU n θ) ∂nu (2 * n) = 0 := by
  have e : ∀ θ : Fin (2 * n) → ℝ, monoSU b θ * (SymplecticTransfer.schur (UnitaryLift.mix μ.1 ν.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * wSU n θ) =
      ∑ σ : Equiv.Perm (Fin (2 * n + 1)), ∑ τ : Equiv.Perm (Fin (2 * n + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ j, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) j ^ (b j + ((UnitaryLift.mix μ.1 ν.1 (σ j) + ((2 * n + 1 : ℕ) : ℤ) - 1 - (σ j).val) -
            ((0 : ℤ) + ((2 * n + 1 : ℕ) : ℤ) - 1 - (τ j).val))) := by
    intro θ
    rw [wSU, ofReal_norm_sq_eq_mul_conj, ← mul_assoc (SymplecticTransfer.schur _ _), schur_mul_alternantA_zero _ (UnitaryLift.KoikeCauchyDeterminant.mix_anti μ ν) _ (snocInvProd_torusExp_ne_zero θ),
      alternantA_mul_conj_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [monoSU, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_add₀ (snocInvProd_torusExp_ne_zero θ j)]
  simp only [e]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => (monoSU_int _).const_mul _]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [integral_finsetSum _ fun τ _ => (monoSU_int _).const_mul _]
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [integral_const_mul, int_monoSU, if_neg, mul_zero]
  intro hall
  set a : Fin (2 * n + 1) → ℤ := fun j => b j + ((UnitaryLift.mix μ.1 ν.1 (σ j) + ((2 * n + 1 : ℕ) : ℤ) - 1 - (σ j).val) -
    ((0 : ℤ) + ((2 * n + 1 : ℕ) : ℤ) - 1 - (τ j).val)) with ha
  have hc : ∀ j, b j + UnitaryLift.mix μ.1 ν.1 (σ j) - (σ j).val + (τ j).val = a (Fin.last _) := by
    intro j
    have : a j = a (Fin.last _) := by
      refine Fin.lastCases rfl (fun i => ?_) j
      exact hall i
    rw [← this, ha]; ring
  have := weight_sum_le_sum_abs_exponent_SU μ.1 ν.1 b σ τ _ hc
  linarith

end ArtinGaloisProofs.a12_l7n_triv7
