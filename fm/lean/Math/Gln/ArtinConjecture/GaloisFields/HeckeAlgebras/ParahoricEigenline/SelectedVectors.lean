import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.Eigenvalues
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.UnramifiedCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ} {p : ℕ} [Fact p.Prime]

def uniformizerValueMultiset {i : ℕ} (ϖ : x.Kˣ) (A : Fin i → x.K →*₀ ℂ) : Multiset ℂ := Finset.univ.val.map fun k => A k ϖ

def eP (m : ℕ) (j : ℕ) : ℝ := (j : ℝ) * (j - 1) / 2 - j * m
def eM (j : ℕ) : ℝ := (j : ℝ) * (j + 1) / 2

theorem half (q : ℝ) (hq : 0 ≤ q) (k : ℕ) : q ^ ((k : ℝ) / 2) = Real.sqrt q ^ k := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq]; ring_nf

theorem pow_eP_mul_sqrt_pow_eq_one {i m j : ℕ} (hi : i = m + 1) (hj : j ≤ i) (x : LocalCorrespondence.LF) :
    (((x.q : ℝ) ^ eP m j : ℝ) : ℂ) * ((x.q : ℂ) ^ (j * m) *
      ((Real.sqrt (x.q : ℝ) : ℂ) ^ (j * (i - j)) / (Real.sqrt (x.q : ℝ) : ℂ) ^ (j * m))) = 1 := by
  have hq : (0 : ℝ) < x.q := by exact_mod_cast lt_trans Nat.zero_lt_one (one_lt_q x)
  have hs : Real.sqrt (x.q : ℝ) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have e1 : eP m j = ((j * (j - 1) : ℕ) : ℝ) / 2 - ((2 * (j * m) : ℕ) : ℝ) / 2 := by
    rcases j with _ | j
    · simp [eP]
    · simp only [eP, Nat.add_sub_cancel]; push_cast; ring
  have key : (x.q : ℝ) ^ eP m j * ((x.q : ℝ) ^ (j * m) *
      (Real.sqrt (x.q : ℝ) ^ (j * (i - j)) / Real.sqrt (x.q : ℝ) ^ (j * m))) = 1 := by
    rw [e1, Real.rpow_sub hq, half _ hq.le, half _ hq.le]
    rw [pow_mul (Real.sqrt (x.q : ℝ)) 2 (j * m), Real.sq_sqrt hq.le]
    have h2 : Real.sqrt (x.q : ℝ) ^ (j * (j - 1)) * Real.sqrt (x.q : ℝ) ^ (j * (i - j)) = Real.sqrt (x.q : ℝ) ^ (j * m) := by
      rw [← pow_add, ← Nat.mul_add]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · congr 2; omega
    field_simp
    linear_combination h2
  exact_mod_cast key

theorem pow_eM_mul_sqrt_pow_eq_pow {i m j : ℕ} (hi : i = m + 1) (hj : j ≤ m) (x : LocalCorrespondence.LF) :
    (((x.q : ℝ) ^ eM j : ℝ) : ℂ) * ((Real.sqrt (x.q : ℝ) : ℂ) ^ (j * (m - j)) * (Real.sqrt (x.q : ℝ) : ℂ) ^ (j * i)) =
      (x.q : ℂ) ^ (i * j) := by
  have hq : (0 : ℝ) < x.q := by exact_mod_cast lt_trans Nat.zero_lt_one (one_lt_q x)
  have key : (x.q : ℝ) ^ eM j * (Real.sqrt (x.q : ℝ) ^ (j * (m - j)) * Real.sqrt (x.q : ℝ) ^ (j * i)) = (x.q : ℝ) ^ (i * j) := by
    rw [show eM j = ((j * (j + 1) : ℕ) : ℝ) / 2 by simp only [eM]; push_cast; ring, half _ hq.le]
    conv_rhs => rw [← Real.sq_sqrt hq.le]
    rw [← pow_add, ← pow_add, ← pow_mul]
    congr 1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    subst hi; rw [Nat.add_sub_cancel_left]; ring
  exact_mod_cast key

theorem split_iff {j : ℕ} {q c E : ℂ} :
    (-1 : ℂ) ^ j * q * c = (-1 : ℂ) ^ j * E ↔ q * c = E := by
  rw [mul_assoc]; exact mul_right_inj' (pow_ne_zero _ (by norm_num))

theorem eq_esymm_uniformizerValues_iff {i j : ℕ} (hi : i = n - i + 1) (hj : j ≤ i) (ϖ : x.Kˣ) (A : Fin i → x.K →*₀ ℂ) (c : ℂ) :
    (-1 : ℂ) ^ j * (((x.q : ℝ) ^ eP (n - i) j : ℝ) : ℂ) * c = (-1 : ℂ) ^ j * (uniformizerValueMultiset ϖ A).esymm j ↔
      c = (x.q : ℂ) ^ (j * (n - i)) * chP (n := n) ϖ i A j := by
  rw [split_iff]
  have h := pow_eP_mul_sqrt_pow_eq_one hi hj x
  simp only [chP, uniformizerValueMultiset]
  constructor
  · intro e; rw [← e]; linear_combination -c * h
  · intro e; rw [e]; linear_combination (Finset.univ.val.map fun k => A k (ϖ : x.K)).esymm j * h

theorem cm_iff {i j : ℕ} (hi : i = n - i + 1) (hj : j ≤ n - i) (ϖ : x.Kˣ) (B : Fin (n - i) → x.K →*₀ ℂ) (c : ℂ) :
    (-1 : ℂ) ^ j * (((x.q : ℝ) ^ eM j : ℝ) : ℂ) * c = (-1 : ℂ) ^ j * (uniformizerValueMultiset ϖ B).esymm j ↔
      (x.q : ℂ) ^ (i * j) * c = chM ϖ i B j := by
  rw [split_iff]
  have h := pow_eM_mul_sqrt_pow_eq_pow hi hj x
  simp only [chM, uniformizerValueMultiset]
  have hq : (((x.q : ℝ) ^ eM j : ℝ) : ℂ) ≠ 0 := fun e => by
    rw [e, zero_mul] at h; exact pow_ne_zero _ (q_ne x) h.symm
  constructor
  · intro e; rw [← h, ← e]; ring
  · intro e
    refine mul_left_cancel₀ (pow_ne_zero (i * j) (q_ne x)) ?_
    rw [show (x.q : ℂ) ^ (i * j) * ((((x.q : ℝ) ^ eM j : ℝ) : ℂ) * c) = (((x.q : ℝ) ^ eM j : ℝ) : ℂ) * ((x.q : ℂ) ^ (i * j) * c) by ring,
      e, ← h]
    ring

def SelectedSpanningSet (σ : LocalCorrespondence.Irr x n) (ι : Ql p ≃+* ℂ) (i : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) : Set σ.V :=
  {v | v ∈ InvertiblePartEigenspace σ i 1 ϖ χ ∧ ∃ cp cm : ℕ → ℂ,
    RootsCong ι (x.q : ℝ) i (eP (n - i)) cp 1 ∧ RootsCong ι (x.q : ℝ) (n - i) eM cm (-1) ∧
    (∀ j, 1 ≤ j → j ≤ i → GEv (hkJ σ i χ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ)) (cp j) v) ∧
    (∃ cz : ℂ, cz ≠ 0 ∧ GEv (centralBlockOperator σ i ϖ) cz v ∧
      ∀ j, 1 ≤ j → j ≤ n - i → GEv (hkJ σ i χ (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ * ArtinGalois.CyclicBaseChangeInputs.lm i j ϖ)) (cz * cm j) v) ∧ cp 0 = 1 ∧ cm 0 = 1}

def Good (ι : Ql p ≃+* ℂ) (ϖ : x.Kˣ) (i : ℕ) (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) : Prop :=
  (∀ k, ‖ι.symm (A k (ϖ : x.K)) - 1‖ < 1) ∧ ∀ k, ‖ι.symm (B k (ϖ : x.K)) + 1‖ < 1

theorem exists_pair_of_mem_selectedSpanningSet {σ : LocalCorrespondence.Irr x n} {ι : Ql p ≃+* ℂ} {i : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hi : i = n - i + 1) (hin : i ≤ n)
    (hχ : IsChi 1 ϖ χ)
    (F1 : Set.InjOn (fun v => (Submodule.Quotient.mk v : Jac σ i)) (InvertiblePartEigenspace σ i 1 ϖ χ))
    (F2 : (fun v => (Submodule.Quotient.mk v : Jac σ i)) '' (InvertiblePartEigenspace σ i 1 ϖ χ) = (JacquetModuleEigenspace σ i χ : Set (Jac σ i)))
    (F3 : ∀ l v, Pos i ϖ l → (Submodule.Quotient.mk (star σ i l v) : Jac σ i) = (idx i l : ℂ) • Submodule.Quotient.mk (σ.π l v))
    {v : σ.V} (h : v ∈ SelectedSpanningSet σ ι i ϖ χ) :
    ∃ A B, IsPair χ i A B ∧ Good ι ϖ i A B ∧ (Submodule.Quotient.mk v : Jac σ i) ∈ JacquetGenEigenspace σ ϖ χ i A B := by
  obtain ⟨hv, cp, cm, ⟨α, hα, hα'⟩, ⟨β, hβ, hβ'⟩, hp, ⟨cz, hz, hG, hm⟩, -, -⟩ := h
  have hα0 : ∀ k, ‖ι.symm (α k) - 1‖ < 1 := fun k => by simpa using hα k
  have hβ0 : ∀ k, ‖ι.symm (β k) + 1‖ < 1 := fun k => by simpa using hβ k
  let A : Fin i → x.K →*₀ ℂ := fun k => unr (Units.mk0 (α k) (cong_ne_zero ι (hα0 k)))
  let B : Fin (n - i) → x.K →*₀ ℂ := fun k => ram χ (Units.mk0 (β k) (cong_ne_zero' ι (hβ0 k)))
  have hA : ∀ k, A k (ϖ : x.K) = α k := fun k => unr_unif _ hχ.1
  have hB : ∀ k, B k (ϖ : x.K) = β k := fun k => ram_unif _ hχ.1 hχ.2.1
  have vA : uniformizerValueMultiset ϖ A = Finset.univ.val.map α := Multiset.map_congr rfl fun k _ => hA k
  have vB : uniformizerValueMultiset ϖ B = Finset.univ.val.map β := Multiset.map_congr rfl fun k _ => hB k
  refine ⟨A, B, ⟨fun k u hu => unr_unit _ hu, fun k u hu => ram_unit χ _ hu⟩,
    ⟨fun k => by rw [hA]; exact hα0 k, fun k => by rw [hB]; exact hβ0 k⟩, Submodule.subset_span ⟨?_, ?_, ?_⟩⟩
  · rw [← SetLike.mem_coe, ← F2]; exact ⟨v, hv, rfl⟩
  · intro j hj1 hj
    have hM : IsBlockPositivePredicate (n := n) i (pz j) := fun a b ha hb hp' => by simp only [pz] at hp' ⊢; omega
    have := hp j hj1 hj
    rw [(eq_esymm_uniformizerValues_iff hi hj ϖ A (cp j)).1 (by rw [vA]; exact hα' j hj), lp_eq, ← Nat.cast_pow, ← idx_lp hj hin hχ.1,
      J1 hχ le_rfl F1 F3 hv hM] at this
    rw [lp_eq, show hkQ σ i χ (dg ϖ (pz j)) = ⇑(LeviHeckeOnJacquet σ i χ hχ.1 (pz j)) from funext (heckeOnJacquet_eq_leviHeckeOnJacquet hχ.1 _)]
    exact this
  · intro j hj1 hj
    rw [← (cm_iff hi hj ϖ B (cm j)).1 (by rw [vB]; exact hβ' j hj)]
    exact (J3 hχ le_rfl F1 F2 F3 hv (by omega) hz hG (cm j)).1 (hm j hj1 hj)

theorem jacquetGenEigenspace_le_map_span_selected {σ : LocalCorrespondence.Irr x n} {ι : Ql p ≃+* ℂ} {i : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hi : i = n - i + 1) (hin : i ≤ n)
    (hχ : IsChi 1 ϖ χ)
    (F1 : Set.InjOn (fun v => (Submodule.Quotient.mk v : Jac σ i)) (InvertiblePartEigenspace σ i 1 ϖ χ))
    (F2 : (fun v => (Submodule.Quotient.mk v : Jac σ i)) '' (InvertiblePartEigenspace σ i 1 ϖ χ) = (JacquetModuleEigenspace σ i χ : Set (Jac σ i)))
    (F3 : ∀ l v, Pos i ϖ l → (Submodule.Quotient.mk (star σ i l v) : Jac σ i) = (idx i l : ℂ) • Submodule.Quotient.mk (σ.π l v))
    {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ} (hG : Good ι ϖ i A B) :
    JacquetGenEigenspace σ ϖ χ i A B ≤ (Submodule.span ℂ (SelectedSpanningSet σ ι i ϖ χ)).map (JacquetKernel σ i).mkQ := by
  refine Submodule.span_le.2 ?_
  rintro y ⟨hy, h1, h2⟩
  rw [← SetLike.mem_coe, ← F2] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨v, Submodule.subset_span ⟨hv, fun j => (x.q : ℂ) ^ (j * (n - i)) * chP (n := n) ϖ i A j,
    fun j => chM ϖ i B j / (x.q : ℂ) ^ (i * j), ⟨fun k => A k ϖ, fun k => by simpa using hG.1 k, fun j hj => ?_⟩,
    ⟨fun k => B k ϖ, fun k => by simpa using hG.2 k, fun j hj => ?_⟩, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact (eq_esymm_uniformizerValues_iff hi hj ϖ A _).2 rfl
  · exact (cm_iff hi hj ϖ B _).2 (mul_div_cancel₀ _ (pow_ne_zero _ (q_ne x)))
  · intro j hj1 hj
    have hM : IsBlockPositivePredicate (n := n) i (pz j) := fun a b ha hb hp' => by simp only [pz] at hp' ⊢; omega
    have := h1 j hj1 hj
    rw [lp_eq, show hkQ σ i χ (dg ϖ (pz j)) = ⇑(LeviHeckeOnJacquet σ i χ hχ.1 (pz j)) from funext (heckeOnJacquet_eq_leviHeckeOnJacquet hχ.1 _)] at this
    show GEv _ ((x.q : ℂ) ^ (j * (n - i)) * _) v
    rw [lp_eq, ← Nat.cast_pow, ← idx_lp hj hin hχ.1, J1 hχ le_rfl F1 F3 hv hM]
    exact this
  · have hz : chP (n := n) ϖ i A i ≠ 0 := by
      have hp : (Finset.univ.val.map fun k => A k (ϖ : x.K)).esymm i = ∏ k, A k (ϖ : x.K) := by
        rw [Finset.esymm_map_val]
        rw [show Finset.univ.powersetCard i = {(Finset.univ : Finset (Fin i))} by
          simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin i))]
        simp
      have hs : (Real.sqrt (x.q : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast lt_trans Nat.zero_lt_one (one_lt_q x)))
      rw [chP, hp]
      exact mul_ne_zero (div_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hs))
        (Finset.prod_ne_zero_iff.2 fun k _ => cong_ne_zero ι (hG.1 k))
    have hzG : GEv (centralBlockOperator σ i ϖ) ((x.q : ℂ) ^ (i * (n - i)) * chP (n := n) ϖ i A i) v := by
      have := h1 i (by omega) le_rfl
      rw [lp_eq, show hkQ σ i χ (dg ϖ (pz i)) = ⇑(LeviHeckeOnJacquet σ i χ hχ.1 (pz i)) from funext (heckeOnJacquet_eq_leviHeckeOnJacquet hχ.1 _),
        ← (J2 hχ le_rfl F1 F3 hv _).2, idx_lp le_rfl hin hχ.1, Nat.cast_pow] at this
      exact this
    refine ⟨_, mul_ne_zero (pow_ne_zero _ (q_ne x)) hz, hzG, fun j hj1 hj => ?_⟩
    refine (J3 hχ le_rfl F1 F2 F3 hv (by omega) (mul_ne_zero (pow_ne_zero _ (q_ne x)) hz) hzG _).2 ?_
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (q_ne x))]
    exact h2 j hj1 hj
  · simp [chP, Multiset.esymm]
  · simp [chM, Multiset.esymm]
