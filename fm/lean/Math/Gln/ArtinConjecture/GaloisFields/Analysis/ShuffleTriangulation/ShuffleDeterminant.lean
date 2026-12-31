import Gln.ArtinConjecture.GaloisFields.Analysis.ShuffleTriangulation.SimplexCoordinates

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace ArtinGaloisProofs.z6tri

def piA (q q' : ℕ) (A : Finset ℕ) : Equiv.Perm (Fin (q + q')) :=
  if hA : A ∈ powersetCard q (range (q + q')) then
    Equiv.ofBijective (fun m => ⟨shuffleIndex q A m, shuffleIndex_lt hA m.2⟩)
      (Finite.injective_iff_bijective.1 fun m m' h =>
        Fin.ext (shuffleIndex_inj hA m.2 m'.2 (congrArg Fin.val h)))
  else Equiv.refl _

theorem shufflePerm_val₂ {q q' : ℕ} {A : Finset ℕ} (hA : A ∈ powersetCard q (range (q + q')))
    (m : Fin (q + q')) : (piA q q' A m).val = shuffleIndex q A m := by
  simp [piA, hA]

theorem sign_eq_signAux {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : σ = 1 := by
      have : Subsingleton (Fin n) := by interval_cases n <;> infer_instance
      exact Subsingleton.elim _ _
    subst this; simp [Equiv.Perm.signAux_one]
  · let s : Equiv.Perm (Fin n) →* ℤˣ :=
      ⟨⟨Equiv.Perm.signAux, Equiv.Perm.signAux_one n⟩, Equiv.Perm.signAux_mul⟩
    have hs : Function.Surjective s := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, Equiv.Perm.signAux_one n⟩
      · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, Equiv.Perm.signAux_swap ?_⟩
        simp [Fin.ext_iff]
    have := Equiv.Perm.eq_sign_of_surjective_hom hs
    rw [← this]; rfl

def cnt (q q' : ℕ) (A : Finset ℕ) : ℕ :=
  ((Finset.range (q + q') \ A) ×ˢ A |>.filter fun s => s.1 < s.2).card

theorem inv_iff {q q' : ℕ} {A : Finset ℕ} (hA : A ∈ powersetCard q (range (q + q')))
    {a b : Fin (q + q')} (hab : b < a) :
    piA q q' A a ≤ piA q q' A b ↔ (a.val ∈ A ∧ b.val ∉ A) := by
  rw [Fin.le_def, shufflePerm_val₂ hA, shufflePerm_val₂ hA]
  have hab' : b.val < a.val := hab
  by_cases ha : a.val ∈ A <;> by_cases hb : b.val ∈ A
  · rw [show shuffleIndex q A a = cA A a from if_pos ha, show shuffleIndex q A b = cA A b from if_pos hb]
    have := cA_lt_cA_of_mem hb hab'
    constructor
    · intro h; omega
    · rintro ⟨-, h⟩; exact absurd hb h
  · rw [show shuffleIndex q A a = cA A a from if_pos ha, show shuffleIndex q A b = q + bC A b from if_neg hb]
    constructor
    · intro _; exact ⟨ha, hb⟩
    · intro _; have := cA_lt_left_of_mem hA ha; omega
  · rw [show shuffleIndex q A a = q + bC A a from if_neg ha, show shuffleIndex q A b = cA A b from if_pos hb]
    constructor
    · intro h; have := cA_lt_left_of_mem hA hb; omega
    · rintro ⟨h, -⟩; exact absurd h ha
  · rw [show shuffleIndex q A a = q + bC A a from if_neg ha, show shuffleIndex q A b = q + bC A b from if_neg hb]
    constructor
    · intro h; have := bC_lt_bC_of_notMem hb hab'; omega
    · rintro ⟨h, -⟩; exact absurd h ha

theorem sign_shufflePerm {q q' : ℕ} {A : Finset ℕ} (hA : A ∈ powersetCard q (range (q + q'))) :
    ((Equiv.Perm.sign (piA q q' A) : ℤ) : ℝ) = (-1) ^ cnt q q' A := by
  have hcard : ((Equiv.Perm.finPairsLT (q + q')).filter
      fun x => piA q q' A x.1 ≤ piA q q' A x.2).card = cnt q q' A := by
    unfold cnt
    refine Finset.card_bij (fun x _ => (x.2.val, x.1.val)) ?_ ?_ ?_
    · intro x hx
      rw [mem_filter, Equiv.Perm.mem_finPairsLT] at hx
      have h2 := (inv_iff hA hx.1).1 hx.2
      simp only [mem_filter, mem_product, mem_sdiff, mem_range]
      exact ⟨⟨⟨x.2.2, h2.2⟩, h2.1⟩, hx.1⟩
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact Sigma.ext (Fin.ext h.2) (heq_of_eq (Fin.ext h.1))
    · intro s hs
      simp only [mem_filter, mem_product, mem_sdiff, mem_range] at hs
      obtain ⟨⟨⟨hs1, hs1A⟩, hs2A⟩, hlt⟩ := hs
      have hs2 : s.2 < q + q' := mem_range.1 ((mem_powersetCard.1 hA).1 hs2A)
      refine ⟨⟨⟨s.2, hs2⟩, ⟨s.1, hs1⟩⟩, ?_, rfl⟩
      rw [mem_filter, Equiv.Perm.mem_finPairsLT]
      exact ⟨hlt, (inv_iff hA hlt).2 ⟨hs2A, hs1A⟩⟩
  rw [sign_eq_signAux]
  unfold Equiv.Perm.signAux
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
  simp

def PermLinearMap {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' (σ.permMatrix ℝ)

theorem permLinearMap_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (m : Fin n) :
    PermLinearMap σ z m = z (σ m) := by
  simp [PermLinearMap, Matrix.toLin'_apply, Equiv.Perm.permMatrix, Matrix.mulVec, dotProduct,
    PEquiv.toMatrix_apply]

theorem permLinearMap_det {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    LinearMap.det (PermLinearMap σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  rw [PermLinearMap, LinearMap.det_toLin', Matrix.det_permutation]

def BlockUpperOnesMap (q q' : ℕ) : (Fin (q + q') → ℝ) →ₗ[ℝ] (Fin (q + q') → ℝ) :=
  ((SplitCoordinatesEquiv q q').symm : _ →ₗ[ℝ] _) ∘ₗ (LinearMap.prodMap (UpperOnesLinearMap q) (UpperOnesLinearMap q')) ∘ₗ
    ((SplitCoordinatesEquiv q q').symm.symm : _ →ₗ[ℝ] _)

theorem det_Ul_eq_one (q q' : ℕ) : LinearMap.det (BlockUpperOnesMap q q') = 1 := by
  rw [BlockUpperOnesMap, LinearMap.det_conj, LinearMap.det_prodMap, det_Tl_eq_one, det_Tl_eq_one, one_mul]

def wv (q q' : ℕ) (A : Finset ℕ) (k : Fin (q + q')) : (Fin q → ℝ) × (Fin q' → ℝ) :=
  (cornerSimplexVertex q (A.filter (· < k.val + 1)).card, cornerSimplexVertex q' (k.val + 1 - (A.filter (· < k.val + 1)).card))

def ShuffleLinearMap₂ (q q' : ℕ) (A : Finset ℕ) : (Fin (q + q') → ℝ) →ₗ[ℝ] (Fin q → ℝ) × (Fin q' → ℝ) :=
  ∑ k, (LinearMap.proj k).smulRight (wv q q' A k)

theorem Sl_apply {q q' : ℕ} (A : Finset ℕ) (u : Fin (q + q') → ℝ) : ShuffleLinearMap₂ q q' A u = shuffleMap q q' A u := by
  simp [ShuffleLinearMap₂, shuffleMap, wv, LinearMap.sum_apply]

def ShuffleLinearMap (q q' : ℕ) (A : Finset ℕ) : (Fin (q + q') → ℝ) →ₗ[ℝ] (Fin (q + q') → ℝ) :=
  ((SplitCoordinatesEquiv q q').symm : _ →ₗ[ℝ] _) ∘ₗ ShuffleLinearMap₂ q q' A

theorem JL_Ml_eq_shuffleMap {q q' : ℕ} (A : Finset ℕ) (u : Fin (q + q') → ℝ) : SplitCoordinatesEquiv q q' (ShuffleLinearMap q q' A u) = shuffleMap q q' A u := by
  simp [ShuffleLinearMap, Sl_apply]

theorem perm_U_M {q q' : ℕ} {A : Finset ℕ} (hA : A ∈ powersetCard q (range (q + q'))) :
    PermLinearMap (piA q q' A) ∘ₗ BlockUpperOnesMap q q' ∘ₗ ShuffleLinearMap q q' A = UpperOnesLinearMap (q + q') := by
  apply LinearMap.ext; intro u; funext m
  simp only [LinearMap.comp_apply, permLinearMap_apply]
  have hU : BlockUpperOnesMap q q' (ShuffleLinearMap q q' A u) = (SplitCoordinatesEquiv q q').symm (UpperOnesLinearMap q (shuffleMap q q' A u).1, UpperOnesLinearMap q' (shuffleMap q q' A u).2) := by
    simp [BlockUpperOnesMap, ShuffleLinearMap, Sl_apply]
  rw [hU, JL_symm_apply]
  have hm := merge hA u m.2
  have hv : UpperOnesLinearMap (q + q') u m = ExtendByZeroNat₂ (UpperOnesLinearMap (q + q') u) m := by simp [ExtendByZeroNat₂]
  rw [hv, ← hm, ← shufflePerm_val₂ hA m]
  beta_reduce
  generalize piA q q' A m = r
  unfold ConcatenatedTailSums
  have hlt := r.isLt
  split_ifs with h1
  · simp [ExtendByZeroNat₂, h1]
  · simp only [ExtendByZeroNat₂]
    rw [dif_pos (by omega)]

theorem det_Ml_eq_neg_one_pow {q q' : ℕ} {A : Finset ℕ} (hA : A ∈ powersetCard q (range (q + q'))) :
    LinearMap.det (ShuffleLinearMap q q' A) = (-1 : ℝ) ^ cnt q q' A := by
  have h := congrArg LinearMap.det (perm_U_M hA)
  rw [LinearMap.det_comp, LinearMap.det_comp, permLinearMap_det, det_Ul_eq_one, det_Tl_eq_one, one_mul, sign_shufflePerm hA] at h
  have h2 : ((-1 : ℝ) ^ cnt q q' A) * ((-1 : ℝ) ^ cnt q q' A) = 1 := by
    rw [← mul_pow]; simp
  calc LinearMap.det (ShuffleLinearMap q q' A) = ((-1 : ℝ) ^ cnt q q' A) * ((-1 : ℝ) ^ cnt q q' A) *
        LinearMap.det (ShuffleLinearMap q q' A) := by rw [h2, one_mul]
    _ = (-1 : ℝ) ^ cnt q q' A := by rw [mul_assoc, h, mul_one]

end ArtinGaloisProofs.z6tri
end
