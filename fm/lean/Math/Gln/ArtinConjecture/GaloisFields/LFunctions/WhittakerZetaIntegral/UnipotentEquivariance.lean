import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerZetaIntegral.HessenbergDecomposition
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.UnitriangularMaps
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerZetaUnfolding
variable {x : LF} {n : ℕ}

def pr (i : Fin n) : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩

def shU (U : Matrix (Fin n) (Fin n) x.K) : Matrix (Fin n) (Fin n) x.K :=
  of fun i j => if i.val = 0 ∨ j.val = 0 then (if i = j then 1 else 0) else U (pr i) (pr j)

def v2 (v : UnipotentIndex n → x.K) : UnipotentIndex n → x.K := fun p => shU (unip v) p.1.1 p.1.2

theorem unip_v2 (v : UnipotentIndex n → x.K) : unip (v2 v) = shU (unip v) := by
  ext i j
  simp only [unip, v2, of_apply]
  by_cases hij : i = j
  · subst hij; simp [shU, pr]
  · by_cases hlt : i < j
    · simp [hij, hlt]
    · have hji : j < i := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hij)
      rw [if_neg hij, dif_neg hlt]
      unfold shU
      simp only [of_apply]
      have hji' : j.val < i.val := hji
      have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      split_ifs
      all_goals first
        | rfl
        | (exfalso; simp only [Fin.ext_iff, Fin.lt_iff_val_lt_val, pr] at *; omega)

def Lf (hn : 1 ≤ n) : Fin n := ⟨n - 1, by omega⟩

def shiftedUnipotentColumn (hn : 1 ≤ n) (v : UnipotentIndex n → x.K) : Fin n → x.K := fun i => if i.val = 0 then 0 else unip v (pr i) (Lf hn)

def Tm (hn : 1 ≤ n) (v : UnipotentIndex n → x.K) (c : Fin n → x.K) : Fin n → x.K := shU (unip v) *ᵥ c - shiftedUnipotentColumn hn v

theorem unip_last (hn : 1 ≤ n) (v : UnipotentIndex n → x.K) (j : Fin n) : unip v (Lf hn) j = if j = Lf hn then 1 else 0 := by
  unfold unip
  simp only [of_apply]
  by_cases h : Lf hn = j
  · subst h; simp
  · have : ¬ Lf hn < j := by
      rw [Fin.lt_iff_val_lt_val]; simp only [Lf]; have := j.isLt; omega
    rw [if_neg h, dif_neg this, if_neg (Ne.symm h)]

theorem cm_T (hn : 1 ≤ n) (v : UnipotentIndex n → x.K) (c : Fin n → x.K) :
    cm (n := n) (Tm hn v c) * unip v = shU (unip v) * cm c := by
  ext i j
  rw [mul_apply, mul_apply]
  have hL : (Lf hn).val + 1 = n := by simp only [Lf]; omega
  have e1 : ∀ k : Fin n, cm (n := n) (Tm hn v c) i k * unip v k j =
      (if k = Lf hn then Tm hn v c i * unip v (Lf hn) j else 0) +
        (if i.val ≠ 0 then (if k = pr i then unip v (pr i) j else 0) else 0) := by
    intro k
    unfold cm
    simp only [of_apply]
    by_cases hk : k = Lf hn
    · subst hk
      have : ¬ (i.val ≠ 0 ∧ Lf hn = pr i) := by
        rintro ⟨hi, h⟩; rw [Fin.ext_iff] at h; simp only [Lf, pr] at h; have := i.isLt; omega
      rw [if_pos hL, if_pos rfl]
      by_cases hi : i.val ≠ 0
      · rw [if_pos hi, if_neg (fun h => this ⟨hi, h⟩)]; ring
      · rw [if_neg hi]; ring
    · have hk' : ¬ (k.val + 1 = n) := fun h => hk (Fin.ext (by simp only [Lf]; omega))
      rw [if_neg hk', if_neg hk, zero_add]
      by_cases hi : i.val ≠ 0
      · rw [if_pos hi]
        by_cases hkp : k = pr i
        · subst hkp
          rw [if_pos (by simp only [pr]; omega), if_pos rfl, one_mul]
        · rw [if_neg (fun h => hkp (Fin.ext (by simp only [pr]; omega))), if_neg hkp, zero_mul]
      · have hi0 : i.val = 0 := by push_neg at hi; exact hi
        rw [if_neg hi, if_neg (by omega), zero_mul]
  simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [unip_last hn v j]
  by_cases hj : j = Lf hn
  · subst hj
    have e2 : ∀ k, shU (unip v) i k * cm (n := n) c k (Lf hn) = shU (unip v) i k * c k := fun k => by
      unfold cm; simp only [of_apply]; rw [if_pos hL]
    simp only [e2, if_true, mul_one]
    unfold Tm shiftedUnipotentColumn
    by_cases hi : i.val = 0
    · simp [hi, mulVec, dotProduct]
    · simp [hi, mulVec, dotProduct]
  · have hj' : j.val + 1 < n := by
      have := j.isLt
      have : j.val ≠ n - 1 := fun h => hj (Fin.ext (by simp only [Lf]; omega))
      omega
    simp only [if_neg hj, mul_zero, zero_add]
    have e2 : ∀ k, shU (unip v) i k * cm (n := n) c k j =
        if k = ⟨j.val + 1, hj'⟩ then shU (unip v) i ⟨j.val + 1, hj'⟩ else 0 := fun k => by
      unfold cm; simp only [of_apply]
      rw [if_neg (by omega)]
      by_cases hk : k = ⟨j.val + 1, hj'⟩
      · subst hk; simp
      · rw [if_neg (fun h => hk (Fin.ext h)), if_neg hk, mul_zero]
    simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    unfold shU
    simp only [of_apply]
    have hpj : pr (⟨j.val + 1, hj'⟩ : Fin n) = j := Fin.ext (by simp [pr])
    by_cases hi : i.val = 0
    · have : ¬ (i = ⟨j.val + 1, hj'⟩) := fun h => by rw [Fin.ext_iff] at h; simp at h; omega
      simp [hi, this]
    · simp [hi, hpj]

theorem sd_row (M : Matrix (Fin n) (Fin n) x.K) (i : Fin n) :
    (∑ j : Fin n, if i.val + 1 = j.val then M i j else 0) = if h : i.val + 1 < n then M i ⟨i.val + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro h'; exact hb (Fin.ext h'.symm)
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; have := j.isLt; omega

theorem sum_superdiagonal_eq_shift_add (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) x.K) :
    (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then U i j else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then shU U i j else 0) +
        U (pr (Lf (n := n) (by omega))) (Lf (by omega)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [sd_row]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun i : Fin (m + 2) =>
    if h : i.val + 1 < m + 2 then shU U i ⟨i.val + 1, h⟩ else 0), Fin.sum_univ_castSucc]
  have h0 : (if h : (0 : Fin (m + 2)).val + 1 < m + 2 then shU U 0 ⟨(0 : Fin (m + 2)).val + 1, h⟩ else 0) = 0 := by
    rw [dif_pos (by simp)]
    unfold shU
    simp only [of_apply, Fin.val_zero, true_or, if_true]
    rw [if_neg]
    intro h; have := congrArg Fin.val h; simp at this
  have h1 : ∀ i : Fin m, (if h : (Fin.succ (Fin.castSucc i)).val + 1 < m + 2 then
      shU U (Fin.succ (Fin.castSucc i)) ⟨(Fin.succ (Fin.castSucc i)).val + 1, h⟩ else 0) =
      (if h : (Fin.castSucc (Fin.castSucc i)).val + 1 < m + 2 then
      U (Fin.castSucc (Fin.castSucc i)) ⟨(Fin.castSucc (Fin.castSucc i)).val + 1, h⟩ else 0) := by
    intro i
    have ha : (Fin.succ (Fin.castSucc i)).val + 1 < m + 2 := by simp <;> omega
    have hb : (Fin.castSucc (Fin.castSucc i)).val + 1 < m + 2 := by simp <;> omega
    rw [dif_pos ha, dif_pos hb]
    unfold shU; simp only [of_apply]
    rw [if_neg (by simp)]
    congr 1
    all_goals (ext; simp [pr])
  simp only [h1, h0, zero_add]
  have h2 : (if h : (Fin.succ (Fin.last m)).val + 1 < m + 2 then
      shU U (Fin.succ (Fin.last m)) ⟨(Fin.succ (Fin.last m)).val + 1, h⟩ else 0) = 0 := by
    rw [dif_neg (by simp)]
  have h3 : (if h : (Fin.last (m + 1)).val + 1 < m + 2 then
      U (Fin.last (m + 1)) ⟨(Fin.last (m + 1)).val + 1, h⟩ else 0) = 0 := by
    rw [dif_neg (by simp)]
  rw [h2, h3, add_zero, add_zero]
  congr 1
  rw [dif_pos (by simp)]
  congr 1
  all_goals (ext; simp [pr, Lf])

theorem lastCoordCharacter_eq (D : Ms x) (hn : 1 ≤ n) (c : Fin n → x.K) : psiL D c = (D.ψ (c (Lf hn)) : ℂ) := by
  unfold psiL
  congr 2
  rw [Finset.sum_eq_single (Lf hn)]
  · rw [if_pos (by simp only [Lf]; omega)]
  · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext (by simp only [Lf]; omega))
  · simp

theorem shiftedUnipotent_last_row (hn : 2 ≤ n) (v : UnipotentIndex n → x.K) (k : Fin n) :
    shU (unip v) (Lf (by omega)) k = if k = Lf (by omega) then 1 else 0 := by
  unfold shU
  simp only [of_apply]
  have hL0 : (Lf (n := n) (by omega)).val ≠ 0 := by simp only [Lf]; omega
  by_cases hk0 : k.val = 0
  · have : k ≠ Lf (by omega) := fun h => by rw [Fin.ext_iff] at h; simp only [Lf] at h; omega
    rw [if_pos (Or.inr hk0), if_neg (Ne.symm this), if_neg this]
  · rw [if_neg (by push_neg; exact ⟨hL0, hk0⟩)]
    have e := unip_last (n := n) (by omega) v (pr k)
    by_cases hk : k = Lf (by omega)
    · subst hk
      rw [if_pos rfl]
      unfold unip; simp
    · rw [if_neg hk]
      unfold unip; simp only [of_apply]
      have h1 : pr (Lf (n := n) (by omega)) ≠ pr k := fun h => hk (Fin.ext (by
        rw [Fin.ext_iff] at h; simp only [pr, Lf] at h ⊢; have := k.isLt; omega))
      have h2 : ¬ pr (Lf (n := n) (by omega)) < pr k := by
        rw [Fin.lt_iff_val_lt_val]; simp only [pr, Lf]; have := k.isLt; omega
      rw [if_neg h1, dif_neg h2]

theorem Tm_apply_last (hn : 2 ≤ n) (v : UnipotentIndex n → x.K) (c : Fin n → x.K) :
    Tm (by omega) v c (Lf (by omega)) = c (Lf (by omega)) - unip v (pr (Lf (n := n) (by omega))) (Lf (by omega)) := by
  unfold Tm shiftedUnipotentColumn
  have hL0 : (Lf (n := n) (by omega)).val ≠ 0 := by simp only [Lf]; omega
  simp only [Pi.sub_apply, if_neg hL0]
  congr 1
  simp only [mulVec, dotProduct, shiftedUnipotent_last_row hn v]
  simp

theorem lastCoordCharacter_transform (D : Ms x) (hn : 2 ≤ n) (v : UnipotentIndex n → x.K) (c : Fin n → x.K) :
    psiL D (Tm (by omega) v c) =
      psiL D c * (D.ψ (-(unip v (pr (Lf (n := n) (by omega))) (Lf (by omega)))) : ℂ) := by
  rw [lastCoordCharacter_eq D (by omega), lastCoordCharacter_eq D (by omega), Tm_apply_last hn, sub_eq_add_neg, AddChar.map_add_eq_mul,
    Circle.coe_mul]

theorem unipotentCharacter_eq_mul (D : Ms x) (hn : 2 ≤ n) (v : UnipotentIndex n → x.K) :
    psiN D v = psiN D (v2 v) * (D.ψ (unip v (pr (Lf (n := n) (by omega))) (Lf (by omega))) : ℂ) := by
  unfold psiN
  rw [unip_v2, sum_superdiagonal_eq_shift_add hn, AddChar.map_add_eq_mul, Circle.coe_mul]

local instance borelSpace_of_localField : BorelSpace x.K := ⟨rfl⟩

theorem integral_comp_unipotentTransform (D : Ms x) (hn : 1 ≤ n) (v : UnipotentIndex n → x.K) (F : (Fin n → x.K) → ℂ) :
    ∫ c, F (Tm hn v c) ∂(Measure.pi fun _ : Fin n => D.dx) = ∫ c, F c ∂(Measure.pi fun _ : Fin n => D.dx) := by
  have := D.haar
  set u : x.G n := unipotentGL₂ (v2 v) with hu
  have hmp := ArtinGaloisProofs.z6swap.mv_pres D (u := u) (by rw [hu, ← ArtinGaloisProofs.IwasawaHaarMeasure.uM_eq_unipG]; exact ArtinGaloisProofs.SupercuspidalFixedPlace.uniT_uM _)
  let e : (Fin n → x.K) ≃ₜ (Fin n → x.K) :=
    { toEquiv := (ArtinGaloisProofs.z6swap.mvE u).toEquiv,
      continuous_toFun := ArtinGaloisProofs.z6swap.mv_cont _, continuous_invFun := ArtinGaloisProofs.z6swap.mv_cont _ }
  have he : (e.toMeasurableEquiv : (Fin n → x.K) → (Fin n → x.K)) = fun w => u.val *ᵥ w := rfl
  have h1 : MeasurePreserving e.toMeasurableEquiv (Measure.pi fun _ : Fin n => D.dx) (Measure.pi fun _ => D.dx) := by
    rw [he]; exact hmp
  have h2 := h1.integral_comp' (fun w => F (w - shiftedUnipotentColumn hn v))
  have e2 : ∀ c, Tm hn v c = u.val *ᵥ c - shiftedUnipotentColumn hn v := fun c => by
    unfold Tm; rw [hu, val_unipotentGL, unip_v2]
  simp only [e2]
  rw [show (fun c => F (u.val *ᵥ c - shiftedUnipotentColumn hn v)) = fun c => (fun w => F (w - shiftedUnipotentColumn hn v)) (e.toMeasurableEquiv c) from rfl,
    h2, integral_sub_right_eq_self]

theorem Hc_unip (D : Ms x) (hn : 2 ≤ n) {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hEl : IsElementaryFunction D f m Φ)
    (v : UnipotentIndex n → x.K) (g : x.G n) : CharacterTwistedIntegral₂ D Φ (unipotentGL₂ v * g) = (psiN D v)⁻¹ * CharacterTwistedIntegral₂ D Φ g := by
  have hn1 : 1 ≤ n := by omega
  unfold CharacterTwistedIntegral₂
  rw [← integral_comp_unipotentTransform D hn1 v, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_det D hn1] with c hc
  rw [Units.val_mul, val_unipotentGL, ← Matrix.mul_assoc, cm_T, lastCoordCharacter_transform D hn]
  have e1 : shU (unip v) * cm c * g.val = (unipotentGL₂ (v2 v) * mkG _ (det_cm_mul c g hc)).val := by
    rw [Units.val_mul, val_unipotentGL, unip_v2, mkGL_val, Matrix.mul_assoc]
  rw [e1, eln hEl, mkGL_val, unipotentCharacter_eq_mul D hn v, AddChar.map_neg_eq_inv, Circle.coe_inv, mul_inv]
  ring

end ArtinGaloisProofs.WhittakerZetaUnfolding
