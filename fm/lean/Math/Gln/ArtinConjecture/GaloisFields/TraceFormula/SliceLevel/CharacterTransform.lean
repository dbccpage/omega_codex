import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.UnipotentCommutation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {N r : ℕ}

theorem emb_mul (hrN : r ≤ N) (x p : RamanujanSelberg.G k r) : emb N r (x * p) = emb N r x * emb N r p := by
  apply Units.ext
  rw [Units.val_mul, emb_def, emb_def, emb_def, unitOfMatrix_val _ (isUnit_Mb hrN _), unitOfMatrix_val _ (isUnit_Mb hrN _),
    unitOfMatrix_val _ (isUnit_Mb hrN _), Units.val_mul, upperLeftBlockMatrix_mul hrN]

theorem emb_conj (hr : 2 * r ≤ N) (p : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    emb N r p * uB g N r b = uB g N r (sig g N r hr p b) * emb N r p := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, emb_def, uB_eq_un_Um, uB_eq_un_Um, unitOfMatrix_val _ (isUnit_Mb (by omega) _), unitOfMatrix_val _ (isUnit_sliceUnipotentMatrix _ _ _ _),
    unitOfMatrix_val _ (isUnit_sliceUnipotentMatrix _ _ _ _), Mb_mul_Um_eq_Um_mul_Mb hr]

theorem sig_inv (hr : 2 * r ≤ N) (p : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    sig g N r hr p⁻¹ (sig g N r hr p b) = b := by
  refine Prod.ext rfl (funext fun q => ?_)
  simp only [sig]
  by_cases h : q.1.1.val < r
  · rw [dif_pos h]
    have e1 : ∀ m : Fin r, (sig g N r hr p b).2 ⟨(⟨m.val, by omega⟩, q.1.2), index_cond_of_pair hr q m⟩ =
        ∑ l : Fin r, p.val m l * b.2 ⟨(⟨l.val, by omega⟩, q.1.2), index_cond_of_pair hr q l⟩ := by
      intro m; simp only [sig, dif_pos m.2]
    simp only [sig] at e1
    simp_rw [e1, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [Finset.sum_eq_single ⟨q.1.1.val, h⟩ (fun l _ hl => by
      rw [one_apply, if_neg (fun e => hl e.symm), zero_mul]) (by simp), one_apply, if_pos rfl, one_mul]
  · rw [dif_neg h, dif_neg h]

theorem index_cond_at_rank (hr : 2 * r ≤ N) (h1 : 1 ≤ r) (m : Fin r) :
    (⟨m.val, by omega⟩ : Fin N) < ⟨r, by omega⟩ ∧ ¬ r < r ∧ ¬ N - r ≤ m.val ∧ ¬ (r ≤ m.val ∧ r < N - r) := by
  refine ⟨?_, by omega, by omega, by omega⟩
  rw [Fin.lt_def]; simp only; omega

def zq (hr : 2 * r ≤ N) (h1 : 1 ≤ r) (m : Fin r) : QL.OffBlockIndex N r := ⟨(⟨m.val, by omega⟩, ⟨r, by omega⟩), index_cond_at_rank hr h1 m⟩

def yv (hr : 2 * r ≤ N) (h1 : 1 ≤ r) (p : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) : RamanujanSelberg.Ad k :=
  ∑ m : Fin r, (p.val - 1) ⟨r - 1, by omega⟩ m * b.2 (zq hr h1 m)

theorem sum_sig (hr : 2 * r ≤ N) (h1 : 1 ≤ r) (p : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    (∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then SliceUnipotentMatrix g N r (sig g N r hr p b) i j else 0) =
      (∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then SliceUnipotentMatrix g N r b i j else 0) + yv hr h1 p b := by
  have key : ∀ i j : Fin N, (if i.val + 1 = j.val then SliceUnipotentMatrix g N r (sig g N r hr p b) i j else 0) =
      (if i.val + 1 = j.val then SliceUnipotentMatrix g N r b i j else 0) + (if i.val + 1 = r ∧ j.val = r then yv hr h1 p b else 0) := by
    intro i j
    by_cases e : i.val + 1 = j.val
    · rw [if_pos e, if_pos e]
      by_cases hi : r ≤ i.val
      · rw [U_high hr p b hi, if_neg (show ¬ (i.val + 1 = r ∧ j.val = r) by omega), add_zero]
      by_cases hj : j.val < r
      · rw [U_low _ hj, U_low _ hj, if_neg (show ¬ (i.val + 1 = r ∧ j.val = r) by omega), add_zero]
      have hrN' : r < N := by omega
      rw [if_pos (show i.val + 1 = r ∧ j.val = r by omega), U_sig hr p b (by omega) (by omega), U_col hr b (by omega) (by omega)]
      obtain rfl : j = ⟨r, hrN'⟩ := Fin.ext (by simp only; omega)
      have hi1 : i.val = r - 1 := by omega
      simp only [yv, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have e2 : ∑ m : Fin r, (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨r - 1, by omega⟩ m * b.2 (zq hr h1 m) =
          b.2 ⟨(i, ⟨r, hrN'⟩), index_cond_of_lt_of_le hr (l := i) (j := ⟨r, hrN'⟩) (by omega) (le_refl r)⟩ := by
        rw [Finset.sum_eq_single ⟨r - 1, by omega⟩ (fun m _ hm => by rw [one_apply, if_neg (Ne.symm hm), zero_mul])
          (by simp), one_apply, if_pos rfl, one_mul]
        exact congrArg b.2 (Subtype.ext (Prod.ext (Fin.ext (show r - 1 = i.val by omega)) rfl))
      rw [e2]
      have e3 : ∑ m : Fin r, p.val ⟨i.val, by omega⟩ m * SliceUnipotentMatrix g N r b ⟨m.val, by omega⟩ ⟨r, by omega⟩ =
          ∑ m : Fin r, p.val ⟨r - 1, by omega⟩ m * b.2 (zq hr h1 m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [U_col hr b (by simp only; omega) (by simp)]
        have hx : (⟨i.val, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext hi1
        rw [hx]
        rfl
      rw [e3]; abel
    · rw [if_neg e, if_neg e, if_neg (show ¬ (i.val + 1 = r ∧ j.val = r) by omega), add_zero]
  simp_rw [key, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨r - 1, by omega⟩ (fun i _ hi => Finset.sum_eq_zero fun j _ => by
      rw [if_neg (fun c => hi (Fin.ext (by simp only; omega)))]) (by simp)]
  rw [Finset.sum_eq_single ⟨r, by omega⟩ (fun j _ hj => by rw [if_neg (fun c => hj (Fin.ext (by simp only; omega)))])
    (by simp), if_pos ⟨by simp only; omega, rfl⟩]

theorem chi_sig (hr : 2 * r ≤ N) (h1 : 1 ≤ r) (p : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    (g.Z N).χ (uB g N r (sig g N r hr p b)) = (g.Z N).χ (uB g N r b) * (g.Z N).ψ (yv hr h1 p b) := by
  simp only [Fix.χ, uB_eq_un_Um, unitOfMatrix_val _ (isUnit_sliceUnipotentMatrix _ _ _ _)]
  rw [sum_sig hr h1 p b, AddChar.map_add_eq_mul, Circle.coe_mul]

end ArtinGaloisProofs.SliceLevelBound
