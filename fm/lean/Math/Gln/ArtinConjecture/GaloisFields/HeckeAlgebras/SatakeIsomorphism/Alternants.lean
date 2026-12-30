import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.DoubleCosetSum
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_satake
open Equiv

variable {N : ℕ}

def NZt (t : Fin N → ℂ) : Prop := ∀ i, t i ≠ 0

theorem alternant_eq_sum_perm_columns (l : Fin N → ℤ) (t : Fin N → ℂ) :
    ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL l t = ∑ σ : Perm (Fin N), ((σ.sign : ℤ) : ℂ) * ∏ j, t (σ j) ^ (l j + N - 1 - j.val) := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL
  rw [← det_transpose, det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

theorem alt_sym {ι : Type} (J : Finset ι) (c : ι → ℂ) (a : ι → Fin N → ℤ) (P : (Fin N → ℂ) → ℂ)
    (hsym : ∀ t, NZt t → ∀ σ : Perm (Fin N), P (t ∘ σ) = P t)
    (hP : ∀ t, NZt t → P t = ∑ h ∈ J, c h * ∏ i, t i ^ a h i) (t : Fin N → ℂ) (ht : NZt t) :
    P t * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL 0 t = ∑ h ∈ J, c h * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL (a h) t := by
  simp only [alternant_eq_sum_perm_columns, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← hsym t ht σ, hP (t ∘ σ) (fun i => ht (σ i)), sum_mul]
  refine sum_congr rfl fun h _ => ?_
  have e : ∀ j, t (σ j) ^ (a h j + N - 1 - j.val) = t (σ j) ^ a h j * t (σ j) ^ ((0 : Fin N → ℤ) j + N - 1 - j.val) :=
    fun j => by rw [← zpow_add₀ (ht _)]; congr 1; simp only [Pi.zero_apply]; ring
  simp only [Function.comp, e, prod_mul_distrib]; ring

theorem alternant_dotAction_perm (a : Fin N → ℤ) (π : Perm (Fin N)) (t : Fin N → ℂ) :
    ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL (fun i => a (π i) + ((N : ℤ) - 1 - (π i).val) - ((N : ℤ) - 1 - i.val)) t =
      ((π.sign : ℤ) : ℂ) * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL a t := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL
  rw [← det_permute]
  congr 1; ext i j
  simp only [submatrix_apply, of_apply, id]
  congr 1; ring

theorem alternant_eq_zero_of_shifted_eq (a : Fin N → ℤ) {i j : Fin N} (hij : i ≠ j)
    (h : a i + ((N : ℤ) - 1 - i.val) = a j + ((N : ℤ) - 1 - j.val)) (t : Fin N → ℂ) : ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL a t = 0 := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL
  refine det_zero_of_row_eq hij (funext fun x => ?_)
  simp only [of_apply]; congr 1; linarith

theorem sa_gap (f : Fin N → ℤ) (h : StrictAnti f) : ∀ d : ℕ, ∀ i j : Fin N, j.val = i.val + d → f j + d ≤ f i := by
  intro d
  induction d with
  | zero => intro i j e; have : j = i := Fin.ext (by simpa using e); subst this; simp
  | succ d ih =>
    intro i j e
    have hj : j.val - 1 < N := by omega
    have h1 := ih i ⟨j.val - 1, hj⟩ (by simp; omega)
    have h2 : f j < f ⟨j.val - 1, hj⟩ := h (show (⟨j.val - 1, hj⟩ : Fin N) < j from by
      show j.val - 1 < j.val; omega)
    push_cast; linarith

def shiftedExponentSort (a : Fin N → ℤ) : Perm (Fin N) := Tuple.sort (-fun i => a i + ((N : ℤ) - 1 - i.val))
def kap (a : Fin N → ℤ) : Fin N → ℤ :=
  fun i => a (shiftedExponentSort a i) + ((N : ℤ) - 1 - (shiftedExponentSort a i).val) - ((N : ℤ) - 1 - i.val)

theorem antitone_add_rho_comp_srt (a : Fin N → ℤ) : Antitone ((fun i => a i + ((N : ℤ) - 1 - i.val)) ∘ shiftedExponentSort a) := fun x y l => by
  have := Tuple.monotone_sort (-fun i => a i + ((N : ℤ) - 1 - i.val)) l
  simp only [Function.comp, Pi.neg_apply, neg_le_neg_iff] at this ⊢
  exact this

theorem straight (a : Fin N → ℤ) :
    (∀ t, ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL a t = 0) ∨
      (Antitone (kap a) ∧ ∀ t, ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL a t = (((shiftedExponentSort a).sign : ℤ) : ℂ) * ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorGL (kap a) t) := by
  set m : Fin N → ℤ := fun i => a i + ((N : ℤ) - 1 - i.val) with hm
  by_cases inj : Function.Injective m
  · right
    have sa : StrictAnti (m ∘ shiftedExponentSort a) := (antitone_add_rho_comp_srt a).strictAnti_of_injective (inj.comp (shiftedExponentSort a).injective)
    refine ⟨fun x y l => ?_, fun t => ?_⟩
    · have := sa_gap _ sa (y.val - x.val) x y (by have : x.val ≤ y.val := l; omega)
      simp only [kap, Function.comp, hm] at this ⊢
      push_cast [show x.val ≤ y.val from l] at this
      linarith
    · have e := alternant_dotAction_perm a (shiftedExponentSort a) t
      rw [show (fun i => a (shiftedExponentSort a i) + ((N : ℤ) - 1 - (shiftedExponentSort a i).val) - ((N : ℤ) - 1 - i.val)) = kap a from rfl] at e
      rw [e, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
  · left
    intro t
    simp only [Function.Injective, not_forall] at inj
    obtain ⟨i, j, h, hij⟩ := inj
    exact alternant_eq_zero_of_shifted_eq a hij h t

end ArtinGaloisProofs.a12_satake
