import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
set_option autoImplicit false
open Polynomial
open scoped Classical
open Matrix
noncomputable section
namespace ArtinGaloisProofs.LimitPointExistence
open ArtinGalois.Fam

theorem isRoot_charpoly_of_pow_mulVec_mem {ι : Type} [Fintype ι] [DecidableEq ι] {L : Type} [Field L] (T : Matrix ι ι L)
    (W : Submodule L (ι → L)) (hW : ∀ v ∈ W, T *ᵥ v ∈ W) (x : ι → L) (hx : x ∉ W) (a : L) (k : ℕ)
    (hk : (T - a • (1 : Matrix ι ι L)) ^ k *ᵥ x ∈ W) : T.charpoly.IsRoot a := by
  by_contra hr
  have hdet : IsUnit (T - a • (1 : Matrix ι ι L)).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    apply hr
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    have : Matrix.scalar ι a - T = -(T - a • (1 : Matrix ι ι L)) := by
      rw [neg_sub, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [this, Matrix.det_neg, h0, mul_zero]
  have hS : IsUnit ((T - a • (1 : Matrix ι ι L)) ^ k) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [Matrix.det_pow]; exact hdet.pow k)
  have hinj : Function.Injective ((T - a • (1 : Matrix ι ι L)) ^ k).mulVec := Matrix.mulVec_injective_iff_isUnit.2 hS
  have h1 : ∀ v ∈ W, (T - a • (1 : Matrix ι ι L)) *ᵥ v ∈ W := fun v hv => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact W.sub_mem (hW v hv) (W.smul_mem a hv)
  have hpow : ∀ m : ℕ, ∀ v ∈ W, (T - a • (1 : Matrix ι ι L)) ^ m *ᵥ v ∈ W := by
    intro m
    induction m with
    | zero => intro v hv; rwa [pow_zero, Matrix.one_mulVec]
    | succ m ih => intro v hv; rw [pow_succ, ← Matrix.mulVec_mulVec]; exact ih _ (h1 v hv)
  let Sl : W →ₗ[L] W := (Matrix.mulVecLin ((T - a • (1 : Matrix ι ι L)) ^ k)).restrict fun v hv => hpow k v hv
  have hSl : Function.Injective Sl := by
    intro u v huv
    apply Subtype.ext
    exact hinj (congrArg Subtype.val huv)
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.1 hSl) ⟨_, hk⟩
  have hbx : (b : ι → L) = x := hinj (congrArg Subtype.val hb)
  exact hx (hbx ▸ b.2)

variable {B : Base} {D : Datum B} {c : Coef B} {L : Type} [Field L] {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* L)

theorem evalAtLevel_apply (t : bT D c) : (evN (D := D) (c := c) n) t = t n := rfl

theorem pt_apply (t : bT D c) : (f.comp (evN n)) t = f (t n) := rfl

theorem rankAtPoint_comp_evalAtLevel (rk : ℕ → ℕ) : rankAtPoint (f.comp (evN n)) rk = rk n := by
  have key : ∀ r, (f.comp (evN n)) (ind {m | rk m = r}) = 1 ↔ rk n = r := by
    intro r
    rw [pt_apply]
    by_cases h : rk n = r
    · simp [ind, h]
    · simp [ind, h]
  have hex : ∃ r, (f.comp (evN n)) (ind {m | rk m = r}) = 1 := ⟨rk n, (key _).2 rfl⟩
  unfold rankAtPoint
  rw [dif_pos hex]
  exact ((key _).1 (Nat.find_spec hex)).symm

theorem matrixAtPoint_comp_evalAtLevel {rk rk' : ℕ → ℕ} (M : ∀ m, Matrix (Fin (rk' m)) (Fin (rk m)) (LevelWeightDiamondAlgebra D c m)) :
    matrixFamilyAtPoint (f.comp (evN n)) M = ((M n).map (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))).submatrix
      (finCongr (rankAtPoint_comp_evalAtLevel f rk')) (finCongr (rankAtPoint_comp_evalAtLevel f rk)) := by
  ext a b
  have ha : a.val < rk' n := rankAtPoint_comp_evalAtLevel f rk' ▸ a.2
  have hb : b.val < rk n := rankAtPoint_comp_evalAtLevel f rk ▸ b.2
  show f (if h : a.val < rk' n ∧ b.val < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0) =
    f (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n (Fin.cast (rankAtPoint_comp_evalAtLevel f rk') a) (Fin.cast (rankAtPoint_comp_evalAtLevel f rk) b)))
  exact congrArg f ((dif_pos ⟨ha, hb⟩).trans rfl)

theorem isRoot_charpoly_of_occurs {H : Type} (C : Cx D c H) (i : ℕ) (hocc : C.OccursInDegree i (f.comp (evN n))) (t : bT D c) :
    ((C.opT n (t n) i).charpoly.map (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))).IsRoot (f (t n)) := by
  obtain ⟨x, hx, hxB⟩ := hocc
  obtain ⟨k, hk⟩ := hx.2 t
  have hinv : ∀ v ∈ BoundariesAtPoint₂ (f.comp (evN n)) C.rk C.d i,
      (matrixFamilyAtPoint (f.comp (evN n)) fun m => C.opT m (t.at m) i) *ᵥ v ∈ BoundariesAtPoint₂ (f.comp (evN n)) C.rk C.d i := by
    cases i with
    | zero =>
      intro v hv
      simp only [BoundariesAtPoint₂, Submodule.mem_bot] at hv ⊢
      rw [hv, Matrix.mulVec_zero]
    | succ j =>
      intro v hv
      simp only [BoundariesAtPoint₂, LinearMap.mem_range, Matrix.mulVecLin_apply] at hv ⊢
      obtain ⟨z, rfl⟩ := hv
      refine ⟨(matrixFamilyAtPoint (f.comp (evN n)) fun m => C.opT m (t.at m) j) *ᵥ z, ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      rw [matrixAtPoint_comp_evalAtLevel, matrixAtPoint_comp_evalAtLevel, matrixAtPoint_comp_evalAtLevel, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.map_mul,
        ← Matrix.map_mul, C.opT_isChain n (t.at n) j]
  have hroot := isRoot_charpoly_of_pow_mulVec_mem _ _ hinv x hxB _ k hk
  rw [matrixAtPoint_comp_evalAtLevel] at hroot
  rw [← Matrix.charpoly_map]
  have e := Matrix.charpoly_reindex (finCongr (rankAtPoint_comp_evalAtLevel f fun m => C.rk m i)).symm
    ((C.opT n (t.at n) i).map (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))))
  rw [Matrix.reindex_apply, Equiv.symm_symm] at e
  rw [e] at hroot
  exact hroot

end ArtinGaloisProofs.LimitPointExistence
