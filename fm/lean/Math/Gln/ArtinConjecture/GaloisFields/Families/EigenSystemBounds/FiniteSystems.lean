import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.EigenSystemCount
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ComplexRankBound
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem rankAtPoint_comp_eval {L : Type} [Field L] (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L) (rk : ℕ → ℕ) :
    rankAtPoint (f.comp (evN n)) rk = rk n := by
  have key : ∀ r, ((f.comp (evN n)) (ind {m | rk m = r}) = 1 ↔ r = rk n) := by
    intro r
    show f (@ite _ (n ∈ {m | rk m = r}) (Classical.propDecidable _) 1 0) = 1 ↔ _
    by_cases h : rk n = r
    · rw [if_pos (show n ∈ {m | rk m = r} from h)]; simp [h]
    · rw [if_neg (show n ∉ {m | rk m = r} from h)]; simp [Ne.symm h]
  unfold rankAtPoint
  rw [dif_pos ⟨rk n, (key _).2 rfl⟩]
  exact (Nat.find_eq_iff _).2 ⟨(key _).2 rfl, fun m hm h => (ne_of_lt hm) ((key m).1 h)⟩

theorem matrixAtPoint_comp_eval {L : Type} [Field L] (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L) {rk rk' : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (a : Fin (rankAtPoint (f.comp (evN n)) rk'))
    (b : Fin (rankAtPoint (f.comp (evN n)) rk)) (a' : Fin (rk' n)) (b' : Fin (rk n)) (ha : a.val = a'.val) (hb : b.val = b'.val) :
    matrixFamilyAtPoint (f.comp (evN n)) M a b = f (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n a' b')) := by
  show f (if h : a.val < rk' n ∧ b.val < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0) = _
  rw [dif_pos ⟨ha ▸ a'.2, hb ▸ b'.2⟩]
  congr 3 <;> exact Fin.ext (by assumption)

def dL {L : Type} [Field L] (C : Cx D c H) (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* L) :
    ∀ i, Matrix (Fin (C.rk n (i + 1))) (Fin (C.rk n i)) L := fun i => (C.d n i).map g

def aL {L : Type} [Field L] (C : Cx D c H) (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* L) (i : ℕ) (t : AbstractLevelHeckeAlgebra D c n) :
    Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) L := (C.opT n t i).map g

theorem sys_of_dimH {L : Type} [Field L] (C : Cx D c H) (n i : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L)
    (h : C.dimH2 (f.comp (evN n)) i ≠ 0) :
    Sys (dL C n (f.comp (algebraMap _ _))) i (aL C n (f.comp (algebraMap _ _)) i) f := by
  have hBd : BoundariesAtPoint₂ (f.comp (evN n)) C.rk C.d i =
      Bd (r := fun j => rankAtPoint (f.comp (evN n)) fun m => C.rk m j) (fun j => matrixFamilyAtPoint (f.comp (evN n)) fun m => C.d m j) i := by
    cases i <;> rfl
  obtain ⟨x, hx, hxB⟩ : ∃ x ∈ GEy (f.comp (evN n)) C.rk C.d C.opT i, x ∉ BoundariesAtPoint₂ (f.comp (evN n)) C.rk C.d i := by
    by_contra hne
    push Not at hne
    exact h (Nat.sub_eq_zero_of_le (Submodule.finrank_mono (Submodule.span_le.2 hne)))
  have pw : ∀ t : AbstractLevelHeckeAlgebra D c n, bT.at (show bT D c from Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n t) n = t :=
    fun t => Pi.single_eq_same n t
  refine sys_congr (r := fun j => rankAtPoint (f.comp (evN n)) fun m => C.rk m j)
    (d := fun j => matrixFamilyAtPoint (f.comp (evN n)) fun m => C.d m j)
    (A := fun t => matrixFamilyAtPoint (f.comp (evN n)) fun m => C.opT m (bT.at (show bT D c from Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n t) m) i)
    (funext fun j => rankAtPoint_comp_eval n f _) ?_ ?_ ⟨x, hx.1, hBd ▸ hxB, fun t => ?_⟩
  · intro j a b a' b' ha hb
    exact matrixAtPoint_comp_eval n f (fun m => C.d m j) a b a' b' ha hb
  · intro t a b a' b' ha hb
    rw [matrixAtPoint_comp_eval n f _ a b a' b' ha hb, pw]; rfl
  · obtain ⟨k, hk⟩ := hx.2 (show bT D c from Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n t)
    refine ⟨k, ?_⟩
    have e : (f.comp (evN n)) (show bT D c from Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n t) = f t := congrArg f (pw t)
    rw [e, hBd] at hk
    exact hk

variable {L : Type} [Field L] (C : Cx D c H) (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* L)

theorem d_comm (i : ℕ) (t : AbstractLevelHeckeAlgebra D c n) : dL C n g i * aL C n g i t = aL C n g (i + 1) t * dL C n g i := by
  simp only [dL, aL, ← Matrix.map_mul, C.opT_isChain n t i]

theorem aL_mulVec_mem_ker (i : ℕ) (t : AbstractLevelHeckeAlgebra D c n) : ∀ x ∈ LinearMap.ker (dL C n g i).mulVecLin,
    aL C n g i t *ᵥ x ∈ LinearMap.ker (dL C n g i).mulVecLin := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
  rw [Matrix.mulVec_mulVec, d_comm, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

theorem aL_mulVec_mem_boundaries (i : ℕ) (t : AbstractLevelHeckeAlgebra D c n) : ∀ x ∈ Bd (dL C n g) i, aL C n g i t *ᵥ x ∈ Bd (dL C n g) i := by
  intro x hx
  cases i with
  | zero => simp only [Bd, Submodule.mem_bot] at hx ⊢; rw [hx, Matrix.mulVec_zero]
  | succ i =>
    obtain ⟨z, rfl⟩ := hx
    exact ⟨aL C n g i t *ᵥ z, by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, d_comm]⟩

theorem sub_mem_boundaries_of_chainHomotopic (i : ℕ) {u v : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)} (h : ChainHomotopic (C.d n) u v) :
    ∀ x ∈ LinearMap.ker (dL C n g i).mulVecLin, (u i).map g *ᵥ x - (v i).map g *ᵥ x ∈ Bd (dL C n g) i := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  obtain ⟨k, h0, h1⟩ := h
  rw [← Matrix.sub_mulVec, ← Matrix.map_sub g (map_sub g)]
  cases i with
  | zero =>
    rw [h0, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    have hx' : (C.d n 0).map g *ᵥ x = 0 := hx
    rw [hx', Matrix.mulVec_zero]; exact zero_mem _
  | succ i =>
    rw [h1 i, Matrix.map_add g (map_add g), Matrix.add_mulVec, Matrix.map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have hx' : (C.d n (i + 1)).map g *ᵥ x = 0 := hx
    rw [hx', Matrix.mulVec_zero, add_zero]
    exact ⟨_, rfl⟩

theorem aL_commutator_mem_boundaries (i : ℕ) (s t : AbstractLevelHeckeAlgebra D c n) : ∀ x ∈ LinearMap.ker (dL C n g i).mulVecLin,
    aL C n g i s *ᵥ (aL C n g i t *ᵥ x) - aL C n g i t *ᵥ (aL C n g i s *ᵥ x) ∈ Bd (dL C n g) i := by
  intro x hx
  have h1 := sub_mem_boundaries_of_chainHomotopic C n g i (C.opT_mul n s t) x hx
  have h2 := sub_mem_boundaries_of_chainHomotopic C n g i (C.opT_mul n t s) x hx
  rw [mul_comm t s] at h2
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [Matrix.map_mul] at h1 h2
  have := sub_mem h2 h1
  simp only [sub_sub_sub_cancel_left] at this
  exact this

theorem finite_systems (i : ℕ) :
    {f : AbstractLevelHeckeAlgebra D c n → L | Sys (dL C n g) i (aL C n g i) f}.Finite ∧
    {f : AbstractLevelHeckeAlgebra D c n → L | Sys (dL C n g) i (aL C n g i) f}.ncard ≤ C.rk n i :=
  sys_count (dL C n g) i (aL C n g i) (aL_mulVec_mem_ker C n g i) (aL_mulVec_mem_boundaries C n g i) (aL_commutator_mem_boundaries C n g i)

end ArtinGaloisProofs.ComplexRankBound
