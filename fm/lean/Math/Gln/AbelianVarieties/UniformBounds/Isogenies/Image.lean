import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.IsogenyGaloisImage
open Matrix

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem pow_rho (L : AbelianUniformBounds.Sys Γ ι) (s : Γ) : (L.pow ι).ρ s = blockDiagonal fun _ => L.ρ s := rfl
theorem pow_j (L : AbelianUniformBounds.Sys Γ ι) : (L.pow ι).j = blockDiagonal fun _ => L.j := rfl

def ev (n : ℕ+) : AbelianUniformBounds.ProfiniteIntegerRing →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp AbelianUniformBounds.ProfiniteIntegerRing.subtype

theorem reduceMod_eq_map_eval (n : ℕ+) {κ μ : Type} (u : Matrix κ μ AbelianUniformBounds.ProfiniteIntegerRing) : AbelianUniformBounds.rd n u = u.map (ev n) := rfl

theorem reduceMod_square_mul (n : ℕ+) (a b : Matrix ι ι AbelianUniformBounds.ProfiniteIntegerRing) : AbelianUniformBounds.rd n (a * b) = AbelianUniformBounds.rd n a * AbelianUniformBounds.rd n b := by
  rw [reduceMod_eq_map_eval, reduceMod_eq_map_eval, reduceMod_eq_map_eval, Matrix.map_mul]

theorem reduceMod_matrix_one (n : ℕ+) : AbelianUniformBounds.rd n (1 : Matrix ι ι AbelianUniformBounds.ProfiniteIntegerRing) = 1 := by
  rw [reduceMod_eq_map_eval, Matrix.map_one _ (map_zero _) (map_one _)]

theorem reduceMod_blockDiagonal (n : ℕ+) (a : Matrix ι ι AbelianUniformBounds.ProfiniteIntegerRing) :
    AbelianUniformBounds.rd n (blockDiagonal fun _ : ι => a) = blockDiagonal fun _ : ι => AbelianUniformBounds.rd n a := by
  rw [reduceMod_eq_map_eval, reduceMod_eq_map_eval, blockDiagonal_map _ _ (map_zero _)]

section
variable {R : Type} [Ring R]

theorem sub_rmul (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (A * blockDiagonal fun _ : ι => D).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      A.submatrix (fun i => (i, k)) (fun i => (i, k')) * D := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem sub_lmul (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (blockDiagonal (fun _ : ι => D) * A).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      D * A.submatrix (fun i => (i, k)) (fun i => (i, k')) := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]
end

theorem blk_mem (L : AbelianUniformBounds.Sys Γ ι) {u : Matrix (ι × ι) (ι × ι) ℤ}
    (hu : u ∈ AbelianUniformBounds.Hom (L.pow ι) (L.pow ι) ⊤) (k k' : ι) :
    u.submatrix (fun i => (i, k)) (fun i => (i, k')) ∈ AbelianUniformBounds.Hom L L ⊤ := by
  have hu' : _ ∧ _ := hu
  refine (show _ ∧ _ from ⟨?_, fun s _ => ?_⟩)
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k'))) hu'.1
    simp only [pow_j, sub_rmul, sub_lmul] at h
    exact h
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k')))
      (hu'.2 s trivial)
    simp only [pow_rho, sub_rmul, sub_lmul] at h
    exact h

theorem comm (L : AbelianUniformBounds.Sys Γ ι) (n : ℕ+) (φ : Matrix ι ι (ZMod n))
    (hφ : ∀ u ∈ AbelianUniformBounds.Hom L L ⊤, φ * AbelianUniformBounds.zc (ZMod n) u = AbelianUniformBounds.zc (ZMod n) u * φ)
    {u : Matrix (ι × ι) (ι × ι) ℤ} (hu : u ∈ AbelianUniformBounds.Hom (L.pow ι) (L.pow ι) ⊤) :
    blockDiagonal (fun _ : ι => φ) * AbelianUniformBounds.zc (ZMod n) u =
      AbelianUniformBounds.zc (ZMod n) u * blockDiagonal (fun _ : ι => φ) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  have h := congrFun (congrFun (hφ _ (blk_mem L hu k k')) i) i'
  have e1 := congrFun (congrFun (sub_lmul (AbelianUniformBounds.zc (ZMod n) u) φ k k') i) i'
  have e2 := congrFun (congrFun (sub_rmul (AbelianUniformBounds.zc (ZMod n) u) φ k k') i) i'
  simp only [submatrix_apply] at e1 e2
  rw [e1, e2]
  exact h

def vm (n : ℕ+) : (ι × ι → ZMod n) →+ Matrix ι ι (ZMod n) where
  toFun p := Matrix.of fun i k => p (i, k)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem vecToMatrix_apply (n : ℕ+) (p : ι × ι → ZMod n) (i k : ι) : vm n p i k = p (i, k) := rfl

theorem vecToMatrix_blockDiagonal_mulVec (n : ℕ+) (D : Matrix ι ι (ZMod n)) (p : ι × ι → ZMod n) :
    vm n (blockDiagonal (fun _ : ι => D) *ᵥ p) = D * vm n p := by
  ext i k
  simp [vecToMatrix_apply, mulVec, dotProduct, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem neg_eq (n : ℕ+) (x : Matrix ι ι (ZMod n)) : -x = ((n : ℕ) - 1) • x := by
  have h : (n : ℕ) • x = 0 := by ext i j; simp
  rw [eq_comm, ← add_eq_zero_iff_eq_neg, ← succ_nsmul, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr n.ne_zero), h]

theorem mul_lsum (n : ℕ+) (a : Matrix ι ι (ZMod n)) (f : Γ → Matrix ι ι (ZMod n)) (l : List Γ) :
    a * (l.map f).sum = (l.map fun s => a * f s).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mul_add, ih]

def S (L : AbelianUniformBounds.Sys Γ ι) (n : ℕ+) : AddSubgroup (ι × ι → ZMod n) where
  carrier := {p | ∃ l : List Γ, vm n p = (l.map fun s => AbelianUniformBounds.rd n (L.ρ s)).sum}
  zero_mem' := ⟨[], by simp⟩
  add_mem' := by
    rintro a b ⟨l, hl⟩ ⟨l', hl'⟩
    exact ⟨l ++ l', by simp [map_add, hl, hl']⟩
  neg_mem' := by
    rintro a ⟨l, hl⟩
    refine ⟨(List.replicate ((n : ℕ) - 1) l).flatten, ?_⟩
    rw [map_neg, hl, neg_eq]
    simp only [List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_replicate]

theorem stab (L : AbelianUniformBounds.Sys Γ ι) (n : ℕ+) : AbelianUniformBounds.Stab (L.pow ι) n (S L n) := by
  rintro t p ⟨l, hl⟩
  refine ⟨l.map (t * ·), ?_⟩
  rw [pow_rho, reduceMod_blockDiagonal, vecToMatrix_blockDiagonal_mulVec, hl, mul_lsum, List.map_map]
  simp [Function.comp_def, map_mul, reduceMod_square_mul]

theorem main (L : AbelianUniformBounds.Sys Γ ι) (X : ℕ) (h : AbelianUniformBounds.Sub (L.pow ι) X) : AbelianUniformBounds.Img L X := by
  intro n
  obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := h n (S L n) (stab L n)
  refine ⟨N, hN, hNX, fun φ hφ => ?_⟩
  let v : ι × ι → ZMod n := fun p => (1 : Matrix ι ι (ZMod n)) p.1 p.2
  have hv1 : vm n v = 1 := by ext i k; rfl
  have hv : v ∈ S L n := ⟨[1], by rw [hv1]; simp [reduceMod_matrix_one]⟩
  obtain ⟨q, hq⟩ := h2 v hv
  have hc := comm L n φ hφ hu
  have key : N • (blockDiagonal (fun _ : ι => φ) *ᵥ v) ∈ S L n := by
    rw [← mulVec_smul, ← hq, mulVec_mulVec, hc, ← mulVec_mulVec]
    exact h1 _
  obtain ⟨l, hl⟩ := key
  refine ⟨l, ?_⟩
  rw [← hl, map_nsmul, vecToMatrix_blockDiagonal_mulVec, hv1, mul_one]

end AbelianUniformBounds.P.IsogenyGaloisImage

theorem AbelianUniformBounds.P.img : AbelianUniformBounds.GaloisImageOfStableSubgroups := by
  intro Γ ι _ _ _ L X h
  exact AbelianUniformBounds.P.IsogenyGaloisImage.main L X h
