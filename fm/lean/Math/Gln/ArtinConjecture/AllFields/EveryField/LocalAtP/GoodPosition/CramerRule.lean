import Mathlib
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Cramer
open Matrix Function
variable {R S C a b k V : Type} [CommRing R] [CommRing S] [Field C] [Fintype a] [Fintype b] [DecidableEq b] [Fintype k] [DecidableEq k]
  [AddCommGroup V] [Module R V]

def err (A : Matrix b k R) (L : Matrix k b R) (z : b → R) : b → R := A *ᵥ (L * A).adjugate *ᵥ L *ᵥ z - (L * A).det • z

theorem err_mulVec (A : Matrix b k R) (L t) : err A L (A *ᵥ t) = 0 := by
  rw [err, mulVec_mulVec t, mulVec_mulVec t, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, sub_self]
theorem err_smul (A : Matrix b k R) (L z) (r : R) : err A L (r • z) = r • err A L z := by
  simp only [err, mulVec_smul, smul_sub, smul_smul, mul_comm]
theorem comp_mulVec (f : R →+* S) (A : Matrix b k R) (v) : A.map f *ᵥ (f ∘ v) = f ∘ (A *ᵥ v) := (funext (f.map_mulVec A v)).symm
theorem det_map (f : R →+* S) (A : Matrix b k R) (L : Matrix k b R) : f (L * A).det = (L.map f * A.map f).det := by
  rw [← Matrix.map_mul]; exact f.map_det _
theorem err_map (f : R →+* S) (A : Matrix b k R) (L z) : err (A.map f) (L.map f) (f ∘ z) = f ∘ err A L z := by
  rw [err, ← det_map, ← Matrix.map_mul, ← f.mapMatrix_apply, ← f.map_adjugate, f.mapMatrix_apply, comp_mulVec, comp_mulVec, comp_mulVec]
  ext; simp [err]

open PowerSeries (constantCoeff) in
theorem main [Algebra C R] (jet : R →ₐ[C] PowerSeries C) {A : Matrix b k R} {B : Matrix b k (PowerSeries C)} (e : k → ℕ)
    (h : ∀ i j, jet (A i j) = PowerSeries.X ^ e j * B i j) (inj : Injective (B.map constantCoeff).mulVec) {z : b → R}
    {T : Type} (f : T → R →+* C) (dense : ∀ r, (∀ x, f x r = 0) → r = 0)
    (far : ∀ x, Injective (A.map (f x)).mulVec → ∃ t, A.map (f x) *ᵥ t = f x ∘ z) :
    (∃ t, B.map constantCoeff *ᵥ t = constantCoeff ∘ jet ∘ z) ∧ (e = 0 → ∃ r, constantCoeff (jet r) ≠ 0 ∧ ∃ t, A *ᵥ t = r • z) := by
  obtain ⟨L, hL⟩ : ∃ L : Matrix k b R, (L.map jet.toRingHom).map constantCoeff * B.map constantCoeff = 1 := by
    obtain ⟨l, hl⟩ := (B.map constantCoeff).toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
    refine ⟨l.toMatrix'.map (algebraMap C R), ?_⟩
    simpa [comp_def, LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hl
  replace h : A.map jet.toRingHom = B * diagonal fun j => (PowerSeries.X ^ e j : PowerSeries C) := Matrix.ext fun i j => by simp [h, mul_comm]
  have one : constantCoeff (L.map jet.toRingHom * B).det = 1 := by rw [det_map, hL, det_one]
  have det := det_map jet.toRingHom A L
  rw [h, ← Matrix.mul_assoc, det_mul _ (diagonal _), det_diagonal] at det
  change jet _ = _ at det
  have key : (L * A).det • err A L z = 0 := funext fun i => dense _ fun x => by
    rw [Pi.smul_apply, smul_eq_mul, _root_.map_mul, mul_eq_zero, or_iff_not_imp_left, det_map]
    intro ne
    obtain ⟨t, ht⟩ := far x fun u v q => mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (Ne.isUnit ne)) (by simp only [← mulVec_mulVec, q])
    exact congrFun ((err_map (f x) A L z).symm.trans (ht ▸ err_mulVec _ _ t)) i
  obtain ⟨t, ht⟩ : ∃ t, A *ᵥ t = (L * A).det ^ 2 • z := by
    rw [err, smul_sub, sub_eq_zero, smul_smul, ← sq, ← mulVec_smul] at key; exact ⟨_, key⟩
  refine ⟨?_, fun e0 => ⟨_, by rw [_root_.map_pow, _root_.map_pow, det, _root_.map_mul, one]; simp [e0], t, ht⟩⟩
  have ne : jet (L * A).det ≠ 0 := det ▸ mul_ne_zero (fun q => by rw [q] at one; simp at one)
    (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ PowerSeries.X_ne_zero)
  have q : A.map jet.toRingHom *ᵥ (jet.toRingHom ∘ t) = jet (L * A).det ^ 2 • (jet ∘ z) := by rw [comp_mulVec, ht]; funext i; simp
  replace q := congrArg (err B (L.map jet.toRingHom)) q.symm
  rw [h, ← mulVec_mulVec, err_mulVec, err_smul, smul_eq_zero_iff_right (pow_ne_zero _ ne)] at q
  have r := (err_map constantCoeff B (L.map jet.toRingHom) (jet ∘ z)).trans (c := 0) (by rw [q]; ext; simp)
  rw [err, hL, det_one, one_smul, sub_eq_zero] at r
  exact ⟨_, r⟩

def Graph (d : Matrix b a R) (Γ : Submodule R ((b → R) × V)) : Prop := ∀ x y, (x, y) ∈ Γ → (y = 0 ↔ ∃ u, d *ᵥ u = x)

def cols (d : Matrix b a R) (x : k → b → R) : Matrix b (a ⊕ k) R := fromCols d (of x)ᵀ

variable {d : Matrix b a R} {Γ : Submodule R ((b → R) × V)} {x : k → b → R} {y : k → V}

theorem cols_map (f : R → S) : (cols d x).map f = cols (d.map f) fun j => f ∘ x j := by ext i (j | j) <;> rfl
theorem cols_mulVec (u t) : cols d x *ᵥ Sum.elim u t = d *ᵥ u + ∑ j, t j • x j := by
  ext; simp [cols, mulVec, dotProduct, mul_comm]

variable (g : Graph d Γ) (m : ∀ j, (x j, y j) ∈ Γ)
include g m

theorem Graph.eq_iff {z v} (h : (z, v) ∈ Γ) (t : k → R) : ∑ j, t j • y j = v ↔ ∃ u, cols d x *ᵥ Sum.elim u t = z := by
  have := g (z - ∑ j, t j • x j) (v - ∑ j, t j • y j) (by
    rw [← Prod.mk_sub_mk, prod_mk_sum]; exact sub_mem h (sum_mem fun j _ => Γ.smul_mem _ (m j)))
  rw [eq_comm, ← sub_eq_zero, this]; simp only [cols_mulVec, eq_sub_iff_add_eq]

theorem Graph.span_iff {z v} (h : (z, v) ∈ Γ) : (∃ t : k → R, ∑ j, t j • y j = v) ↔ ∃ t, cols d x *ᵥ t = z := by
  simp only [g.eq_iff m h]
  exact ⟨fun ⟨_, _, e⟩ => ⟨_, e⟩, fun ⟨t, e⟩ => ⟨t ∘ .inr, t ∘ .inl, by simpa⟩⟩

theorem Graph.indep (i : Injective (cols d x).mulVec) : LinearIndependent R y := Fintype.linearIndependent_iff.2 fun t h j =>
  have ⟨_, e⟩ := (g.eq_iff m (z := 0) (v := 0) (zero_mem _) t).1 h
  congrFun (i (e.trans (mulVec_zero _).symm)) (.inr j)

theorem Graph.injective (i : Injective d.mulVec) (l : LinearIndependent R y) : Injective (cols d x).mulVec := by
  refine (injective_iff_map_eq_zero (cols d x).mulVecLin).2 fun t h => ?_
  obtain ⟨u, t, rfl⟩ : ∃ u v, Sum.elim u v = t := ⟨_, _, Sum.elim_comp_inl_inr t⟩
  obtain rfl : t = 0 := funext (Fintype.linearIndependent_iff.1 l t ((g.eq_iff m (z := 0) (v := 0) (zero_mem _) t).2 ⟨u, h⟩))
  obtain rfl : u = 0 := i (by simpa [cols_mulVec] using h)
  simp

end ArtinAllFields.EF.LocalAtP.Cramer
