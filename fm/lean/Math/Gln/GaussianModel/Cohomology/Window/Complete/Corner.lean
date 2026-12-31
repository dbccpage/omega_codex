import Gln.GaussianModel.Cohomology.Window.Sheaf

noncomputable section
namespace GaussianCohomology.Window.Piece
open RamanujanBound RamanujanBound.Variety Function
variable {k : Type} [Field k] {X : Variety k} {Λ B B' l m n : Type} [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] [Fintype l] [Fintype m]
  (ψ : B →ₙₐ[k] B') (V : WindowAlgebraModule k Λ B')

theorem act_act (a b v) : V.act (ψ b) (V.act (ψ a) v) = V.act (ψ (a * b)) v := by rw [map_mul, V.act_mul]

structure IsCornerOf (U : WindowAlgebraModule k Λ B) (i : U →ₗ[Λ] V) (p : V →ₗ[Λ] U) : Prop where
  inv (u) : p (i u) = u
  act (b v) : V.act (ψ b) v = i (U.act b (p v))

theorem exists_is : ∃ U i p, IsCornerOf ψ V U i p := by
  let U := (V.act (ψ 1)).range
  have e (u : U) : V.act (ψ 1) u = u := by obtain ⟨_, v, rfl⟩ := u; rw [act_act, mul_one]
  let a (b) : U →ₗ[Λ] U := (V.act (ψ b)).restrict fun v _ => ⟨V.act (ψ b) v, by rw [act_act, mul_one]⟩
  have val (b u) : (a b u).1 = V.act (ψ b) u := rfl
  exact ⟨⟨U, ⟨⟨a, fun _ _ => by ext; simp [val]⟩, fun _ _ => by ext; simp [val]⟩, fun u => Subtype.ext (e u), fun _ _ _ => Subtype.ext (act_act ..).symm⟩,
    U.subtype, (V.act (ψ 1)).rangeRestrict, fun u => Subtype.ext (e u), fun b v => ((act_act ψ V 1 b v).trans (by rw [one_mul])).symm⟩

open Classical in
def diag (m : Type) (b : B') : Matrix m m B' := .diagonal fun _ => b

theorem mat_diag (b v) (j : m) : V.mat (diag m b) v j = V.act b (v j) := by rw [V.mat_apply, Fintype.sum_eq_single j] <;> simp +contextual [diag]

theorem mat_rows (a : Matrix l n B') (b : Matrix m n B') (v j) : V.mat (.of (Sum.elim a b)) v j = V.mat a (fun i => v (.inl i)) j + V.mat b (fun i => v (.inr i)) j := by
  simp only [V.mat_apply, Fintype.sum_sum_type]; rfl

theorem mat_inl {n' : Type} (a : Matrix l n B') (b : Matrix l n' B') (c : Matrix m n B') (d v j) :
    V.mat (.fromBlocks a b c d) v (.inl j) = V.mat a (fun i => v (.inl i)) j + V.mat c (fun i => v (.inr i)) j := by simp [V.mat_apply]

theorem mat_inr {n' : Type} (a : Matrix l n B') (b : Matrix l n' B') (c : Matrix m n B') (d v j) :
    V.mat (.fromBlocks a b c d) v (.inr j) = V.mat b (fun i => v (.inl i)) j + V.mat d (fun i => v (.inr i)) j := by simp [V.mat_apply]

abbrev test (d : Test B) : Test B' where
  idx := d.idx ⊕ d.idx
  mat := .fromBlocks (d.mat.map ψ) (diag _ (1 - ψ 1)) 0 (d.mat.map ψ)
  sq := by
    have e (i j) : ∑ x, ψ (d.mat i x * d.mat x j) = 0 := by simpa [Matrix.mul_apply] using congr(ψ ($(d.sq) i j))
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, diag, Matrix.diagonal_apply, mul_sub, sub_mul, ← map_mul, e]
  level := Sum.elim d.level (d.level · + 1)
  eq_zero := by
    rintro (i | i) (j | j) h
    exacts [by simp [d.eq_zero h], by simp [diag, show i ≠ j by rintro rfl; exact h rfl], rfl, by simp [d.eq_zero (i := i) (j := j) (by simpa using h)]]

variable {ψ V} {U : WindowAlgebraModule k Λ B} {i : U →ₗ[Λ] V} {p : V →ₗ[Λ] U} {d : Test B} {d' : Test B'}

theorem IsCornerOf.mat (h : IsCornerOf ψ V U i p) (a : Matrix m n B) (v j) : V.mat (a.map ψ) v j = i (U.mat a (fun x => p (v x)) j) := by simp [WindowAlgebraModule.mat_apply, h.act]

theorem IsCornerOf.rest (h : IsCornerOf ψ V U i p) (v) (j : m) : V.mat (diag m (1 - ψ 1)) v j = v j - i (p (v j)) := by simp [mat_diag, h.act]

theorem IsCornerOf.regular (h : IsCornerOf ψ V U i p) : (test ψ d).Regular V ↔ d.Regular U := by
  refine ⟨fun r v z => ?_, fun r v z => ?_⟩
  · obtain ⟨w, e⟩ := r (Sum.elim (fun x => i (v x)) fun _ => 0) (by ext (j | j) <;> simp [mat_inl, mat_inr, h.mat, h.rest, h.inv, z, ← Pi.zero_def])
    exact ⟨fun x => p (w (.inl x)), funext fun j => by simpa [mat_inl, h.mat, h.inv] using congr(p ($e (.inl j)))⟩
  have a (j) : U.mat d.mat (fun x => p (v (.inl x))) j = 0 := by simpa [mat_inl, h.mat, h.inv] using congr(p ($z (.inl j)))
  have b (j) : U.mat d.mat (fun x => p (v (.inr x))) j = 0 := by simpa [mat_inr, h.mat, h.rest, h.inv] using congr(p ($z (.inr j)))
  have c (j) : i (p (v (.inl j))) = v (.inl j) := .symm (by simpa [mat_inr, h.mat, h.rest, b, sub_eq_zero] using congrFun z (.inr j))
  obtain ⟨x, hx⟩ := r _ (funext a)
  obtain ⟨y, hy⟩ := r _ (funext b)
  exact ⟨Sum.elim (fun j => i (x j) + (v (.inr j) - i (p (v (.inr j))))) fun j => i (y j), by ext (j | j) <;> simp [mat_inl, mat_inr, h.mat, h.rest, h.inv, hx, hy, c]⟩

variable (ψ) in
abbrev pad (b : Matrix l m B) : Matrix (l ⊕ m) m B' := .of (Sum.elim (b.map ψ) (diag m (1 - ψ 1)))

theorem IsCornerOf.exact (h : IsCornerOf ψ V U i p) {b : Matrix l m B} {a : Matrix m n B} (e : Exact (U.mat b) (U.mat a)) : Exact (V.mat (pad ψ b)) (V.mat (a.map ψ)) := fun v => by
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨w, q⟩ := (e fun x => p (v x)).1 (funext fun j => by simpa [h.mat, h.inv] using congr(p ($z j)))
    exact ⟨Sum.elim (fun x => i (w x)) v, by ext; simp [mat_rows, h.mat, h.rest, h.inv, q]⟩
  · rintro ⟨w, rfl⟩; ext; simp [mat_rows, h.mat, h.rest, h.inv, e.apply_apply_eq_zero]

variable (ψ) in
abbrev matrix (u : FormMatrixWithCoefficients X B) : FormMatrixWithCoefficients X B' := { u with coef i j p := ψ (u.coef i j p) }

theorem IsCornerOf.exists_hom (h : IsCornerOf ψ V U i p) (u : FormMatrixWithCoefficients X B) : ∃ f : u.rep U ⟶ (matrix ψ u).rep V, Bijective f.hom := by
  let A := FormMatrixWithCoefficients.along X u.tgt (i.restrictScalars k)
  have gen (s v) : A (u.gen U s (p v)) = (matrix ψ u).gen V s v := by ext; simp [A, FormMatrixWithCoefficients.along_apply, FormMatrixWithCoefficients.gen_apply, h.act]
  have mem (x : u.rep U) : A x.1 ∈ ((matrix ψ u).lin V).range :=
    FormMatrixWithCoefficients.induction (P := (· ∈ ((matrix ψ u).lin V).range.comap (A ∘ₗ Submodule.subtype _))) x (zero_mem _) (fun _ _ => add_mem) fun s a v => Submodule.smul_mem _ a <| by
      change A (u.gen U s v) ∈ ((matrix ψ u).lin V).range
      rw [← h.inv v, gen]; exact (matrix ψ u).gen_mem V s _
  let F : u.rep U →ₗ[X.A] (matrix ψ u).rep V := A.restrict fun x m => mem ⟨x, m⟩
  have inj : Injective F := fun x y q => Subtype.ext <| funext fun j =>
    Module.Flat.lTensor_preserves_injective_linearMap (M := X.A) (i.restrictScalars k) (LeftInverse.injective h.inv) (congrFun (congrArg Subtype.val q) j)
  have onto (s v) : F (u.elt U s (p v)) = (matrix ψ u).elt V s v := Subtype.ext (gen s v)
  have e (s v) : F (u.elt U s v) = (matrix ψ u).elt V s (i v) := by rw [← onto, h.inv]
  clear_value F
  exact ⟨⟨⟨F, fun hx => FormMatrixWithCoefficients.deg_induction hx (by rw [map_zero]; exact zero_mem _) (fun _ _ a b => by rw [map_add]; exact add_mem a b)
      fun s a ha v => by rw [map_smul, e]; exact (matrix ψ u).smul_element_mem_deg V ha _⟩,
    fun r x => FormMatrixWithCoefficients.induction x (by simp only [map_zero]) (fun _ _ a b => by simp only [map_add, a, b]) fun s a v => by
      simp only [map_smul]; rw [FormMatrixWithCoefficients.act_element_eq_element_smul, e, e, i.map_smul]; exact congrArg (a • ·) ((matrix ψ u).act_element_eq_element_smul V r s (i v)).symm⟩,
    inj, fun x => FormMatrixWithCoefficients.induction (P := (· ∈ F.range)) x (zero_mem _) (fun _ _ => add_mem) fun s a v => F.range.smul_mem a ⟨_, onto s v⟩⟩

theorem part_matrix (u : FormMatrixWithCoefficients X B) (β g) : (matrix ψ u).part β g = (u.part β g).map ψ :=
  Matrix.ext fun _ _ => ((map_sum ψ ..).trans (Finset.sum_congr rfl fun _ _ => map_smul ψ ..)).symm

variable (H : ∀ (Λ : Type) [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ B'), d'.Regular V → (test ψ d).Regular V)
include H

theorem resolved {a : Matrix m n B} (h : d.Resolved k a) : d'.Resolved k (a.map ψ) := by
  obtain ⟨l, _, b, e, o, _, c, e'⟩ := h
  refine ⟨_, inferInstance, pad ψ b, fun Λ _ _ V r => ?_, _, inferInstance, .fromBlocks (pad ψ c) 0 0 (diag m (ψ 1)), fun Λ _ _ V r v => ?_⟩
    <;> obtain ⟨U, i, p, h⟩ := exists_is ψ V <;> have r := h.regular.1 (H Λ V r)
  · exact h.exact (e r)
  refine ⟨fun z => ?_, ?_⟩
  · have a (j) : U.mat b (fun x => p (v (.inl x))) j = 0 := by simpa [mat_rows, h.mat, h.rest, h.inv] using congr(p ($z j))
    have q (j) : i (p (v (.inr j))) = v (.inr j) := .symm (by simpa [mat_rows, h.mat, h.rest, a, sub_eq_zero] using congrFun z j)
    obtain ⟨w, hw⟩ := (h.exact (e' r) fun x => v (.inl x)).1 (by ext; simp [h.mat, a])
    exact ⟨Sum.elim w fun j => v (.inr j), by ext (j | j) <;> simp [mat_inl, mat_inr, mat_diag, h.act, hw, q]⟩
  · rintro ⟨w, rfl⟩; ext; simp [mat_rows, mat_inl, mat_inr, mat_diag, h.mat, h.act, h.inv, (e' r).apply_apply_eq_zero]

theorem isKernel {u : FormMatrixWithCoefficients X B} (h : u.IsKernel d) : (matrix ψ u).IsKernel d' := by
  obtain ⟨β, h, a, b, f⟩ := h
  refine ⟨β, h, a, b, fun g => (f g).mono fun _ f => ⟨?_, fun Λ _ _ V r => ?_⟩⟩
  · rw [part_matrix]; exact resolved H f.resolved
  · obtain ⟨U, i, p, h⟩ := exists_is ψ V
    obtain ⟨F, bij⟩ := h.exists_hom u
    exact (Mod.good_congr F.mod bij).1 (f.good (h.regular.1 (H Λ V r)))

end GaussianCohomology.Window.Piece
