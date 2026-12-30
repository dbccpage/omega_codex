import Gln.ForMathlib.Compatibility02.Lemmas

universe u

namespace Sum

variable {α β γ : Type*} {p : (α ⊕ β → γ) → Prop}

theorem exists_fun_iff_exists_elim : (∃ z, p z) ↔ ∃ x y, p (Sum.elim x y) := exists_sum p

theorem forall_fun_iff_forall_elim : (∀ z, p z) ↔ ∀ x y, p (Sum.elim x y) := forall_sum

theorem elim_eq_zero_iff [Zero γ] {x : α → γ} {y : β → γ} : Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← elim_zero_zero, elim_eq_iff]

end Sum

namespace Matrix

variable {R : Type} [CommRing R] {ι κ μ ν : Type}

def onTuples (W : Type u) [AddCommGroup W] [Module R W] [Fintype ι] (t : Matrix κ ι R) :
    (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := funext fun k => by simp [Finset.sum_add_distrib]
  map_smul' c x := funext fun k => by simp [Finset.smul_sum, smul_comm c]

open Classical in
noncomputable def selectionMatrix (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R :=
  of fun k i => if i = f k then 1 else 0

variable {W : Type u} [AddCommGroup W] [Module R W] [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem onTuples_apply (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    t.onTuples W x k = ∑ i, t k i • x i := rfl

attribute [local simp] onTuples_apply Matrix.one_apply

theorem onTuples_apply_mem {t : Matrix μ ι R} {x : ι → W} {k : μ} {S : Submodule R W}
    (h : ∀ i, t k i ≠ 0 → x i ∈ S) : t.onTuples W x k ∈ S := by
  refine S.sum_mem fun i _ => ?_
  by_cases hi : t k i = 0
  · simp [hi]
  · exact S.smul_mem _ (h i hi)

theorem onTuples_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    (s * t).onTuples W x = s.onTuples W (t.onTuples W x) := by
  ext m
  simpa [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] using Finset.sum_comm

@[simp] theorem onTuples_one [DecidableEq ι] (x : ι → W) :
    (1 : Matrix ι ι R).onTuples W x = x := by
  simp [funext_iff]

@[simp] theorem onTuples_zero (x : ι → W) : (0 : Matrix μ ι R).onTuples W x = 0 := by
  simp [funext_iff]

theorem onTuples_neg (t : Matrix μ ι R) (x : ι → W) : (-t).onTuples W x = -t.onTuples W x := by
  simp [funext_iff]

theorem onTuples_smul (c : R) (t : Matrix μ ι R) (x : ι → W) :
    (c • t).onTuples W x = c • t.onTuples W x := by
  simp [funext_iff, mul_smul, Finset.smul_sum]

theorem onTuples_comp {W' : Type u} [AddCommGroup W'] [Module R W'] (f : W →ₗ[R] W')
    (t : Matrix μ ι R) (x : ι → W) : t.onTuples W' (f ∘ x) = f ∘ t.onTuples W x := by
  simp [funext_iff]

theorem onTuples_fromCols (s : Matrix μ ι R) (t : Matrix μ κ R) (x : ι ⊕ κ → W) :
    (fromCols s t).onTuples W x = s.onTuples W (x ∘ Sum.inl) + t.onTuples W (x ∘ Sum.inr) := by
  simp [funext_iff]

theorem onTuples_fromRows (s : Matrix μ ι R) (t : Matrix ν ι R) (x : ι → W) :
    (fromRows s t).onTuples W x = Sum.elim (s.onTuples W x) (t.onTuples W x) := by
  simp [funext_iff]

theorem onTuples_fromBlocks (a : Matrix μ ι R) (b : Matrix μ κ R) (c : Matrix ν ι R)
    (d : Matrix ν κ R) (x : ι ⊕ κ → W) :
    (fromBlocks a b c d).onTuples W x =
      Sum.elim (a.onTuples W (x ∘ Sum.inl) + b.onTuples W (x ∘ Sum.inr))
        (c.onTuples W (x ∘ Sum.inl) + d.onTuples W (x ∘ Sum.inr)) := by
  simp [funext_iff]

theorem onTuples_eq_sum_onTuples_submatrix {τ : κ → Type} [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι)
    (t : Matrix μ ι R) (x : ι → W) :
    t.onTuples W x = ∑ j, (t.submatrix id (e ∘ .mk j)).onTuples W (x ∘ e ∘ .mk j) := by
  simp [funext_iff, ← e.sum_comp, Fintype.sum_sigma]

open scoped Classical in
@[simp] theorem onTuples_selectionMatrix (f : μ → ι) (x : ι → W) :
    (selectionMatrix R f).onTuples W x = x ∘ f := by
  simp [funext_iff, selectionMatrix]

open scoped Classical in
theorem selectionMatrix_mul (f : μ → ι) (t : Matrix ι ν R) :
    selectionMatrix R f * t = t.submatrix f id := by
  simp [← ext_iff, selectionMatrix, Matrix.mul_apply]

theorem selectionMatrix_map {S : Type} [CommRing S] (φ : R →+* S) (f : μ → ν) :
    (selectionMatrix R f).map φ = selectionMatrix S f := by
  simp [← ext_iff, selectionMatrix]

end Matrix
