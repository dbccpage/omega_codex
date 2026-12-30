import Gln.GaussianModel.Cohomology.Window.Module

namespace GaussianCohomology
open Function TensorProduct

structure Test (B : Type) [Ring B] where
  idx : Type
  [fintype : Fintype idx]
  mat : Matrix idx idx B
  sq : mat * mat = 0
  level : idx → ℕ
  eq_zero {i j : idx} : level j ≠ level i + 1 → mat i j = 0

namespace Test
attribute [instance] fintype
variable {k Λ B B' : Type} [CommRing k] [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] {l m n : Type} [Fintype l] [Fintype m]
  (d : Test B) (d' : Test B') {V V₁ V₂ V₃ : WindowAlgebraModule k Λ B}

def Regular (V : WindowAlgebraModule k Λ B) : Prop := ∀ v, V.mat d.mat v = 0 → ∃ w, V.mat d.mat w = v

abbrev map (φ : B →ₐ[k] B') : Test B' where
  idx := d.idx
  mat := d.mat.map φ
  sq := by simpa [d.sq] using (Matrix.map_mul (f := φ.toRingHom) (L := d.mat) (M := d.mat)).symm
  level := d.level
  eq_zero h := by simp [d.eq_zero h]

abbrev add (e : Test B) : Test B where
  idx := d.idx ⊕ e.idx
  mat := .fromBlocks d.mat 0 0 e.mat
  sq := by simp [Matrix.fromBlocks_multiply, sq]
  level := Sum.elim d.level e.level
  eq_zero := by rintro (i | i) (j | j) h; exacts [d.eq_zero h, rfl, rfl, e.eq_zero h]

def prod (k : Type) [CommRing k] [Algebra k B] [Algebra k B'] (d : Test B) (d' : Test B') : Test (B ⊗[k] B') :=
  (d.map (Algebra.TensorProduct.includeLeft (S := k))).add (d'.map Algebra.TensorProduct.includeRight)

@[simp] theorem mat_mat (v) : V.mat d.mat (V.mat d.mat v) = 0 := by simp [V.mat_mat, d.sq]

variable {d d'}

theorem regular_iff_exact : d.Regular V ↔ Exact (V.mat d.mat) (V.mat d.mat) :=
  ⟨fun h v => ⟨h v, by rintro ⟨w, rfl⟩; simp⟩, fun h v => (h v).1⟩

theorem regular_map {φ : B' →ₐ[k] B} : (d'.map φ).Regular V ↔ d'.Regular (V.comap φ) := .rfl

theorem regular_add {e : Test B} : (d.add e).Regular V ↔ d.Regular V ∧ e.Regular V := by
  have this (v w) : V.mat (Matrix.fromBlocks d.mat 0 0 e.mat) (Sum.elim v w) = Sum.elim (V.mat d.mat v) (V.mat e.mat w) := by
    ext (j | j) <;> simp [V.mat_apply]
  have s : Surjective fun p : (d.idx → V) × (e.idx → V) => Sum.elim p.1 p.2 := fun f => ⟨(_, _), Sum.elim_comp_inl_inr f⟩
  simp only [Regular, s.forall, s.exists, Prod.forall, Prod.exists, this, Sum.elim_eq_iff]
  refine ⟨fun h => ⟨fun v z => ?_, fun v z => ?_⟩, fun h v w z => ?_⟩
  · exact (h v 0 (by simp [z])).imp fun _ ⟨_, e⟩ => e.1
  · exact (h 0 v (by simp [z])).elim fun _ e => e.imp fun _ => And.right
  · simpa using And.intro (h.1 v (congrArg (· ∘ Sum.inl) z)) (h.2 w (congrArg (· ∘ Sum.inr) z))

theorem regular_prod {V : WindowAlgebraModule k Λ (B ⊗[k] B')} : (d.prod k d').Regular V ↔ d.Regular V.left ∧ d'.Regular V.right := regular_add

namespace Regular

theorem pi {ι : Type} {V : ι → WindowAlgebraModule k Λ B} (h : ∀ i, d.Regular (V i)) : d.Regular (.pi V) := fun v z => by
  choose w e using fun i => h i (fun p => v p i) (by ext j; rw [← WindowAlgebraModule.mat_pi, z]; rfl)
  exact ⟨fun p i => w i p, by ext j i; rw [WindowAlgebraModule.mat_pi, e]⟩

theorem pow (h : d.Regular V) (n : Type) : d.Regular (V.pow n) := pi fun _ => h

variable {f : V₁ →ₗ[Λ] V₂} {g : V₂ →ₗ[Λ] V₃}

theorem _root_.GaussianCohomology.WindowAlgebraModule.IsHom.cycle (hf : V₁.IsHom V₂ f) {a : Matrix m n B} {v} (z : V₁.mat a v = 0) : V₂.mat a (fun i => f (v i)) = 0 := by
  ext j; simp [← hf.mat, z]

theorem retract (h : d.Regular V₂) {g : V₂ →ₗ[Λ] V₁} (hf : V₁.IsHom V₂ f) (hg : V₂.IsHom V₁ g) (e : ∀ v, g (f v) = v) : d.Regular V₁ := fun v z => by
  obtain ⟨w, hw⟩ := h _ (hf.cycle z)
  exact ⟨fun i => g (w i), by ext j; simp [← hg.mat, hw, e]⟩

theorem _root_.GaussianCohomology.WindowAlgebraModule.IsHom.symm {e : V₁ ≃ₗ[Λ] V₂} (h : V₁.IsHom V₂ e) : V₂.IsHom V₁ e.symm := fun b v =>
  e.injective (by simpa using (h b (e.symm v)).symm)

theorem _root_.GaussianCohomology.Test.regular_congr (hf : V₁.IsHom V₂ f) (b : Bijective f) : d.Regular V₁ ↔ d.Regular V₂ :=
  let e := LinearEquiv.ofBijective f b
  have s := WindowAlgebraModule.IsHom.symm (e := e) hf
  ⟨fun h => h.retract s hf e.apply_symm_apply, fun h => h.retract hf s e.symm_apply_apply⟩

end Regular
end Test

structure WindowAlgebraModule.Short {k Λ B : Type} [CommRing k] [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] (V₁ V₂ V₃ : WindowAlgebraModule k Λ B) (f : V₁ →ₗ[Λ] V₂) (g : V₂ →ₗ[Λ] V₃) :
    Prop where
  left : V₁.IsHom V₂ f
  right : V₂.IsHom V₃ g
  inj : Injective f
  exact : Exact f g
  surj : Surjective g

namespace WindowAlgebraModule
variable {k Λ B : Type} [CommRing k] [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] {d : Test B} {V V₁ V₂ V₃ : WindowAlgebraModule k Λ B}
  {f : V₁ →ₗ[Λ] V₂} {g : V₂ →ₗ[Λ] V₃}

theorem short_quot {U} (h : V.Stable U) : Short (V.sub U h) V (V.quot U h) U.subtype U.mkQ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, U.injective_subtype, LinearMap.exact_subtype_mkQ U, U.mkQ_surjective⟩

theorem short_range (hf : V₁.IsHom V₂ f) (hg : V₂.IsHom V₃ g) (e : Exact f g) :
    Short (V₂.sub _ hf.range) V₂ (V₃.sub _ hg.range) f.range.subtype g.rangeRestrict :=
  ⟨fun _ _ => rfl, fun b v => Subtype.ext (hg b v), Subtype.val_injective, fun v => by simp [Subtype.ext_iff, e v], g.surjective_rangeRestrict⟩

theorem short_ker (hg : V₂.IsHom V₃ g) : Short (V₂.sub _ hg.ker) V₂ (V₃.sub _ hg.range) g.ker.subtype g.rangeRestrict :=
  ⟨fun _ _ => rfl, fun b v => Subtype.ext (hg b v), Subtype.val_injective, fun v => by simp [Subtype.ext_iff], g.surjective_rangeRestrict⟩

namespace Short
variable (s : Short V₁ V₂ V₃ f g)
include s

theorem cycle {v : d.idx → V₂} (z : V₃.mat d.mat (fun i => g (v i)) = 0) : ∃ u, V₁.mat d.mat u = 0 ∧ ∀ j, f (u j) = V₂.mat d.mat v j := by
  choose u e using fun j => (s.exact (V₂.mat d.mat v j)).1 (by simp [s.right.mat, z])
  exact ⟨u, funext fun j => s.inj (by simp [s.left.mat, e]), e⟩

theorem regular₁ (h₂ : d.Regular V₂) (h₃ : d.Regular V₃) : d.Regular V₁ := fun v z => by
  obtain ⟨w, hw⟩ := h₂ _ (s.left.cycle z)
  obtain ⟨x, hx⟩ := h₃ (fun i => g (w i)) (by ext; simp [← s.right.mat, hw, s.exact.apply_apply_eq_zero])
  choose y hy using fun i => s.surj (x i)
  choose u hu using fun i => (s.exact ((w - V₂.mat d.mat y) i)).1 (by simp [s.right.mat, hy, hx])
  exact ⟨u, funext fun j => s.inj (by simp only [s.left.mat, hu]; change V₂.mat _ (_ - _) j = _; simp [hw])⟩

theorem regular₂ (h₁ : d.Regular V₁) (h₃ : d.Regular V₃) : d.Regular V₂ := fun v z => by
  obtain ⟨x, hx⟩ := h₃ _ (s.right.cycle z)
  choose y hy using fun i => s.surj (x i)
  choose u hu using fun i => (s.exact ((v - V₂.mat d.mat y) i)).1 (by simp [s.right.mat, hy, hx])
  obtain ⟨w, hw⟩ := h₁ u (funext fun j => s.inj (by simp only [s.left.mat, hu]; change V₂.mat _ (_ - _) j = _; simp [z]))
  exact ⟨y + fun i => f (w i), by ext j; simp [← s.left.mat, hw, hu]⟩

theorem regular₃ (h₁ : d.Regular V₁) (h₂ : d.Regular V₂) : d.Regular V₃ := fun v z => by
  choose y hy using fun i => s.surj (v i)
  obtain ⟨u, c, hu⟩ := s.cycle (d := d) (v := y) (by simpa [hy])
  obtain ⟨x, hx⟩ := h₁ u c
  obtain ⟨w, hw⟩ := h₂ (y - fun i => f (x i)) (by ext j; simp [← s.left.mat, hx, hu])
  exact ⟨fun i => g (w i), by ext j; simp [← s.right.mat, hw, hy, s.exact.apply_apply_eq_zero]⟩

end Short

theorem _root_.GaussianCohomology.Test.Regular.range {δ : V →ₗ[Λ] V} (h : d.Regular V) (hδ : V.IsHom V δ) (e : Exact δ δ) : d.Regular (V.sub _ hδ.range) := by
  have key (N : ℕ) : ∀ v : d.idx → V, (∀ i, N ≤ d.level i → v i = 0) → (∀ i, δ (v i) = 0) → V.mat d.mat v = 0 →
      ∃ w, (∀ i, δ (w i) = 0) ∧ V.mat d.mat w = v := by
    induction N with
    | zero => exact fun v z _ _ => ⟨0, by simp, by ext; simp [z]⟩
    | succ N ih =>
      intro v z c o
      obtain ⟨w, rfl⟩ := h v o
      let x (i) := if N ≤ d.level i then 0 else w i
      have hx : V.mat d.mat x = V.mat d.mat w := by
        ext j
        have : V.mat d.mat x j = if N + 1 ≤ d.level j then 0 else V.mat d.mat w j := by
          rw [mat_apply, mat_apply, Finset.ite_zero_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases q : d.level j = d.level i + 1
          · by_cases l : N ≤ d.level i <;> simp [x, q, l]
          · simp [d.eq_zero q]
        grind
      obtain ⟨y, hy, q⟩ := ih (fun i => δ (x i)) (by simp +contextual [x]) (by simp [e.apply_apply_eq_zero]) (by ext; simp [← hδ.mat, hx, c])
      choose u hu using fun i => (e _).1 (hy i)
      exact ⟨x - V.mat d.mat u, by simp [hδ.mat, hu, q], by simp [hx]⟩
  intro v z
  obtain ⟨w, c, q⟩ := key (Finset.univ.sup d.level + 1) (fun i => v i) (fun i => by grind [Finset.le_sup (f := d.level) (Finset.mem_univ i)])
    (fun i => (e _).2 (v i).2) ((V.isHom_subtype _ hδ.range).cycle z)
  exact ⟨fun i => ⟨w i, (e _).1 (c i)⟩, by ext j; rw [val_mat]; exact congrFun q j⟩

end WindowAlgebraModule
end GaussianCohomology
