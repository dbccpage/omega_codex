import Gln.GaussianModel.Cohomology.Window.Sheaf

noncomputable section
namespace GaussianCohomology
open RamanujanBound RamanujanBound.Variety Function TensorProduct
variable {k E Λ l m n m' n' : Type} [Field k] [Ring E] [Algebra k E] [Ring Λ] [Algebra k Λ] [Fintype l] [Fintype m] [Fintype m'] {d : Test E}
  {b : Matrix l m E} {a : Matrix m n E} {a' : Matrix m' n' E}

theorem WindowAlgebraModule.exists_onto_sub {U V : WindowAlgebraModule k Λ E} {A} (s : V.Stable A) (i : U →ₗ[Λ] V) (h : U.IsHom V i) (inj : Injective i) (m : ∀ x, i x ∈ A) (o : ∀ y ∈ A, ∃ x, i x = y) :
    ∃ f, U.IsHom (V.sub A s) f ∧ Bijective f :=
  ⟨i.codRestrict A m, fun b v => Subtype.ext (h b v), fun _ _ e => inj (congrArg Subtype.val e), fun y => (o y.1 y.2).imp fun _ => Subtype.ext⟩

theorem WindowAlgebraModule.mat_blocks (V : WindowAlgebraModule k Λ E) (v) : V.mat (.fromBlocks a 0 0 a') v = Sum.elim (V.mat a (v ∘ .inl)) (V.mat a' (v ∘ .inr)) := by
  ext (j | j) <;> simp [V.mat_apply]

theorem Test.Flat.blocks (h : d.Flat k a) (h' : d.Flat k a') : d.Flat k (.fromBlocks a 0 0 a') := by
  obtain ⟨l, _, b, h⟩ := h
  obtain ⟨l', _, b', h'⟩ := h'
  refine ⟨l ⊕ l', inferInstance, .fromBlocks b 0 0 b', fun Λ _ _ V r v => ⟨fun z => ?_, ?_⟩⟩
  · rw [V.mat_blocks] at z
    obtain ⟨w, e⟩ := (h r _).1 (congrArg (· ∘ Sum.inl) z)
    obtain ⟨w', e'⟩ := (h' r _).1 (congrArg (· ∘ Sum.inr) z)
    exact ⟨Sum.elim w w', by simp [V.mat_blocks, e, e']⟩
  · rintro ⟨w, rfl⟩
    simp [V.mat_blocks, (h r).apply_apply_eq_zero, (h' r).apply_apply_eq_zero]

namespace Window

variable (k d) in
structure Setting where
  Y : Variety k
  [projective : Y.Projective]
  [smooth : Y.IsSmooth]
  (B S : Type)
  [ringB : Ring B]
  [algebraB : Algebra k B]
  [ringS : Ring S]
  [algebraS : Algebra k S]
  [norm : Norm S]
  [neumann : Neumann S]
  W : Window Y B
  V : WindowAlgebraModule k S (E ⊗[k] B)
  [finite : Module.Finite S V]
  [space : Module.Projective S V]
  left : d.Regular V.left
  right : W.test.Regular V.right

namespace Setting
attribute [instance] projective smooth ringB algebraB ringS algebraS norm neumann finite space

variable (k d) in
abbrev Fun := ∀ s : Setting k d, ClassSpace s.Y s.S

variable (k d) in
def unit : Fun k d := fun s => s.W.clMod s.V.right

variable (k d) in
def value (a : Matrix m n E) : Fun k d := fun s => s.W.clMod (s.V.image a)

theorem value_zero : value k d (0 : Matrix m n E) = 0 := funext fun s =>
  have : Subsingleton (s.V.image (0 : Matrix m n E)) := ⟨by rintro ⟨_, v, rfl⟩ ⟨_, w, rfl⟩; exact Subtype.ext (show s.V.left.mat 0 v = s.V.left.mat 0 w by rw [WindowAlgebraModule.mat_zero]; rfl)⟩
  clMod_zero

theorem value_submatrix (e : m' ≃ m) (f : n' ≃ n) : value k d (a.submatrix e f) = value k d a := funext fun s => by
  obtain ⟨g, h, b⟩ := WindowAlgebraModule.exists_onto_sub (U := s.V.image a) (s.V.isHom_left (a.submatrix e f)).range (.funLeft s.S s.V f ∘ₗ (s.V.left.mat a).range.subtype) (fun _ _ => rfl)
    (f.surjective.injective_comp_right.comp Subtype.val_injective) (by rintro ⟨_, v, rfl⟩; exact ⟨_, s.V.left.mat_submatrix e f v⟩) <| by
      rintro _ ⟨v, rfl⟩
      obtain ⟨v, rfl⟩ := e.injective.surjective_comp_right v
      exact ⟨⟨_, v, rfl⟩, (s.V.left.mat_submatrix e f v).symm⟩
  exact (clMod_congr h b).symm

variable [Fintype n] [Fintype n']

theorem value_add (h : d.Resolves k b a) : value k d b + value k d a = Fintype.card m • unit k d := funext fun s =>
  (clMod_add (WindowAlgebraModule.short_range (s.V.isHom_left b) (s.V.isHom_left a) (h s.left)) (h.pure_left.regular_image s.left s.right) (s.right.pow m)).symm.trans <|
    (clMod_pi fun _ => s.right).trans (Finset.sum_const _)

theorem value_blocks (h : d.Flat k a) (h' : d.Flat k a') : value k d (.fromBlocks a 0 0 a') = value k d a + value k d a' := funext fun s => by
  let F : (n → s.V) →ₗ[s.S] n ⊕ n' → s.V := ⟨⟨fun v => Sum.elim v 0, fun _ _ => by ext (_ | _) <;> simp⟩, fun _ _ => by ext (_ | _) <;> simp⟩
  have e := s.V.left.mat_blocks (a := a) (a' := a')
  let f : s.V.image a →ₗ[s.S] s.V.image (.fromBlocks a 0 0 a') := F.restrict (by rintro _ ⟨v, rfl⟩; exact ⟨Sum.elim v 0, (e _).trans (congrArg (Sum.elim _) (map_zero _))⟩)
  let g : s.V.image (.fromBlocks a 0 0 a') →ₗ[s.S] s.V.image a' := (LinearMap.funLeft s.S s.V Sum.inr).restrict (by rintro _ ⟨v, rfl⟩; exact ⟨v ∘ .inr, congrArg (· ∘ Sum.inr) (e v).symm⟩)
  refine clMod_add (f := f) (g := g) ⟨fun b v => Subtype.ext (funext (Sum.rec (fun _ => rfl) fun _ => (map_zero (s.V.right.act b)).symm)), fun _ _ => rfl,
    fun _ _ q => Subtype.ext (funext fun j => congrFun (congrArg Subtype.val q) (.inl j)), fun x => ⟨fun z => ?_, by rintro ⟨_, rfl⟩; rfl⟩, ?_⟩ (h.pure.regular_image s.left s.right) ((h.blocks h').pure.regular_image s.left s.right)
  · obtain ⟨_, v, rfl⟩ := x
    exact ⟨⟨_, v ∘ .inl, rfl⟩, Subtype.ext (funext (Sum.rec (fun j => (congrFun (e v) (.inl j)).symm) fun j => (congrFun (congrArg Subtype.val z) j).symm))⟩
  · rintro ⟨_, v, rfl⟩
    exact ⟨⟨_, Sum.elim 0 v, rfl⟩, Subtype.ext (congrArg (· ∘ Sum.inr) (e _))⟩

theorem mat_one [DecidableEq m] (V : WindowAlgebraModule k Λ E) (v : m → V) : V.mat 1 v = v := by ext; simp [V.mat_apply, Matrix.one_apply, apply_ite V.act, DFunLike.ite_apply]

omit [Fintype n] in
theorem resolves_zero [DecidableEq m] : d.Resolves k (1 : Matrix m m E) (0 : Matrix m n E) := fun _ _ _ _ _ _ => by simp [mat_one]

omit [Fintype n] in
theorem flat_zero : d.Flat k (0 : Matrix m n E) := open Classical in ⟨m, inferInstance, 1, resolves_zero⟩

theorem flat_one [DecidableEq m] : d.Flat k (1 : Matrix m m E) := ⟨m, inferInstance, 0, fun _ _ _ _ _ _ => by simp [mat_one, eq_comm]⟩

theorem value_one [DecidableEq m] : value k d (1 : Matrix m m E) = Fintype.card m • unit k d := by rw [← value_add (resolves_zero (n := m)), value_zero, add_zero]

variable (k d) in
def realised : AddSubmonoid (Fun k d) where
  carrier := {f | ∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (a : Matrix m n E) (c : ℤ), d.Flat k a ∧ value k d a = f + c • unit k d}
  zero_mem' := ⟨Unit, Unit, inferInstance, inferInstance, 0, 0, flat_zero, by simp [value_zero]⟩
  add_mem' := fun ⟨_, _, _, _, _, c, h, e⟩ ⟨_, _, _, _, _, c', h', e'⟩ => ⟨_, _, inferInstance, inferInstance, _, c + c', h.blocks h', by rw [value_blocks h h', e, e']; module⟩

theorem value_mem (h : d.Flat k a) : value k d a ∈ realised k d := ⟨m, n, inferInstance, inferInstance, a, 0, h, by simp⟩

theorem neg_value_mem (h : d.Resolved k a) : -value k d a ∈ realised k d :=
  let ⟨l, _, b, r, f⟩ := h; ⟨l, m, inferInstance, inferInstance, b, Fintype.card m, f, by rw [natCast_zsmul, ← value_add r]; abel⟩

theorem exists_square {f} (h : f ∈ realised k d) : ∃ n > 0, ∃ a : Matrix (Fin (2 * n)) (Fin (2 * n)) E, d.Flat k a ∧ value k d a = n • unit k d + f := by
  obtain ⟨m, n, _, _, a, c, h, e⟩ := h
  obtain ⟨N, p, q, l⟩ : ∃ N p : ℕ, (N : ℤ) = c + p ∧ Fintype.card m + Fintype.card n + p < 2 * N :=
    ⟨c.natAbs + Fintype.card m + Fintype.card n + 1, (c.natAbs - c).toNat + Fintype.card m + Fintype.card n + 1, by omega⟩
  have h' := h.blocks (flat_one (m := Fin p))
  have z : d.Flat k (0 : Matrix (Fin (2 * N - (Fintype.card m + p))) (Fin (2 * N - (Fintype.card n + p))) E) := flat_zero
  refine ⟨N, by omega, (Matrix.fromBlocks (.fromBlocks a 0 0 (1 : Matrix (Fin p) (Fin p) E)) 0 0
    (0 : Matrix (Fin (2 * N - (Fintype.card m + p))) (Fin (2 * N - (Fintype.card n + p))) E)).submatrix
    (Fintype.equivOfCardEq (by simp; omega)) (Fintype.equivOfCardEq (by simp; omega)), ?_, ?_⟩
  · obtain ⟨l, _, b, r⟩ := h'.blocks z
    exact ⟨l, inferInstance, _, r.submatrix (.refl l) _ _⟩
  · rw [value_submatrix, value_blocks h' z, value_blocks h flat_one, value_zero, value_one, e, Fintype.card_fin, ← natCast_zsmul _ N, q]; module

end Setting
end Window
end GaussianCohomology
