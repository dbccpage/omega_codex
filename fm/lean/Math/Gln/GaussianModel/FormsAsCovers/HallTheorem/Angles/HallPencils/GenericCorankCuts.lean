import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.RingActionRanks
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.SelfGluing
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall.Angles

open CategoryTheory Limits RamanujanBound

attribute [local instance] Abelian.hasFiniteBiproducts

variable {V M : Type 1} [Category.{1} V] [Abelian V] [Category.{1} M] [Abelian M] {R : Type} [Ring R] {ι κ : Type} [Fintype ι] [Fintype κ] {c : ℝ}

theorem rightExact_cokernel {Φ Ψ : V ⥤ M} [a : PreservesFiniteColimits Φ] [b : PreservesFiniteColimits Ψ] (α : Φ ⟶ Ψ) : PreservesFiniteColimits (cokernel α) :=
  ⟨fun J _ _ =>
    have := preservesColimitsOfShape_of_evaluation (parallelPair α 0).flip J fun | .zero => a.1 J | .one => b.1 J
    preservesColimitsOfShape_of_natIso (colimitIsoFlipCompColim _).symm⟩

theorem exists_desc_app {Φ Ψ : V ⥤ M} (α : Φ ⟶ Ψ) {X Y} (q : Ψ.obj X ⟶ Y) (z : α.app X ≫ q = 0) : ∃ v, (cokernel.π α).app X ≫ v = q :=
  ⟨_, (CokernelCofork.IsColimit.desc' (isColimitOfHasCokernelOfPreservesColimit ((evaluation V M).obj X) α) q z).2⟩

variable [SemiLength M]

theorem rankMod_pushout (Φ : V ⥤ M) [Φ.Additive] {N A Z : V} (a : N ⟶ A) (b : N ⟶ Z) :
    rankMod (Φ.map (biprod.lift a b)) (Φ.map biprod.inl) = len (Φ.obj A) - rank (subformula Φ a b) := by
  have h := rankMod_comm (Φ.map (biprod.lift a b)) (Φ.map biprod.inl)
  have k : rankMod (Φ.map biprod.inl) _ = rank (_ ≫ Φ.map biprod.snd) :=
    rankMod_eq_of_exact ((ShortComplex.Splitting.ofHasBinaryBiproduct A Z).map Φ).exact (Φ.map (biprod.lift a b))
  rw [k, rank_of_mono (Φ.map biprod.inl), ← Φ.map_comp, biprod.lift_snd] at h; rw [rank_subformula]; linarith

variable (κ V) in
@[reducible] def sumCopies : V ⥤ V where
  obj X := ⨁ fun _ : κ => X
  map f := biproduct.map fun _ => f

instance : (sumCopies V κ).Additive where

theorem exists_natural (Φ Ψ : V ⥤ M) [Φ.Additive] [Ψ.Additive] [PreservesFiniteColimits Φ] [PreservesFiniteColimits Ψ] {A A' : V} (s : κ → (A ⟶ A'))
    (h : ∀ {B B'} (u : A ⟶ B) (u' : A' ⟶ B') (t : κ → (B ⟶ B')), (∀ k, s k ≫ u' = u ≫ t k) → rank (Ψ.map u') - rank (Φ.map u) ≤ c) :
    ∃ (E : Extension.{1} ℤ M) (τ : κ → ∀ B, E.J.obj (Φ.obj B) ⟶ E.J.obj (Ψ.obj B)),
      (∀ k {B B'} (u : B ⟶ B'), E.J.map (Φ.map u) ≫ τ k B' = τ k B ≫ E.J.map (Ψ.map u)) ∧ len (Ψ.obj A') - c ≤ rank (∑ k, τ k A ≫ E.J.map (Ψ.map (s k))) := by
  obtain ⟨E, τ, g⟩ := exists_generic_self ℤ Φ (sumCopies V κ ⋙ Ψ)
  refine ⟨E, fun k B => τ.app B ≫ E.J.map (Ψ.map (biproduct.π _ k)), fun k _ _ u => (τ.naturality_assoc u _).trans (by simp [← Functor.map_comp]),
    (g (𝟙 (Φ.obj A)) (Ψ.map (biproduct.desc s)) fun {N Z} a b => ?_).trans_eq (by simp [biproduct.desc_eq, Preadditive.comp_sum])⟩
  have := h (biprod.inl ≫ cokernel.π (biprod.lift a b)) (biprod.inl ≫ cokernel.π (biprod.lift ((sumCopies V κ).map a ≫ biproduct.desc s) ((sumCopies V κ).map b)))
    (fun k => cokernel.map _ _ (biproduct.ι (fun _ => N) k) (biprod.map (s k) (biproduct.ι (fun _ => Z) k)) (by apply biprod.hom_ext <;> simp)) (by simp)
  rw [Ψ.map_comp, Φ.map_comp, ← rankMod_map, ← rankMod_map, rankMod_pushout, rankMod_pushout] at this
  rw [Category.id_comp, rank_of_epi (cokernel.π _), len_cokernel]
  simp only [subformula, Ψ.map_comp, Category.assoc, Functor.comp_map] at this ⊢
  exact le_trans (by linarith : _ ≤ _ + rank (kernel.ι (Ψ.map (biproduct.map fun _ : κ => b)) ≫ Ψ.map (biproduct.map fun _ => a) ≫ Ψ.map (biproduct.desc s)))
    (le_refl (len (Φ.obj A) - rank (kernel.ι (Φ.map b) ≫ Φ.map a) + _))

namespace Action

variable {T : V ⥤ M} [T.Additive] [PreservesFiniteColimits T] (a : Action R T) {e e' : R} {y x : ι → R} {X Y Z : V} {Q : M}

structure Presents (e : R) (y : ι → R) (f : ι → (X ⟶ Y)) (π : T.obj Y ⟶ Q) : Prop where
  epi : Epi π
  zero : a.mat y f ≫ π = 0
  fix : a.tens (𝟙 Y) e ≫ π = π
  desc {Z : M} (q : T.obj Y ⟶ Z) : a.mat y f ≫ q = 0 → a.tens (𝟙 Y) e ≫ q = q → ∃ v, π ≫ v = q

omit [PreservesFiniteColimits T] in
variable {a} in
theorem Presents.rank_eq {f : ι → (X ⟶ Y)} {π : T.obj Y ⟶ Q} (p : a.Presents e y f π) (i : e * e = e) (l : ∀ i, e * y i = y i) (u : Z ⟶ Y) :
    rank (T.map u ≫ π) = a.gain e y f u := by
  obtain ⟨v, h⟩ := p.desc (a.tens (𝟙 _) e ≫ cokernel.π (a.mat y f))
    (by rw [← Category.assoc, show a.mat y f ≫ _ = a.mat y f by simp [mat, Preadditive.sum_comp, l], cokernel.condition]) (by simp [i])
  rw [← a.tens_one]
  exact le_antisymm (by rw [← p.fix]; simpa using! rank_le_rankMod p.zero (a.tens u e)) (by simpa [h] using! rank_comp_le_left (a.tens u 1 ≫ π) v)

local notation "𝒫" => WalkingParallelFamily ι ⥤ V

omit [SemiLength M] in
theorem exists_presents (e : R) (y : ι → R) : ∃ (Φ : 𝒫 ⥤ M) (_ : Φ.Additive) (_ : PreservesFiniteColimits Φ) (π : ∀ B : 𝒫, T.obj (B.obj .one) ⟶ Φ.obj B),
    (∀ {B B' : 𝒫} (u : B ⟶ B'), T.map (u.app .one) ≫ π B' = π B ≫ Φ.map u) ∧ ∀ B, a.Presents e y (fun i => B.map (.line i)) (π B) := by
  let G (v) : 𝒫 ⥤ M := (evaluation _ V).obj v ⋙ T
  have _r (v) : PreservesFiniteColimits (G v) := comp_preservesFiniteColimits ..
  let α : G .zero ⟶ G .one := ⟨fun B => a.mat y fun i => B.map (.line i), fun _ _ u => by
    simp [G, ← a.tens_one, mat, Preadditive.sum_comp, Preadditive.comp_sum]⟩
  let β : G .one ⟶ G .one := ⟨fun B => a.tens (𝟙 (B.obj .one)) e - 𝟙 _, fun _ _ u => by simp [G, ← a.tens_one]⟩
  have := rightExact_cokernel β
  have := rightExact_cokernel (α ≫ cokernel.π β)
  let π := cokernel.π β ≫ cokernel.π (α ≫ cokernel.π β)
  refine ⟨_, ⟨fun {B _ f g} => (cancel_epi (π.app B)).1 (by simp only [Preadditive.comp_add, ← π.naturality]; simp [G])⟩, this, π.app, fun u => π.naturality u, fun B =>
    ⟨inferInstance, congr($(show α ≫ π = 0 from (Category.assoc ..).symm.trans (cokernel.condition _)).app B), ?_, fun q z f => ?_⟩⟩
  · have : (a.tens (𝟙 _) e - 𝟙 _) ≫ π.app B = 0 := congr($(show β ≫ π = 0 by simp [π]).app B)
    simpa [sub_eq_zero] using this
  obtain ⟨v, rfl⟩ := exists_desc_app β (X := B) q (by simp [β, f, G])
  obtain ⟨v, rfl⟩ := exists_desc_app (α ≫ cokernel.π β) v ((Category.assoc ..).trans z)
  exact ⟨v, Category.assoc ..⟩

variable (i : e * e = e) (l : ∀ i, e * y i = y i) (i' : e' * e' = e') (l' : ∀ i, e' * x i = x i) {A A' : Pencil ι V} {s : κ → A.Hom A'}
  (h : ∀ t : Pencil.Cut s 1, a.gain e' x t.B'.map (t.u' 0).tgt - a.gain e y t.B.map (t.u 0).tgt ≤ c)
include i l i' l' h

theorem exists_on_cokernels : ∃ (E : Extension.{1} ℤ M) (Q : Pencil ι V → M) (π : ∀ B, T.obj B.tgt ⟶ Q B) (σ : κ → ∀ B, E.J.obj (T.obj B.tgt) ⟶ E.J.obj (Q B)),
    (∀ B, a.Presents e' x B.map (π B)) ∧ (∀ k B, E.J.map (a.mat y B.map) ≫ σ k B = 0) ∧ (∀ k B, E.J.map (a.tens (𝟙 _) e) ≫ σ k B = σ k B) ∧
    (∀ {B B'} (u : B.Hom B'), ∃ v, π B ≫ v = T.map u.tgt ≫ π B' ∧ ∀ k, σ k B ≫ E.J.map v = E.J.map (T.map u.tgt) ≫ σ k B') ∧
      a.gain e' x A'.map (𝟙 _) - c ≤ rank (∑ k, E.J.map (T.map (s k).tgt) ≫ σ k A') := by
  obtain ⟨Φ, _, _, π, nat, p⟩ := a.exists_presents e y
  obtain ⟨Ψ, _, _, π', nat', p'⟩ := a.exists_presents e' x
  have _e (B) := (p B).epi; have _f (B) := (p' B).epi
  let D (B : Pencil ι V) : 𝒫 := parallelFamily B.map
  let d {B B' : Pencil ι V} (u : B.Hom B') : D B ⟶ D B' := ⟨fun | .zero => u.src | .one => u.tgt, by rintro _ _ (_ | i); exacts [by simp, u.comm i]⟩
  let P (B : 𝒫) : Pencil ι V := ⟨_, _, fun i => B.map (.line i)⟩
  let q {B B' : 𝒫} (u : B ⟶ B') : (P B).Hom (P B') := ⟨u.app _, u.app _, fun _ => u.naturality _⟩
  obtain ⟨E, τ, n, big⟩ := exists_natural Φ Ψ (c := c) (fun k => d (s k)) fun {B B'} u u' t w => by
    rw [← rank_epi_comp (π' _), ← rank_epi_comp (π _), ← nat, ← nat', (p _).rank_eq i l, (p' _).rank_eq i' l']
    exact h ⟨P B, P B', fun k => q (t k), fun _ => q u, fun _ => q u', fun k _ => congr($(w k).app .one)⟩
  have move (k) {B B' : Pencil ι V} (u : B.Hom B') : E.J.map (π (D B)) ≫ τ k _ ≫ E.J.map (Ψ.map (d u)) = E.J.map (T.map u.tgt) ≫ E.J.map (π (D B')) ≫ τ k _ := by
    rw [← n, ← Functor.map_comp_assoc, ← nat, Functor.map_comp_assoc]
  refine ⟨E, _, fun B => π' (D B), fun k B => E.J.map (π (D B)) ≫ τ k _, fun B => p' (D B), fun k B => ?_, fun k B => ?_,
    fun u => ⟨_, (nat' (d u)).symm, fun k => (Category.assoc ..).trans (move k u)⟩, ?_⟩
  · exact (E.J.map_comp_assoc ..).symm.trans ((E.J.congr_map (p (D B)).zero =≫ _).trans (by simp))
  · exact (E.J.map_comp_assoc ..).symm.trans (E.J.congr_map (p (D B)).fix =≫ _)
  rw [← rank_epi_comp (E.J.map (π (D A))), Preadditive.comp_sum, ← rank_of_epi (T.map (𝟙 _) ≫ π' (D A')), (p' _).rank_eq i' l'] at big
  exact big.trans_eq (congrArg rank (Finset.sum_congr rfl fun k _ => move k _))

theorem exists_wild {w : ι → R} (inv : ∀ l, ∑ i, x l * w i * x i = x l) : ∃ (E : Extension.{1} ℤ M) (τ : κ → ∀ X, E.J.obj (T.obj X) ⟶ E.J.obj (T.obj X)),
    (∀ k {X Y} (f : X ⟶ Y), E.J.map (T.map f) ≫ τ k Y = τ k X ≫ E.J.map (T.map f)) ∧
    (∀ k X l, E.J.map (a.tens (𝟙 X) (y l)) ≫ τ k X = ∑ i, E.J.map (a.tens (𝟙 X) (y i)) ≫ τ k X ≫ E.J.map (a.tens (𝟙 X) (x l * w i))) ∧
    rank (a.tens (𝟙 A'.tgt) e') - c ≤
      rank (biprod.desc (E.J.map (a.mat x A'.map)) (∑ k, E.J.map (a.tens (s k).tgt e) ≫ τ k _ ≫ E.J.map (a.tens (𝟙 _) e'))) := by
  classical
  obtain ⟨E, Q, π, σ, p, zero, fix, nat, big⟩ := a.exists_on_cokernels i l i' l' h
  choose r hr using fun X : V => (p ⟨X, X, 0⟩).desc (a.tens (𝟙 X) e') (by simp [mat]) (by simp [i'])
  obtain ⟨τ, left, right, key⟩ : ∃ τ : κ → ∀ X, E.J.obj (T.obj X) ⟶ E.J.obj (T.obj X), (∀ k X, E.J.map (a.tens (𝟙 X) e) ≫ τ k X = τ k X) ∧
      (∀ k X, τ k X ≫ E.J.map (a.tens (𝟙 X) e') = τ k X) ∧
      ∀ k {X} (B : Pencil ι V) (f : X ⟶ B.tgt), τ k X ≫ E.J.map (T.map f) ≫ E.J.map (π B) = E.J.map (T.map f) ≫ σ k B := by
    have _e (B) := (p B).epi
    refine ⟨fun k X => σ k ⟨X, X, 0⟩ ≫ E.J.map (r X), fun k X => (reassoc_of% fix k ⟨X, X, 0⟩) _, fun k X => ?_, fun k X B f => ?_⟩
    · rw [Category.assoc, ← Functor.map_comp]; congr 2; rw [← cancel_epi (π ⟨X, X, 0⟩), reassoc_of% hr X, hr]; simp [i']
    obtain ⟨v, m, n⟩ := nat (B := ⟨X, X, 0⟩) (B' := B) ⟨0, f, by simp⟩
    refine .trans ?_ (n k)
    simp only [Category.assoc, ← Functor.map_comp]; congr 2
    rw [← cancel_epi (π ⟨X, X, 0⟩), reassoc_of% hr X, m, ← (p B).fix]; simp [← a.tens_one, i']
  have back (k X) : σ k ⟨X, X, 0⟩ ≫ E.J.map (r X) = τ k X := by
    simpa [← E.J.map_comp (π _), hr, right] using (key k ⟨X, X, 0⟩ (𝟙 X) =≫ E.J.map (r X)).symm
  have swap {X Y : V} (f : X ⟶ Y) (z) : E.J.map (a.tens f z) = E.J.map (a.tens (𝟙 X) z) ≫ E.J.map (T.map f) := by
    rw [← Functor.map_comp, ← a.tens_one]; simp
  have swap' {X Y : V} (f : X ⟶ Y) (z) : E.J.map (T.map f) ≫ E.J.map (a.tens (𝟙 Y) z) = E.J.map (a.tens f z) := by
    rw [← Functor.map_comp, ← a.tens_one]; simp
  refine ⟨E, τ, fun k X Y f => ?_, fun k X j => ?_, ?_⟩
  · rw [← back, ← reassoc_of% key k ⟨Y, Y, 0⟩ f, ← E.J.map_comp (π _), hr, swap', swap, reassoc_of% right k X]
  · let B : Pencil ι V := ⟨X, ⨁ fun _ : ι => X, biproduct.ι fun _ => X⟩
    obtain ⟨v, hv⟩ := (p B).desc (a.tens (biproduct.π (fun _ => X) j) e' - ∑ i, a.tens (biproduct.π (fun _ => X) i) (x j * w i * e'))
      (by simp [B, mat, Preadditive.sum_comp, Preadditive.comp_sum, biproduct.ι_π, apply_ite a.tens, DFunLike.ite_apply, mul_assoc _ e', l', ← map_sum, inv])
      (by simp [B, Preadditive.comp_sum, mul_assoc, i'])
    have := (reassoc_of% zero k B) (E.J.map v)
    simp only [mat, Functor.map_sum, Preadditive.sum_comp, swap (B.map _), Category.assoc, ← reassoc_of% key k B, ← E.J.map_comp (π B), hv, ← E.J.map_comp (T.map _)] at this
    have fold (z) : τ k X ≫ E.J.map (a.tens (𝟙 X) (z * e')) = τ k X ≫ E.J.map (a.tens (𝟙 X) z) := by
      conv_rhs => rw [← right, Category.assoc, ← Functor.map_comp]; simp
    simpa [B, ← a.tens_one, Preadditive.comp_sum, biproduct.ι_π, apply_ite a.tens, DFunLike.ite_apply, apply_ite E.J.map, comp_ite, sub_eq_zero, right, fold] using this
  rw [gain, rankMod_of_comp (a.mat x A'.map) (by simp [mat, Preadditive.sum_comp, l'])] at big
  rw [rank_biprod_desc, rank_map]
  have := rank_le_rankMod (m := E.J.map (a.mat x A'.map)) (q := E.J.map (π A')) (by rw [← Functor.map_comp, (p A').zero]; simp)
    (∑ k, E.J.map (a.tens (s k).tgt e) ≫ τ k _ ≫ E.J.map (a.tens (𝟙 _) e'))
  have one (k) : τ k _ ≫ E.J.map (π A') = σ k A' := by simpa using key k A' (𝟙 _)
  simp only [right, ← swap' (s _).tgt, Category.assoc, left] at this ⊢
  simp only [Preadditive.sum_comp, Category.assoc, one] at this; linarith

end Action

end FormsAsCovers.Hall.Angles
