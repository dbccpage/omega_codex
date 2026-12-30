import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.SylvesterRule

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Wild

open CategoryTheory Limits RamanujanBound Filter Topology GenericFibreTheory.Rational Hall Far.Lift Far.Lift.Worlds
open FormsAsCovers.Bound.Flat (Values)
open Words (Layout)
open scoped NNReal

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A B G κ ι α : Type} [Fintype κ] [Fintype ι] {V : Values} {C : ℝ≥0} {u z : FreeRing A} {w : α → FreeRing A}

section
variable {D : Type*} [Category D] [Abelian D] {T T' : Ops A D}

variable (T u w) in
def Divides : Prop := ∀ ⦃W⦄ (k : T.obj ⟶ W), (∀ i, act (poly T.e) (w i) ≫ k = 0) → act (poly T.e) u ≫ k = 0

variable {e : κ → (T ⟶ T')} (onto : ∀ ⦃W⦄ (k : T'.obj ⟶ W), (∀ j, (e j).f ≫ k = 0) → k = 0)
include onto

theorem Divides.map (h : Divides u w T) : Divides u w T' := fun _ k z => onto _ fun j => by
  rw [← reassoc_of% poly_comm (e j).comm]; exact h _ fun i => by rw [reassoc_of% poly_comm (e j).comm, z, comp_zero]

theorem coker_le_card [SemiLength D] (u) : len (cokernel (act (poly T'.e) u)) ≤ Fintype.card κ * len (cokernel (act (poly T.e) u)) := by
  let f := biproduct.desc fun j => cokernel.map _ _ _ _ (poly_comm (e j).comm u)
  have : Epi f := Preadditive.epi_of_cancel_zero _ fun k z => zero_of_epi_comp (cokernel.π _) (onto _ fun j => by simpa [f] using cokernel.π _ ≫= biproduct.ι _ j ≫= z)
  exact (rank_of_epi f).ge.trans ((rank_le_src f).trans (by simp [len_biproduct]))

end

variable (L : Layout G A B) (m : ℕ) (n : B → ℤ) (f f₀ : Family A C) {X Y Z : Words.Ops G V}

abbrev tagged (X : Words.Ops G V) (g : G) := FreeRing.lift n (L.tag m g) • hom (X.comap (L.arr m)) (X.comap (L.arr m)) (X.op g)

structure IsCount (q : ∀ ⦃V⦄, Words.Ops G V → ℝ) : Prop where
  mem : ∃ C : NNReal, ∀ ⦃V⦄ ⦃X : Words.Ops G V⦄, L.Valid X → q X ∈ Set.Icc 0 (C * X.space.len)
  exact ⦃V : Values⦄ ⦃X Y Z : Words.Ops G V⦄ ⦃f g⦄ : L.Valid X → L.Valid Y → L.Valid Z → X.IsHom Y .univ f → Y.IsHom Z .univ g → Function.Exact f g → Function.Surjective g →
    q Y - q Z ∈ Set.Icc 0 (q X)

def AreClose (S : Set (FreeRing A)) (u z : FreeRing A) (w : α → FreeRing A) : Prop := ∃ b ≥ 0, ∃ M : ℕ, ∀ m : ℕ, ∃ c ≥ (0 : ℝ), ∀ (k : ℕ) ⦃V : Values⦄
  ⦃T : Ops A (Spaces V.R)⦄, (∀ p ∈ S, act (poly T.e) p = 0) → act (poly T.e) ((u ^ k * z ^ k) ^ m) = 0 → Divides (u ^ k * (z ^ k) ^ m) (w · ^ k) T →
    f.c V T ≤ f₀.c V T + b * len (cokernel (act (poly T.e) (u ^ k))) + c * k * len (cokernel (act (poly T.e) (z ^ M)))

end FormsAsCovers.Summit.Far.Wild
