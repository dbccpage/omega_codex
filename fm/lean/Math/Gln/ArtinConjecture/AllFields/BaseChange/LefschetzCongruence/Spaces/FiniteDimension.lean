import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
noncomputable section
namespace ArtinAllFields.Tr
open CategoryTheory Opposite MonoidalCategory Simplicial

variable {A : Type} [CommGroup A] {X Y : Space A} {m n : SimplexCategoryᵒᵖ}

instance autAction : MulAction (Aut X) (X.V.obj n) where
  smul g x := g.hom.hom.app n x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : SMulCommClass (Aut X) A (X.V.obj n) := ⟨fun g a x => hom_smul g.hom a x⟩

theorem face_aut (φ : m ⟶ n) (g : Aut X) (x : X.V.obj m) : X.V.map φ (g • x) = g • (X.V.map φ x : X.V.obj n) :=
  (NatTrans.naturality_apply g.hom.hom φ x).symm

theorem hom_ext' {f g : X ⟶ Y} (h : ∀ n (x : X.V.obj n), f.hom.app n x = g.hom.app n x) : f = g := by ext n x; exact h n x

theorem aut_ext {f g : Aut X} (h : ∀ n (x : X.V.obj n), f • x = g • x) : f = g := Iso.ext (hom_ext' h)

@[reducible] def spaceMk (S : SimplexCategoryᵒᵖ → Type) (face : ∀ {m n}, (m ⟶ n) → S m → S n) (act : ∀ {n}, A → S n → S n)
    (h₁ : ∀ n (x : S n), face (𝟙 n) x = x) (h₂ : ∀ {l m n} (φ : l ⟶ m) (ψ : m ⟶ n) x, face (φ ≫ ψ) x = face ψ (face φ x))
    (h₃ : ∀ n (x : S n), act 1 x = x) (h₄ : ∀ n a b (x : S n), act (a * b) x = act a (act b x))
    (h₅ : ∀ {m n} (φ : m ⟶ n) a x, act a (face φ x) = face φ (act a x)) : Space A where
  V := { obj := S, map φ := ↾face φ, map_id n := by ext x; exact h₁ n x, map_comp φ ψ := by ext x; exact h₂ φ ψ x }
  ρ := { toFun a := { app _ := ↾act a, naturality m n φ := by ext x; exact h₅ φ a x }
         map_one' := NatTrans.ext (by ext n x; exact h₃ n x)
         map_mul' a b := NatTrans.ext (by ext n x; exact h₄ n a b x) }

def homMk (f : ∀ n, X.V.obj n → Y.V.obj n) (h : ∀ {m n} (φ : m ⟶ n) (x : X.V.obj m), f n (X.V.map φ x) = Y.V.map φ (f m x))
    (h' : ∀ n (a : A) x, f n (a • x) = a • f n x) : X ⟶ Y where
  hom := { app n := ↾f n, naturality m n φ := by ext x; exact h φ x }
  comm a := by ext n x; exact h' n a x

def quot (X : Space A) (r : ∀ n, X.V.obj n → X.V.obj n → Prop)
    (h : ∀ {m n} (φ : m ⟶ n) (x y : X.V.obj m), r m x y → r n (X.V.map φ x) (X.V.map φ y))
    (h' : ∀ n (a : A) x y, r n x y → r n (a • x) (a • y)) : Space A :=
  spaceMk (fun n => Quot (r n)) (fun φ => Quot.map (fun x => X.V.map φ x) (h φ)) (fun a => Quot.map (a • ·) (h' _ a))
    (by rintro n ⟨x⟩; exact congrArg (Quot.mk _) (by simp)) (by rintro l m n φ ψ ⟨x⟩; exact congrArg (Quot.mk _) (by simp))
    (by rintro n ⟨x⟩; exact congrArg (Quot.mk _) (one_smul A x)) (by rintro n a b ⟨x⟩; exact congrArg (Quot.mk _) (mul_smul a b x))
    (by rintro m n φ a ⟨x⟩; exact congrArg (Quot.mk _) (face_smul φ a x).symm)

theorem FinDim.of_surjective (hX : FinDim X) (f : X ⟶ Y) (hf : ∀ n, Function.Surjective (f.hom.app n)) : FinDim Y := by
  obtain ⟨d, _⟩ := hX
  have : ∀ n, Epi (f.hom.app n) := fun n => (epi_iff_surjective _).2 (hf n)
  have : Epi f.hom := NatTrans.epi_of_epi_app _
  exact ⟨d, SSet.hasDimensionLT_of_epi f.hom d⟩

theorem FinDim.quot (hX : FinDim X) (r h h') : FinDim (quot X r @h h') :=
  hX.of_surjective (homMk (fun _ => Quot.mk _) (fun _ _ => rfl) fun _ _ _ => rfl) fun _ => Quot.mk_surjective

def Seen (Z : SSet.{0}) (r : ∀ n, Z.obj n → Z.obj n → Prop) : Prop :=
  ∃ (Y : SSet.{0}) (d : ℕ) (f : Z ⟶ Y), Y.HasDimensionLT d ∧ ∀ n (x y : Z.obj n), f.app n x = f.app n y → r n x y

variable {Z : SSet.{0}} {r s : ∀ n, Z.obj n → Z.obj n → Prop}

theorem Seen.of {Y : SSet.{0}} (hY : ∃ d, Y.HasDimensionLT d) (f : ∀ n, Z.obj n → Y.obj n)
    (h : ∀ {m n} (φ : m ⟶ n) (x : Z.obj m), f n (Z.map φ x) = Y.map φ (f m x)) : Seen Z fun n x y => f n x = f n y :=
  ⟨Y, _, { app n := ↾f n, naturality m n φ := by ext x; exact h φ x }, hY.choose_spec, fun _ _ _ h => h⟩

theorem Seen.const {S : Type} (f : ∀ n, Z.obj n → S) (h : ∀ {m n} (φ : m ⟶ n) (x : Z.obj m), f n (Z.map φ x) = f m x) :
    Seen Z fun n x y => f n x = f n y :=
  Seen.of (Y := (Functor.const _).obj S) ⟨1, ⟨fun _ hn => Set.eq_univ_of_forall fun x => ⟨0, hn, SimplexCategory.const _ _ 0, x, rfl⟩⟩⟩ f h

theorem Seen.and (h : Seen Z r) (h' : Seen Z s) : Seen Z fun n x y => r n x y ∧ s n x y := by
  obtain ⟨Y, d, f, _, h⟩ := h
  obtain ⟨Y', d', f', _, h'⟩ := h'
  exact ⟨Y ⊗ Y', d + d', CartesianMonoidalCategory.lift f f', SSet.hasDimensionLT_prod _ _ d d' _,
    fun n x y e => ⟨h n x y (congrArg Prod.fst e), h' n x y (congrArg Prod.snd e)⟩⟩

theorem Seen.all {ι : Type} (I : Finset ι) {r : ι → ∀ n, Z.obj n → Z.obj n → Prop} (h : ∀ i, Seen Z (r i)) :
    Seen Z fun n x y => ∀ i ∈ I, r i n x y := by
  classical
  induction I using Finset.induction with
  | empty => simpa using Seen.const (Z := Z) (fun _ _ => ()) fun _ _ => rfl
  | insert i I _ ih => simpa using (h i).and ih

theorem Seen.finDim (h : Seen Z r) (hr : ∀ n x y, r n x y → x = y) : ∃ d, Z.HasDimensionLT d := by
  obtain ⟨Y, d, f, _, h⟩ := h
  have : ∀ n, Mono (f.app n) := fun n => (mono_iff_injective _).2 fun x y e => hr n x y (h n x y e)
  have : Mono f := NatTrans.mono_of_mono_app _
  exact ⟨d, SSet.hasDimensionLT_of_mono f d⟩

def fixOne {g : Aut X} (h : g = 1) : fix g ≅ X where
  hom := fixι g
  inv := fixLift g (𝟙 X) (by subst h; rfl)
  hom_inv_id := rfl
  inv_hom_id := rfl

def fixConj {g g' u : Aut X} (h : SemiconjBy u g g') : fix g ≅ fix g' where
  hom := fixLift g' (fixι g ≫ u.hom) (by
    rw [Category.assoc, ← show g.hom ≫ u.hom = u.hom ≫ g'.hom from congrArg Iso.hom h.eq, ← Category.assoc, fixι_comp])
  inv := fixLift g (fixι g' ≫ u.inv) (by
    rw [Category.assoc, ← show g'.hom ≫ u.inv = u.inv ≫ g.hom from congrArg Iso.hom h.inv_symm_left.eq, ← Category.assoc, fixι_comp])
  hom_inv_id := hom_ext' fun _ x => Subtype.ext (inv_smul_smul u x.1)
  inv_hom_id := hom_ext' fun _ x => Subtype.ext (smul_inv_smul u x.1)

end ArtinAllFields.Tr
