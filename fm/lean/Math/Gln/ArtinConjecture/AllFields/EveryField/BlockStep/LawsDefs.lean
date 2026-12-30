import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Defs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory ArtinAllFields.CyclicPatchedModules
variable {A A' ι : Type} [CommRing A] [CommRing A'] {r : ℕ}

variable (A) in
structure BoundarySequence where
  (E B W X : CyclicPatchedModules.Cx A)
  incl : B ⟶ W
  proj : W ⟶ X

variable (Y : BoundarySequence A)

structure BoundarySequence.SequenceOperator where
  (E : End Y.E) (B : End Y.B) (W : End Y.W) (X : End Y.X)
  incl : B ≫ Y.incl = Y.incl ≫ W
  proj : W ≫ Y.proj = Y.proj ≫ X

abbrev BoundarySequence.map (G : CyclicPatchedModules.Cx A ⥤ CyclicPatchedModules.Cx A') : BoundarySequence A' := ⟨G.obj Y.E, G.obj Y.B, G.obj Y.W, G.obj Y.X, G.map Y.incl, G.map Y.proj⟩

variable {Y} in
def BoundarySequence.SequenceOperator.map (f : Y.SequenceOperator) (G : CyclicPatchedModules.Cx A ⥤ CyclicPatchedModules.Cx A') : (Y.map G).SequenceOperator :=
  ⟨G.map f.E, G.map f.B, G.map f.W, G.map f.X, (CommSq.map G ⟨f.incl⟩).w, (CommSq.map G ⟨f.proj⟩).w⟩

def functorGradedMap (G : ModuleCat.{0} A ⥤ ModuleCat.{0} A') [G.Additive] {X Z : CyclicPatchedModules.Cx A} (f : Mat X Z) :
    Mat ((G.mapHomologicalComplex _).obj X) ((G.mapHomologicalComplex _).obj Z) := fun i j => (G.map (ModuleCat.ofHom (f i j))).hom

variable (r) in
structure Maps where
  aug : Mat Y.B Y.E
  Θ : Mat Y.W Y.E
  m : Mat Y.E Y.W
  i₀ : Mat Y.E Y.X
  capB : Cap r → Mat Y.B Y.B
  capW : Cap r → Mat Y.W Y.W
  capX : Cap r → Mat Y.X Y.X
  c : Bool → A

def IsKos {B E : CyclicPatchedModules.Cx A} (g : ℤ) (t : Fin r → A) (φ : Finset (Fin r) → Mat B E) : Prop := ∀ J i j, i + (g + J.card) + 1 = j →
  CyclicPatchedModules.comm (g + J.card) (φ J) i j = ∑ a ∈ Jᶜ, ((-1) ^ {b ∈ J | b < a}.card * t a) • φ (insert a J) i j

variable {Y} (Φ : Maps r Y) (p : ℕ) (𝔟 : Ideal A) (g : ℤ) (Z : Y.E ⟶ Y.E) (dZ : Fin (r + 1) → (Y.E ⟶ Y.E)) (op : ι → Y.SequenceOperator) (own : Set ι)

structure Maps.Core : Prop where
  split : IsSplit Y.incl Y.proj
  augmentation_compatibility : IsChainMapMod 𝔟 g Φ.aug
  Theta_isChainMap : IsChainMapMod 𝔟 g Φ.Θ
  m_isChainMap : IsChainMapMod 𝔟 (-g - r) Φ.m
  iZero_isChainMap : IsChainMapMod 𝔟 (-g - r) Φ.i₀
  cap_isChainMap : ∀ c, IsChainMapMod 𝔟 (capDeg c) (Φ.capB c) ∧ IsChainMapMod 𝔟 (capDeg c) (Φ.capW c) ∧ IsChainMapMod 𝔟 (capDeg c) (Φ.capX c)
  cap_incl : ∀ c, Null 𝔟 (capDeg c) (Φ.capW c ∘[0] mat Y.incl - mat Y.incl ∘[capDeg c] Φ.capB c)
  cap_proj : ∀ c, Null 𝔟 (capDeg c) (Φ.capX c ∘[0] mat Y.proj - mat Y.proj ∘[capDeg c] Φ.capW c)
  Θ_incl : Null 𝔟 g (Φ.Θ ∘[0] mat Y.incl - mat Z ∘[g] Φ.aug)
  proj_m : Null 𝔟 (-g - r) (mat Y.proj ∘[-g - r] Φ.m - Φ.i₀)
  i₀_Z : Null 𝔟 (-g - r) (Φ.i₀ ∘[0] mat Z)
  mirror : ∀ η, deg η = r → Null 𝔟 0 (Φ.Θ ∘[r] word Φ.capW η ∘[-g - r] Φ.m - ∑ a, alt (some a :: η) • mat (dZ a))
  root : ∀ b, Φ.c b ^ (p - 1) - 1 ∈ 𝔟
  op_aug : ∀ ν, CyclicPatchedModules.Inter 𝔟 g Φ.aug (op ν).B (Φ.c false • (op ν).E)
  op_capB : ∀ ν c, CyclicPatchedModules.Inter 𝔟 (capDeg c) (Φ.capB c) (op ν).B (op ν).B
  op_i₀ : ∀ ν ∈ own, CyclicPatchedModules.Inter 𝔟 (-g - r) Φ.i₀ (Φ.c true • (op ν).E) (op ν).X
  op_capX : ∀ ν ∈ own, ∀ c, CyclicPatchedModules.Inter 𝔟 (capDeg c) (Φ.capX c) (op ν).X (op ν).X

def Maps.VanishesOnCommonKernel (k : ℤ) (f : Mat Y.B Y.E) : Prop := ∃ (N : Mat Y.E Y.E) (Θ : Mat Y.W Y.E), IsChainMapMod 𝔟 k N ∧ IsChainMapMod 𝔟 (g + k) Θ ∧
  Null 𝔟 (g + k) (f - N ∘[g] Φ.aug - Θ ∘[0] mat Y.incl)

structure Maps.Laws (polar : Set ι) (b : ℤ → ℕ) (φ : Finset (Fin r) → Mat Y.B Y.E) : Prop extends Φ.Core p 𝔟 g Z dZ op own where
  cap_comm : ∀ c c', Null 𝔟 (capDeg c + capDeg c')
    (Φ.capB c ∘[capDeg c'] Φ.capB c' - (capDeg c * capDeg c').negOnePow • Φ.capB c' ∘[capDeg c] Φ.capB c)
  kos : ∀ J : Finset (Fin r), ∃ u : Aˣ, Null 𝔟 (g + J.card) (φ J - u • Φ.aug ∘[J.card] word Φ.capB (J.sort.map fun a => some a.succ))
  ends : ∀ ν ∈ polar, ∃ k : List (Cap r) → Mat Y.E Y.B, (∀ η, IsChainMapMod 𝔟 (-g - deg η) (k η)) ∧
    Null 𝔟 0 (mat (op ν).B - fun i => ∑ η ∈ words r (b i), (k η ∘[g] Φ.aug ∘[deg η] word Φ.capB η) i)
  pole : ∀ ν ∈ polar, ∀ ν' ∈ polar, ∃ k : List (Cap r) → Mat Y.W Y.E, (∀ η, IsChainMapMod 𝔟 (g + r - deg η) (k η)) ∧
    Null 𝔟 0 (mat (Y.proj ≫ (op ν).X ≫ (op ν').X) - fun i => ∑ η ∈ words r (b i), (word Φ.capX η ∘[-g - r] Φ.i₀ ∘[g + r - deg η] k η) i)
  one : ∀ ν ∈ polar, Φ.VanishesOnCommonKernel 𝔟 g 1 (∑ a, mat (dZ a) ∘[g] Φ.aug ∘[1] Φ.capB (some a) ∘[0] mat (op ν).B)
  two : ∀ ν ∈ polar, Φ.VanishesOnCommonKernel 𝔟 g 2 (mat (dZ 0) ∘[g] Φ.aug ∘[2] Φ.capB none ∘[0] mat (op ν).B)

abbrev DegreewiseAddEnd (E : CyclicPatchedModules.Cx A) : Type := ∀ i, AddMonoid.End (E.X i)
def DegreewiseAddEnd.of {E : CyclicPatchedModules.Cx A} (f : End E) : DegreewiseAddEnd E := fun i => (f.f i).hom.toAddMonoidHom
def DegreewiseAddEnd.IsChainEndomorphism {E : CyclicPatchedModules.Cx A} (ε : DegreewiseAddEnd E) : Prop := ∀ i j v, ε j (dif E i j v) = dif E i j (ε i v)
def DegreewiseAddEnd.Lin {E : CyclicPatchedModules.Cx A} (ε : DegreewiseAddEnd E) (a : A) : Prop := ∀ i v, ε i (a • v) = a • ε i v

variable (Y) in
def BoundarySequence.dead (i : ℤ) : Submodule A (Y.B.X i) := cyc Y.B 𝔟 i ⊓ (boundary₂ Y.W 𝔟 i).comap (Y.incl.f i).hom

variable (Y) in
structure BoundarySequence.Cut (zB : End Y.B) (zX : End Y.X) (φ : Finset (Fin r) → Mat Y.B Y.E) (ε : Finset (Fin r) → DegreewiseAddEnd Y.E) : Prop where
  kill : ∀ i, ∀ w ∈ cyc Y.W 𝔟 i, (zX.f i).hom ((Y.proj.f i).hom w) ∈ boundary₂ Y.X 𝔟 i
  nil : ∀ i, ∀ y ∈ Y.dead 𝔟 i, ∃ k : ℕ, ((zB * (zB - 1) ^ k : End Y.B).f i).hom y ∈ boundary₂ Y.B 𝔟 i
  idem : ∀ J i, ∀ v ∈ cyc Y.E 𝔟 i, ε J i (ε J i v) - ε J i v ∈ boundary₂ Y.E 𝔟 i
  inj : ∀ i, ∀ y ∈ Y.dead 𝔟 i, (∃ k : ℕ, (((zB - 1) ^ k : End Y.B).f i).hom y ∈ boundary₂ Y.B 𝔟 i) →
    (∀ J, ε J _ (φ J i (i + (g + J.card)) y) ∈ boundary₂ Y.E 𝔟 _) → y ∈ boundary₂ Y.B 𝔟 i
  surj : ∀ i (v : ∀ J : Finset (Fin r), cyc Y.E 𝔟 (i + (g + J.card))), ∃ y ∈ Y.dead 𝔟 i, (∃ k : ℕ, (((zB - 1) ^ k : End Y.B).f i).hom y ∈ boundary₂ Y.B 𝔟 i) ∧
    ∀ J, ε J _ (φ J i (i + (g + J.card)) y - (v J).1) ∈ boundary₂ Y.E 𝔟 _

def NilOn {W X : CyclicPatchedModules.Cx A} (f : W ⟶ X) (z : End X) : Prop :=
  ∀ (j : ℕ) i, ∀ w ∈ cyc W (𝔟 ^ j) i, ∃ k : ℕ, ((z ^ k : End X).f i).hom ((f.f i).hom w) ∈ boundary₂ X (𝔟 ^ j) i

end ArtinAllFields.EF.BlockStep₂
