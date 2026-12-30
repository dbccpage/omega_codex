import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.HalvesExchangeDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh _root_.ArtinAllFields.Cx CochainComplex.HomComplex Topology

section
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Φ : RepCochainComplex R G ⥤ ArtinAllFields.OperatorCalculus.Cx R) {V : RepCochainComplex R G} (W : RepCochainComplex R G)

abbrev standardResolutionTerm (k : ℕ) : RepCochainComplex R G := (onComplexes (std k)).obj W
def dC (k : ℕ) : standardResolutionTerm W k ⟶ standardResolutionTerm W (k + 1) := (NatTrans.mapHomologicalComplex (dS k) _).app W
def evC : standardResolutionTerm W 0 ⟶ W := ⟨fun i => evS.app (W.X i), fun _ _ _ => rfl⟩

structure Caps where
  c : ∀ k : ℕ, Cochain (Φ.obj (standardResolutionTerm W (k + 1))) (Φ.obj W) k
  zero : (Cochain.ofHom (Φ.map (dC W 0))).comp (c 0) (zero_add _) = .ofHom (Φ.map (evC W))
  succ : ∀ k : ℕ, δ k (k + 1 : ℕ) (c k) = (Cochain.ofHom (Φ.map (dC W (k + 1)))).comp (c (k + 1)) (zero_add _)

variable {W} in
def IsCapped (n : ℕ) (g : Cochain (Φ.obj V) (Φ.obj W) n) : Prop := ∃ (C : Caps Φ W) (φ : V ⟶ standardResolutionTerm W (n + 1)) (h : _),
  φ ≫ dC W _ = 0 ∧ δ (n - 1) n h = g - (Cochain.ofHom (Φ.map φ)).comp (C.c n) (zero_add _)
end

variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A A' : Type} [CommRing A] [CommRing A']
  {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* A) (y : Datum N (StageRingProduct R) S)

def baseChangeMatrix (ψ : A →+* A') {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (f : CyclicPatchedModules.Mat Y Y') : CyclicPatchedModules.Mat ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj Y) ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj Y') :=
  fun i j => ((ArtinAllFields.OperatorCalculus.tens ψ).F.map (ModuleCat.ofHom (f i j))).hom

def patchedCochain {Y Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {n} (g : ∀ i, Cochain (Y i) (Y' i) n) : Cochain ((patchingFunctor x).obj Y) ((patchingFunctor x).obj Y') n :=
  .mk fun a b h => (ArtinAllFields.OperatorCalculus.tens x).F.map (ArtinAllFields.OperatorCalculus.piMod.map (X := fun i => (Y i).X a) (Y := fun i => (Y' i).X b) fun i => (g i).v a b h)

def stage (i : StageIndex₂) : RepCochainComplex (R i.1) (GA D.K N) ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1) :=
  (Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i) ⋙ kos) ⋙ tot (chains D.X (D.lev S i.2) (idRel N _ (D.lev S i.2)) ⊥)

def stageOp (T : D.Ops N S R) (i : StageIndex₂) : stage D y i ⟶ stage D y i := Functor.whiskerLeft _ (totMap ((T i).nat _ _))

abbrev patchedChartComplex : Tower N D.K R ⥤ ArtinAllFields.OperatorCalculus.Cx A := D.sharp y ⋙ D.cx S x ⊥

abbrev opW (T : D.Ops N S R) (V : Tower N D.K R) : (patchedChartComplex D x y).obj V ⟶ (patchedChartComplex D x y).obj V := (D.op x ⊥ T).app _

def IsTransform₂ {V W : Tower N D.K R} (n : ℕ) (γ : CyclicPatchedModules.Mat ((patchedChartComplex D x y).obj V) ((patchedChartComplex D x y).obj W)) : Prop :=
  ∃ g : ∀ i, Cochain ((stage D y i).obj (V i)) ((stage D y i).obj (W i)) n, (∀ i, IsCapped _ n (g i)) ∧ ∀ a b h, γ a b = ((patchedCochain x g).v a b h).hom

def wildIdeleCharacter (k : Fin N) : (Af D.K)ˣ →* (StageRingProduct R)ˣ := (y.δ k).comp (D.toH S)

variable [∀ j, Algebra ℤ_[p] (R j)]

def IsPs (T : Set (Pl D.K)) (π : Tower M D.K R) : Prop := ∃ δ₀ : ∀ i : StageIndex₂, Fin M → (Af D.K)ˣ →* (R i.1)ˣ,
  (∀ i k, IsLocallyConstant (δ₀ i k ∘ part T)) ∧ (∀ᶠ a in 𝓝 1, ∀ (i : StageIndex₂) k, (p : R i.1) ∣ δ₀ i k (part T a) - 1) ∧ π = fun i => one.obj (Sh.ps D.X T (δ₀ i))

def IsRed {π₀ π : Tower M D.K R} (I : Ideal (StageRingProduct R)) (q : π₀ ⟶ π) : Prop := ∀ i k, Red (I.map (Pi.evalRingHom _ i)) ((q i).f k).hom.toLinearMap

def IsNode (y₁ y₂ : Datum N (StageRingProduct R) S) (B B' : Blk N M D.K) (w : StageRingProduct R) (π : Tower M D.K R) : Prop := ∃ (π₀ : _) (q : π₀ ⟶ π), IsRed D (.span {w}) q ∧
  (IsTest p B.V π₀ ∨ IsPs D B.V π₀) ∧ Perf (p : A) ((D.blkWild y₁ B ⋙ patchedChartComplex D x y).obj π₀) ∧ Perf (p : A) ((D.blkWild y₂ B' ⋙ patchedChartComplex D x y).obj π₀)

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
