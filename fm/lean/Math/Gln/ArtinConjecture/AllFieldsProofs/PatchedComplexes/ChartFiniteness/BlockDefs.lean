import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

def quotientSpanPowMk (A : Type) [CommRing A] (q : A) (b : ℕ) : A →+* A ⧸ Ideal.span {q ^ b} := Ideal.Quotient.mk _

section defs
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

def blkFun (y : Datum N (StageRingProduct R) S) (𝒜 : ℕ → Set (Pos D.K)) {M : ℕ} (B : Blk N M D.K) (i : StageIndex₂) :
    Rep.{0} (R i.1) (GA D.K M) ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1) :=
  par D.X (wild p D.K) (D.stageCharacter₂ y i) B ⋙ tensorRight (D.chartMod y i) ⋙
    chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2)

def BlkModelAt (y : Datum N (StageRingProduct R) S) (𝒜 : ℕ → Set (Pos D.K)) {M : ℕ} (B : Blk N M D.K) (J : Subgroup (GA D.K M)) : Prop :=
  ∃ g : ℤ → ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ (W W' : Rep.{0} (R i.1) J) (κ : W ⟶ W'), (∀ᶠ x in nhds (1 : J), W.ρ x = 1 ∧ W'.ρ x = 1) →
    ∀ (r b : ℕ) (s : W →ₗ[R i.1] Fin r → R i.1) (t : (Fin r → R i.1) →ₗ[R i.1] W') (e : W →ₗ[R i.1] W'),
      κ.hom.toLinearMap = t ∘ₗ s + p ^ b • e →
      ∀ m, ArtinAllFields.OperatorCalculus.RankAt (quotientSpanPowMk (R i.1) (p : R i.1) b) ((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map κ)) m (r * g m)
end defs

def IsProP (p : ℕ) {G : Type} [Group G] [TopologicalSpace G] (J : Subgroup G) : Prop :=
  ∀ H : Subgroup J, H.Normal → IsOpen (H : Set J) → ∀ x : J, ∃ k : ℕ, x ^ p ^ k ∈ H

def rmul (A : Type) [CommRing A] {G : Type} [Group G] (H : Subgroup G) [H.Normal] (q : G ⧸ H) :
    Rep.ofMulAction A G (G ⧸ H) ⟶ Rep.ofMulAction A G (G ⧸ H) :=
  Rep.ofHom ⟨LinearMap.mulRight A (MonoidAlgebra.single q (1 : A)), fun g => by
    refine MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring ?_
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction q using QuotientGroup.induction_on with | H b => ?_
    simp [Representation.ofMulAction_single, MonoidAlgebra.single_mul_single]
    show _ = MonoidAlgebra.single (g • ((a * b : G) : G ⧸ H)) 1
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, ← mul_assoc]; rfl⟩

def rmulFree (A : Type) [CommRing A] {P : Type} [Group P] (g : ℕ) (q : P) :
    ModuleCat.of A (Fin g → P →₀ A) ⟶ ModuleCat.of A (Fin g → P →₀ A) :=
  ModuleCat.ofHom (LinearMap.pi fun j => (Finsupp.lmapDomain A A (· * q)).comp (LinearMap.proj j))

def GrpRank {A : Type} [CommRing A] {P : Type} [Group P] (Y : ArtinAllFields.OperatorCalculus.Cx A) (act : P → (Y ⟶ Y)) (g : ℤ → ℕ) : Prop :=
  ∀ m, ∃ (a : Y.X m ⟶ Y.X (m - 1)) (b : Y.X (m + 1) ⟶ Y.X m) (s : Y.X m ⟶ ModuleCat.of A (Fin (g m) → P →₀ A))
    (t : ModuleCat.of A (Fin (g m) → P →₀ A) ⟶ Y.X m),
    (∀ q, (act q).f m ≫ a = a ≫ (act q).f (m - 1)) ∧ (∀ q, (act q).f (m + 1) ≫ b = b ≫ (act q).f m) ∧
    (∀ q, (act q).f m ≫ s = s ≫ rmulFree A (g m) q) ∧ (∀ q, rmulFree A (g m) q ≫ t = t ≫ (act q).f m) ∧
    𝟙 (Y.X m) = a ≫ Y.d (m - 1) m + Y.d m (m + 1) ≫ b + s ≫ t

section perm
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

def permutationChainComplex (y : Datum N (StageRingProduct R) S) (𝒜 : ℕ → Set (Pos D.K)) {M : ℕ} (B : Blk N M D.K) (J : Subgroup (GA D.K M))
    (H : Subgroup J) [H.Normal] (i : StageIndex₂) : ArtinAllFields.OperatorCalculus.Cx (R i.1) :=
  (blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H)))

def permAct (y : Datum N (StageRingProduct R) S) (𝒜 : ℕ → Set (Pos D.K)) {M : ℕ} (B : Blk N M D.K) (J : Subgroup (GA D.K M))
    (H : Subgroup J) [H.Normal] (i : StageIndex₂) (q : J ⧸ H) : permutationChainComplex D y 𝒜 B J H i ⟶ permutationChainComplex D y 𝒜 B J H i :=
  (blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (rmul (R i.1) H q))
end perm

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
