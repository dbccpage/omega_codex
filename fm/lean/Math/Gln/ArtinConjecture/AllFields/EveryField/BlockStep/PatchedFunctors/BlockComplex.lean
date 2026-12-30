import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.FormalConstancy
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace PatchedFunctors
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  {ι₀ ι k O : Type} [Field k] [CommRing O] [Algebra k O] (t : Table p ι₀ ι k O) (ϖ : A) (f : k → A) (G : ModuleCat.{0} A ⥤ ModuleCat.{0} A) [G.Additive]

structure NilIn {Y X : CyclicPatchedModules.Cx A} (q : Y ⟶ X) (op : ι → End X) : Prop where
  out : Nil t ϖ f ((onComplexes G).map q) fun ν => (onComplexes G).map (op ν)

structure NilAt {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞] (Y : Pre ι A 𝒞) (π : CochainComplex 𝒞 ℤ) : Prop where
  out : Nil t ϖ f ((totMap (Y.map G).proj).app π) fun ν => (totMap ((Y.map G).X.op ν)).app π

structure IsTot {𝒞 𝒟 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞] [Category.{0} 𝒟] (Y : Pre ι A 𝒞) (π : CochainComplex 𝒞 ℤ) {Z X : 𝒟 ⥤ CyclicPatchedModules.Cx A} (q : Z ⟶ X) (op : ι → (X ⟶ X)) (V : 𝒟) : Prop where
  out : ∃ (a : _ ≅ _) (b : _ ≅ _), (totMap Y.proj).app π ≫ b.hom = a.hom ≫ q.app V ∧ ∀ ν, (totMap (Y.X.op ν)).app π ≫ b.hom = b.hom ≫ (op ν).app V

theorem isTot {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Algebra ℤ_[p] R'] [Algebra R R'] (X : Side p K) {S : Set (Pl K)} (lev : IsLev p S) (B : Blk n M K)
    (δ : Fin (n + 1) → (Af K)ˣ →* R'ˣ) (T : ι → _) (T') (π : RepCochainComplex R (GA K M)) {U U' : Set (Pos K)} (le : U' ⊆ U) (V) (a : U = X.allow S (Face.types n 1 .univ))
    (b : U' = X.allow S (Face.types n 1 {true})) (c : V = (onComplexes (baseChangeRep R')).obj π) :
    IsTot (pre R X B δ lev T T') ((onComplexes (infl n)).obj π) (totMap (chainsRestrict X S (parRel X S δ (up B)) le)) (fun ν => totMap ((T ν).nat _ _)) V := by
  subst a b c; exact ⟨pre_tot X lev B δ T T' π⟩

variable {t ϖ f}

theorem Nil.whiskerRight_patchedFunctor {𝒞 𝒟 : StageIndex₂ → Type 1} [∀ i, Category.{0} (𝒞 i)] [∀ i, Preadditive (𝒞 i)] [∀ i, Category.{0} (𝒟 i)] (𝔯 : Rings p W) (g : 𝔯.Λ →+* A) (Y : ∀ i : StageIndex₂, Pre ι (𝔯.R i.1) (𝒞 i))
    {π : ∀ i, CochainComplex (𝒞 i) ℤ} {b} (w : ∀ i, Within b (π i))
    (h : NilAt t ϖ f G (Pre.pi (𝔯.mod g) Y) (piCochainComplex₃.obj π))
    {Z X : ∀ i : StageIndex₂, 𝒟 i ⥤ CyclicPatchedModules.Cx (𝔯.R i.1)} {q : ∀ i, Z i ⟶ X i} {op : ι → ∀ i, X i ⟶ X i} {V : ∀ i, 𝒟 i}
    (e : ∀ i, IsTot (Y i) (π i) (q i) (op · i) (V i)) :
    NilIn t ϖ f G ((Functor.whiskerRight (NatTrans.pi q) (patchingFunctor (g.comp 𝔯.x))).app V) fun ν => (Functor.whiskerRight (NatTrans.pi (op ν)) (patchingFunctor (g.comp 𝔯.x))).app V :=
  have := Nil.pi _ G Y w h.1 (fun i => (q i).app (V i)) (fun ν i => (op ν i).app (V i)) fun i => (e i).1
  ⟨this⟩

attribute [local irreducible] Oper.nat Num.chr Num.lev chains parRel tot totMap patchingFunctor

theorem NilIn.patch {K : Type} [Field K] [NumberField K] {X : Side p K} (S : ℕ → Set (Pl K)) {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* A)
    (𝔅 : ∀ i : StageIndex₂, Set (GA K N × GA K M × R i.1)) (𝒜 𝒜' : ℕ → Set (Pos K)) (le : 𝒜' ≤ 𝒜) (T : ι → ∀ i : StageIndex₂, Oper N (R i.1) X (S i.2)) (V : Tower M K R)
    (h : NilIn t ϖ f G ((Functor.whiskerRight (NatTrans.pi fun i : StageIndex₂ => totMap (chainsRestrict X (S i.2) (𝔅 i) (le i.2))) (patchingFunctor x)).app V)
      fun ν => (Functor.whiskerRight (NatTrans.pi fun i : StageIndex₂ => totMap ((T ν i).nat (𝔅 i) (𝒜' i.2))) (patchingFunctor x)).app V) :
    NilIn t ϖ f G ((patchRes X S x 𝔅 le).app V) fun ν => (patchOp X S x 𝔅 𝒜' (T ν)).app V := h

theorem NilIn.bcx (D : Num F) {S : F.Lev} (𝔯 : Rings p W) (x : StageRingProduct 𝔯.R →+* A) (y : Datum N (StageRingProduct 𝔯.R) S) (B : Blk N M D.K) (𝒜 𝒜' : ℕ → Set (Pos D.K)) (le : 𝒜' ≤ 𝒜) (T : ι → D.Ops N S 𝔯.R) (V)
    (h : NilIn t ϖ f G ((patchRes D.X (D.lev S) x (fun i => parRel D.X (D.lev S i.2) (D.stageCharacter₂ y i) B) le).app V) fun ν => (patchOp _ _ x _ 𝒜' (T ν)).app V) :
    NilIn t ϖ f G (Y := (D.bcx x 𝒜 y B).obj V) (X := (D.bcx x 𝒜' y B).obj V) ((patchRes _ _ x _ le).app V) fun ν => (D.blockPatchedOperator x 𝒜' (T ν) y B).app V := h

theorem NilAt.bcx {𝒞 : StageIndex₂ → Type 1} [∀ i, Category.{0} (𝒞 i)] [∀ i, Preadditive (𝒞 i)] (𝔯 : Rings p W) (g : 𝔯.Λ →+* A) {Y : ∀ i : StageIndex₂, Pre ι (𝔯.R i.1) (𝒞 i)}
    {π : ∀ i, CochainComplex (𝒞 i) ℤ} {b} (w : ∀ i, Within b (π i)) (h : NilAt t ϖ f G (Pre.pi (𝔯.mod g) Y) (piCochainComplex₃.obj π))
    (D : Num F) {S : F.Lev} (y : Datum N (StageRingProduct 𝔯.R) S) (B : Blk N M D.K) (𝒜 𝒜' : ℕ → Set (Pos D.K)) (le : 𝒜' ≤ 𝒜) (T : ι → D.Ops N S 𝔯.R) (V : Tower M D.K 𝔯.R)
    (e : ∀ i : StageIndex₂, IsTot (Y i) (π i) (totMap (chainsRestrict D.X (D.lev S i.2) (parRel D.X (D.lev S i.2) (D.stageCharacter₂ y i) B) (le i.2))) (fun ν => totMap ((T ν i).nat _ _)) (V i)) :
    NilIn t ϖ f G (Y := (D.bcx (g.comp 𝔯.x) 𝒜 y B).obj V) (X := (D.bcx (g.comp 𝔯.x) 𝒜' y B).obj V) ((patchRes _ _ _ _ le).app V) fun ν => (D.blockPatchedOperator _ 𝒜' (T ν) y B).app V :=
  have := Nil.whiskerRight_patchedFunctor G 𝔯 g Y w h e
  .bcx G D 𝔯 _ y B 𝒜 𝒜' le T V (.patch G _ _ _ 𝒜 𝒜' le T V this)

end PatchedFunctors

end ArtinAllFields.EF.BlockStep₂
