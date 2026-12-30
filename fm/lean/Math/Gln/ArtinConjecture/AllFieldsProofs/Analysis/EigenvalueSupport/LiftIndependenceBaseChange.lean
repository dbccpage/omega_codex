import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.Eigenvalues
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.FiniteSlope
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.RootPermutation
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.LocalReciprocity
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.Ultrapower
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.InducedTowerSupport.Iff3
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory ArtinAllFields.Cx ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.Sh

section wt
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (T : Set (Pl K))

theorem part_sdiff (V : Set (Pl K)) (a : (Af K)ˣ) (one : ∀ v ∈ V, ev v a.val = 1) : part (T \ V) (part T a) = part T a := by
  refine ArtinAllFields.Cx.Lc.idele_ext fun v => ?_
  have := fun h => one v h
  by_cases hT : v ∈ T <;> by_cases hV : v ∈ V <;> simp [hT, hV]
  exact (Units.ext (this hV)).symm

theorem wt_congr (V : Set (Pl K)) {δ δ' : Fin N → (Af K)ˣ →* Rˣ} (h : ∀ i a, part (T \ V) a = a → δ i a = δ' i a) (t : Fin N → (Af K)ˣ)
    (one : ∀ v ∈ V, ∀ i, ev v (t i).val = 1) : X.wt T δ t = X.wt T δ' t := by
  simp only [Side.wt, MonoidHom.finsetProd_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [h i _ (part_sdiff T V (t i) fun v hv => one v hv i)]

theorem parRel_congr (B : Blk N N K) {δ δ' : Fin N → (Af K)ˣ →* Rˣ} (h : ∀ i a, part (T \ B.V) a = a → δ i a = δ' i a) :
    parRel X T δ B = parRel X T δ' B := by
  ext b
  refine exists_congr fun t => and_congr_right fun ht => ?_
  rw [wt_congr X T B.V h t fun v hv i => ht.one v i ⟨hv, by have := B.le v; omega, by have := B.le v; omega⟩]
end wt

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Num D.K}

theorem blk_congr {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {S : D.K.Lev} {N : ℕ} (B : Blk N N 𝔫.K) (y y' : Datum N (StageRingProduct R) S)
    (h : ∀ (i : StageIndex₂) k a, part (ArtinAllFields.Cx.wild p 𝔫.K \ B.V) a = a → 𝔫.stageCharacter₂ y i k a = 𝔫.stageCharacter₂ y' i k a) : 𝔫.blkWild y B = 𝔫.blkWild y' B := by
  have e (i : StageIndex₂) := congrArg (fun 𝔅 => onComplexes (ind 𝔅)) (parRel_congr 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) B (h i))
  delta Num.blkWild
  exact congrArg Functor.pi (funext e)

theorem occurrence_congr_datum {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {S : D.K.Lev} {N M : ℕ} {L ι : Type} [Field L] {x : StageRingProduct R →+* L} {t : ι → L}
    {B : Blk N M 𝔫.K} {T : ι → 𝔫.Ops N S R} {α : Tower M 𝔫.K R} (y y' : Datum N (StageRingProduct R) S) (hη : y.η = y'.η) (hs : y.s = y'.s)
    (hb : 𝔫.blkWild y B = 𝔫.blkWild y' B) : SmallSlope.EigensystemOccurs₃ t x y B T α ↔ SmallSlope.EigensystemOccurs₃ t x y' B T α := by
  obtain ⟨δ, η, s⟩ := y
  obtain ⟨δ', η', s'⟩ := y'
  subst hη hs
  have key (W : Tower N 𝔫.K R) : SmallSlope.Has t (RankInduction₂.InductionComplexes.ops x ⟨δ, η, s⟩ T W) ↔ SmallSlope.Has t (RankInduction₂.InductionComplexes.ops x ⟨δ', η, s⟩ T W) := Iff.rfl
  constructor
  · intro o
    have h := o.out
    rw [hb] at h
    exact ⟨(key _).1 h⟩
  · intro o
    refine ⟨?_⟩
    rw [hb]
    exact (key _).2 o.out

theorem rIsog_qIsog {R G : Type} [CommRing R] [Group G] {u : ℕ} {A B : RepCochainComplex R G} {f : A ⟶ B} (h : IsIsogenyHomotopyEquivUpTo u f) : IsIsogenyQuasiIsoUpToScalar ((u : R) ^ 2) f := by
  have k : IsIsogenyQuasiIsoUpToScalar (1 : R) (𝟙 B) := fun i x y hx hy => ⟨y, 0, by simpa using hy, by simp⟩
  simpa using h.qIsog_comp k

variable (V : Block D 𝔫)

theorem exists_local_element_off_block {S : D.K.Lev} {w : Pl 𝔫.K} (h : w ∈ ArtinAllFields.Cx.wild p 𝔫.K) (nv : w ∉ V.set) (x : (Af 𝔫.K)ˣ) (hx : part {w} x = x) :
    ∃ (v : EveryFieldAutomorphy.PrimeOutsideSet D) (g : ArtinAllFields.Gal.Dec v.1.1), 𝔫.toH S x = S.loc v.1.1.place g.1 := by
  obtain ⟨P, rfl⟩ := ArtinSoluble.C.Zeta.ArtinReciprocity.place_surjective₂ 𝔫.fld w
  have hp0 : 𝔫.pl (D.K.prime (.ofQ p P)) 0 = FieldType₂.under 𝔫.fld P := 𝔫.gen_const P 0
  have wd : ArtinAllFields.Gal.Wild (D.K.prime (.ofQ p P)) := (𝔫.stagePlace_wild _ 0).1.1 (by rw [hp0]; exact h)
  have off : (D.K.prime (.ofQ p P)).place ∉ D.V := fun m => nv <| by
    rw [V.set_eq]
    exact ⟨P, BlockExistence.mem_V (D.K.prime_place _).symm m, rfl⟩
  have wi : part (ArtinAllFields.Cx.wild p 𝔫.K) x = x := by
    conv_lhs => rw [← hx, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
    exact hx
  obtain ⟨g, hg, -⟩ := BlockExistence.exists_sym 𝔫 S rfl (x := x) (by rw [hp0]; exact hx) wi
  exact ⟨⟨⟨_, wd⟩, off⟩, g, hg⟩

def baseChangeRowVectors {R R' : Type} [CommRing R] [CommRing R'] {N : ℕ} {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒲 : Emb p K → Weight N) (k : ℤ) (j : NormalClosureIntegers K →+* R) (f : R →+* R') :
    LocalMonoidModule.LocalModuleBaseChange f (LocalMonoidModule.rows' 𝒲 k j) (LocalMonoidModule.rows' 𝒲 k (f.comp j)) where
  η := ⟨⟨(f ∘ ·), fun _ _ => funext fun _ => map_add f _ _⟩, fun _ _ => funext fun _ => map_mul f _ _⟩
  bc := ⟨_, Pi.basisFun R (∀ σ, (𝒲 σ).d), Pi.basisFun R' _, fun u => funext fun v => by
    change f (Pi.basisFun R _ u v) = Pi.basisFun R' _ u v
    by_cases v = u <;> simp [*]⟩
  act _ x := funext fun u => (map_mul f _ _).trans (congrArg _ (RingHom.map_vecMul f _ x u))

theorem ind_rows' {R R' : Type} [CommRing R] [CommRing R'] (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (nil : IsNilpotent (p : R)) (f : R →+* R')
    (k : V.ι → ℤ) (𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight D.N) :
    Nonempty (ComplexBaseChangeData f (Sh.one.obj (V.ind fun u => LocalMonoidModule.rows' (𝒲 u) (k u) (j u))) (Sh.one.obj (V.ind fun u => LocalMonoidModule.rows' (𝒲 u) (k u) (f.comp (j u))))) := by
  have a := V.toPlaces.good_rows' k j nil 𝒲
  have g := V.toPlaces.good_rows' k (fun u => f.comp (j u)) (by simpa using nil.map f) 𝒲
  obtain ⟨η, i, t⟩ := V.exists_baseChange_piTensorProduct fun u => baseChangeRowVectors (𝒲 u) (k u) (j u) f
  obtain ⟨w, hw, -, -⟩ := a.exists_baseChange_induction_hecke g _ i t
  obtain ⟨c, -⟩ := KosBC.single w hw
  exact ⟨c⟩

end ArtinAllFieldsProofs.InducedTowerSupport.Iff3
