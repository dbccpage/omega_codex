import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open CategoryTheory IsLocalRing Gal Filter MC
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] {D : Setting p} {n b c c' a a' : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {w w' r : Bool} {f : OO ν.Λ →+* k}

scoped instance (𝔣 : Frame W n S) : ArtinSoluble.CA.IsCNL 𝔣.Λ := {}

abbrev hm {Y : ArtinAllFields.OperatorCalculus.Cx k} (j : ℤ) (T : Y ⟶ Y) : Module.End k (Y.homology j) := (HomologicalComplex.homologyMap T j).hom

structure NumberedSubdatum (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (c a : ℕ) (w : Bool) where
  le : c + a ≤ n
  y : Sh.Datum (a + 1) ν.Λ S
  ok : y.st.Ok
  nb : y.st.Numbered
  δ : ∀ i, y.δ i = ν.y.δ (sh c i)
  φ : (𝔱.fr a S).Λ →ₐ[W] ν.Λ
  same : y.Same ((𝔱.fr a S).y.map φ.toRingHom)
  φ_w : φ (.X (𝔱.fr a S).w) = bif w then algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w) else 0
  st : ∀ j, Sh.TruncatedStageRing (𝔱.fr a S).Λ j →+* Sh.TruncatedStageRing ν.Λ j
  st_eq : ∀ j z, st j (algebraMap (𝔱.fr a S).Λ _ z) = algebraMap ν.Λ _ (φ z)
  oo : OO (𝔱.fr a S).Λ →+* OO ν.Λ
  loc : IsLocalHom oo
  ultrapowerMap_lim : ∀ z, oo (Sh.lim _ z) = Sh.lim _ fun i => st i.1 (z i)

namespace NumberedSubdatum
variable (ω : NumberedSubdatum ν c a w)

abbrev push (X : (𝔱.fr a S).Ops 𝔱.𝔫) : 𝔱.𝔫.Ops (a + 1) S (Sh.TruncatedStageRing ν.Λ) := 𝔱.𝔫.push S (fun i => ω.st i.1) X

inductive IsFac (f : OO ν.Λ →+* k) (b : ℕ) : Test → ∀ Y : ArtinAllFields.OperatorCalculus.Cx k, (𝔱.𝔫.Ops (a + 1) S (Sh.TruncatedStageRing ν.Λ) → (Y ⟶ Y)) → 𝔱.𝔫.CentralCharacters (Sh.TruncatedStageRing ν.Λ) → Prop
  | ord : IsFac f b .ord (𝔱.𝔫.patchedFlagComplex (f.comp (Sh.lim _)) ⊥ ω.y.st) (𝔱.𝔫.patchedOperatorEnd _ ⊥ · ω.y.st) (𝔱.𝔫.ordinaryCentralChars ω.y.st)
  | blk {t} (ne : t ≠ .ord) (hw : w) (h : b + D.N ≤ a + 1) : IsFac f b t ((𝔱.𝔫.bcx (f.comp (Sh.lim _)) ⊥ ω.y.st (block 𝔱 h)).obj (ν.test (c + b) t))
    (fun X => (𝔱.𝔫.blockPatchedOperator _ ⊥ X ω.y.st (block 𝔱 h)).app _) (𝔱.𝔫.blockCentralChars ω.y.st (block 𝔱 h) (ν.test (c + b) t))

end NumberedSubdatum
variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱}

structure StageUnits (𝔷 : ZetaOperatorFamily 𝔱) (n : ℕ) (S : D.K.Lev) where
  μ : 𝔷.Kind → 𝔸 (𝔱.fr n S).Λ (wildLev D.K).H
  c : 𝔷.Kind → StageIndex₂ → W

namespace StageUnits
variable (υ : StageUnits 𝔷 n S)

def val (κ : 𝔷.Kind) (c : ThetaCoefficientIndex D.K) (i : StageIndex₂) : (𝔱.fr n S).Λ := MvPowerSeries.C (υ.c κ i) * co (glob (wildLev D.K) c.S (υ.μ κ)) c.U c.g c.k

def Near (u : 𝔷.Units n S) (g : OO (𝔱.fr n S).Λ →+* k) : Prop := ∀ κ (c : ThetaCoefficientIndex D.K), g (co (glob (wildLev D.K) c.S (u κ).1) c.U c.g c.k) = g (ultraLimitHom _ (υ.val κ c))

def pairs (c : ThetaCoefficientIndex D.K) (N : ℕ) : List ((c.S.LevelClassGroup × ℤ) × c.S.LevelClassGroup × ℤ) :=
  let s := (Set.finite_range fun q : c.S.LevelClassGroup ⧸ c.U.toSubgroup => q.out).toFinset ×ˢ Finset.Icc (-N : ℤ) N
  (s ×ˢ s).toList

def ser (ω : NumberedSubdatum ν c a w) (ω' : NumberedSubdatum ν c' a' w') (l : 𝔷.Kind × ThetaCoefficientIndex D.K) (i : StageIndex₂) (N : ℕ) : Sh.BdVal (a + 1) (a' + 1) (Sh.TruncatedStageRing ν.Λ i.1) 𝔱.𝔫.X (𝔱.𝔫.lev S i.2) :=
  let z (s : ℕ) := (pairs l.2 N).getD s 1
  ((pairs l.2 N).length,
    fun s => algebraMap _ (Sh.TruncatedStageRing ν.Λ i.1) (υ.val l.1 ⟨l.2.S, l.2.U, l.2.g / ((z s).1.1 * (z s).2.1), l.2.k - ((z s).1.2 + (z s).2.2)⟩ i) •
      ω.push (𝔷.op a S (l.1, ⟨l.2.S, l.2.U, (z s).1.1, (z s).1.2⟩)) i,
    fun s => ω'.push (𝔷.op a' S (l.1, ⟨l.2.S, l.2.U, (z s).2.1, (z s).2.2⟩)) i)

end StageUnits

def Times' (u : 𝔷.Units n S) (g : OO (𝔱.fr n S).Λ →+* k) (a a' c : (𝔷.zetaAlphabet r S).L → k) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : ArtinSoluble.CA.IsCNL B) (φ : B →+* k) (f : OO (𝔱.fr n S).Λ →+* B) (_ : IsLocalHom f), f.Finite ∧ Function.Injective φ ∧ φ.comp f = g ∧
    ∀ κ T, ∃ (m : ℕ) (x x' : Fin m → k) (μ μ' : _), ZetaOperatorFamily.IsMeas φ κ T a x μ ∧ ZetaOperatorFamily.IsMeas φ κ T a' x' μ' ∧
      ZetaOperatorFamily.IsMeas φ κ T c (fun i : Fin m × Fin m => x i.1 * x' i.2) fun i => glob (wildLev D.K) T (measureRingMap f (u κ).1) * μ i.1 * μ' i.2

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
