import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedFrameDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {R : Type} [CommRing R]


inductive Test | ord | comp | crit
def Test.of (o : Bool) : Test := bif o then .ord else .comp

variable (𝔱 n b S) in
def Test.tower : Test → (𝔱.fr n S).Tower 𝔱.𝔫 | .ord => (𝔱.fr n S).ord 𝔱.𝔫 | .comp => 𝔱.comp n b S | .crit => 𝔱.crit n b S

variable (W n b S) in
def Test.ideal : Test → Ideal (𝕋 (OO W) D.K n)
  | .ord => rel₀ _ n S ⊔ .span {(uT _ _ n).w} | .comp => fixed _ n b S | .crit => rel₀ _ n S ⊔ relWt _ n (blk D b)

def SubKer {L V : Type} [AddCommGroup V] [Module R V] {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} (res : Y ⟶ Y') (op : L → (Y ⟶ Y)) (ρ : L → Module.End R V) : Prop :=
  ∃ op' : L → (Limits.kernel res ⟶ Limits.kernel res), (∀ l, op' l ≫ Limits.kernel.ι res = Limits.kernel.ι res ≫ op l) ∧ Sub _ op' ρ

variable (𝔱 C S) in
abbrev faces (𝔈 : Set Bool) := 𝔱.𝔫.faces (C.edge + 1) (n - C.edge) S 𝔈

variable (𝔱) in
def block (h : b + D.N ≤ n + 1) : Sh.Blk (n + 1) D.N 𝔱.𝔫.K := ⟨𝔱.V.set, fun _ => b, fun _ => h⟩

namespace NumberedSplittingAlgebra
variable (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (b)

def test : Test → Sh.Tower D.N 𝔱.𝔫.K (Sh.TruncatedStageRing ν.Λ)
  | .crit => fun i => 𝔱.V.critTest (fun u => (algebraMap W _).comp (𝔱.j u)) (algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w)) 0 fun u k => ν.st _ (𝔱.roots n b S i u k)
  | _ => fun i => CochainComplex.mappingCone (𝔱.V.toCrit 0 (fun u k => ν.st _ (𝔱.roots n b S i u (k - 1))) 𝔱.V.𝒱 𝔱.V.k fun u => (algebraMap W _).comp (𝔱.j u))

structure OnFace (𝔞 : LevelAlphabet 𝔱 S) (C : Cut n) (t : Test) (s : Bool) (M : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L) (f : OO ν.Λ →+* M.k) : Prop where
  ov : f.comp ν.oo = M.g.comp (𝔱.fr n S).ι
  disc : f (Sh.lim _ ν.y.st.disc) ≠ 0
  ord : t = .ord → SubKer (𝔱.𝔫.ordinaryRestriction (f.comp (Sh.lim _)) ν.y.st (faces S 𝔱 C {s}) (faces S 𝔱 C ∅)) (fun l => 𝔱.𝔫.patchedOperatorEnd _ _ (𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) (𝔞.ops n l)) _) (M.full S)
  blk : t ≠ .ord → ∃ h : b + D.N ≤ n + 1, SubKer (Y := (𝔱.𝔫.bcx (f.comp (Sh.lim _)) (faces S 𝔱 C {s}) ν.y.st (block 𝔱 h)).obj (ν.test b t))
    (Y' := (𝔱.𝔫.bcx (f.comp (Sh.lim _)) (faces S 𝔱 C ∅) ν.y.st (block 𝔱 h)).obj (ν.test b t))
    ((Sh.patchRes _ _ _ _ (𝔱.𝔫.faces_mono (Set.empty_subset {s}))).app (ν.test b t))
    (fun l => (𝔱.𝔫.blockPatchedOperator _ _ (𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) (𝔞.ops n l)) _ _).app _) (M.full S)

def Splits (C : Cut n) (f : OO ν.Λ →+* R) (g : C.𝕋₃ (OO W) D.K →+* R) : Prop := ∀ v : Sh.Tame S,
  ((uT (OO W) D.K C.k).Q ⟨v.1.1, v.2⟩).map (g.comp (C.in₁ _ _).toRingHom) =
    ∏ i : Fin (C.k + 1), (Polynomial.X - Polynomial.C (f (ultraLimitHom _ fun _ => (ν.y.δ (sh C.c i) v.φ).1) - 1))

end NumberedSplittingAlgebra

def LevelAlphabet.OccursInTower (𝔞 : LevelAlphabet 𝔱 S) (τ : (𝔱.fr n S).Tower 𝔱.𝔫) (M : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L) : Prop :=
  M.Simple ∧ Sub ((𝔱.fr n S).cx τ M.g) (fun l => (𝔱.fr n S).op τ M.g (𝔞.ops n l)) (M.full S)

def LevelAlphabet.Only (𝔞 : LevelAlphabet 𝔱 S) {k : Type} [Field k] (g : 𝕋 (OO W) D.K n →+* k) (θ : 𝔞.L → k) : Prop :=
  ∀ (M : GeometricPointModule _ 𝔞.L) (φ : k →+* M.k), M.g = φ.comp g → 𝔞.OccursInTower ((𝔱.fr n S).ord 𝔱.𝔫) M → ∀ l, M.ρ l = φ (θ l) • 1

end ArtinAllFields.EF.RankInduction₂.Purity₃
