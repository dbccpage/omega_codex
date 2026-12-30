import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.Defs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.AdicMatrixCoefficients
open CategoryTheory
open Pat (StageIndex₂)
open Sh (TruncatedStageRing StageRingProduct)
open EF.Op.BlockPoles (Steady)
variable {p : ℕ} [Fact p.Prime]

section
variable {N M : ℕ} {D : Setting p} (𝔫 : Sh.Num D.K) {S : D.K.Lev} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ] {y : Sh.Datum N Λ S}

theorem wt_eq {R : Type} [CommRing R] [Algebra ℤ_[p] R] {δ δ' : Fin N → _ →* Rˣ} {T} (h : ∀ k a, δ k (ArtinAllFields.Cx.part T a) = δ' k (ArtinAllFields.Cx.part T a)) : 𝔫.X.wt T δ = 𝔫.X.wt T δ' :=
  Finset.prod_congr rfl fun k _ => MonoidHom.ext fun t => by simp [h]

theorem baseChange_blkWild_between_stages {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {y : Sh.Datum N (StageRingProduct R) S} (ok : y.Ok) (i i' : StageIndex₂) (φ : R i.1 →+* R i'.1)
    (e : ∀ k h, φ ((y.δ k h).1 i) = (y.δ k h).1 i') : Nonempty (Sh.ComplexBaseChangeData φ (𝔫.ordWild y i) (𝔫.ordWild y i')) ∧
    ∀ {M} {B : Sh.Blk N M 𝔫.K}, B.V ⊆ ArtinAllFields.Cx.wild p _ → ∀ {π : Sh.Tower M 𝔫.K R}, Sh.IsTower B.V π → Sh.ComplexBaseChangeData φ (π i) (π i') →
      Nonempty (Sh.ComplexBaseChangeData φ ((𝔫.blkWild y B).obj π i) ((𝔫.blkWild y B).obj π i')) := by
  have := ok.ring
  have val {A A' : Type} [CommRing A] [CommRing A'] (z : Sh.Datum N A S) (f : A →+* A') (k h) : ((z.map f).δ k h).1 = f (z.δ k h) := rfl
  have const {A : Type} [CommRing A] (z : Sh.Datum N A S) : ∃ y : Sh.Datum N (StageRingProduct fun _ => A) S, ∀ i, y.at_ i = z := ⟨z.map (Pi.constRingHom _ _), fun _ => rfl⟩
  obtain ⟨z, hz⟩ := const (y.at_ i)
  have oz : z.Ok := ⟨ok.deep, fun _ => ok.ring _, fun j => by rw [hz]; exact ok.small i⟩
  have w := wt_eq 𝔫 (T := ArtinAllFields.Cx.wild p _) (δ := 𝔫.stageCharacter₂ z i) (δ' := 𝔫.stageCharacter₂ y i) fun k a => by rw [𝔫.stageCharacter_part_wild oz, 𝔫.stageCharacter_part_wild ok, hz]
  have w' := wt_eq 𝔫 (T := ArtinAllFields.Cx.wild p _) (δ := 𝔫.stageCharacter₂ (z.map (Sh.sqMap (R := fun _ => R i.1) (R' := fun _ => R i'.1) fun _ => φ)) i) (δ' := 𝔫.stageCharacter₂ y i') fun k a => by
    rw [𝔫.stageCharacter_part_wild (InductionComplexes.datum_valid_map oz (fun _ => ok.ring _) _), 𝔫.stageCharacter_part_wild ok, Units.ext_iff, val, val, val]
    generalize 𝔫.toH S a = h
    have k1 := congrArg (fun y => (y.δ k h).1) (hz i)
    rw [val, val, Pi.evalRingHom_apply, Pi.evalRingHom_apply] at k1
    exact (congrArg φ k1).trans (e k h)
  refine ⟨?_, fun le π ⟨t, t'⟩ h => ?_⟩
  · have ps {A : Type} [CommRing A] [Algebra ℤ_[p] A] {δ δ' : Fin N → _ →* Aˣ} {T} (h : 𝔫.X.wt T δ = 𝔫.X.wt T δ') : Sh.ps 𝔫.X T δ = Sh.ps 𝔫.X T δ' :=
      congrArg (fun 𝔅 => (Sh.ind 𝔅).obj (.trivial A Unit A)) (by simp only [Sh.psRel, h])
    rw [Sh.Num.ordWild, Sh.Num.ordWild, ← ps w, ← ps w']
    simpa only [Sh.Num.ordWild] using 𝔫.nonempty_baseChange_ordWild (R := fun _ => R i.1) (R' := fun _ => R i'.1) (fun _ => φ) oz i
  · have b := 𝔫.nonempty_baseChange_blkWild (R := fun _ => R i.1) (R' := fun _ => R i'.1) (fun _ => φ) oz le (π := fun _ => π i) (π' := fun _ => π i')
      (by first | exact ⟨fun _ => t i, t'.imp fun _ h _ => h i⟩ | exact ⟨t.imp fun _ h _ => h i, fun _ => t' i⟩) i h
    simpa only [Sh.Num.blkWild, Functor.pi_obj, Sh.par, Sh.parRel, w, w'] using b

variable (ok : y.st.Ok)
include ok

theorem steady_ord : Steady (𝔫.ordWild y.st) := fun e i φ => (baseChange_blkWild_between_stages 𝔫 ok i (e, 0) φ.toRingHom fun k h => φ.commutes (y.δ k h)).1

theorem steady_blk {B : Sh.Blk N M 𝔫.K} (le : B.V ⊆ ArtinAllFields.Cx.wild p _) {π : Sh.Tower M 𝔫.K (TruncatedStageRing Λ)} (t : Sh.IsTower B.V π) (h : Steady π) :
    Steady ((𝔫.blkWild y.st B).obj π) := fun e i φ => (baseChange_blkWild_between_stages 𝔫 ok i (e, 0) φ.toRingHom fun k h => φ.commutes (y.δ k h)).2 le t (h e i φ).some
end

variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} (𝔱 : ComplexChoices W D) (n b : ℕ) {S : D.K.Lev} (dp : S.IsDeep) (t : Test)
include dp

theorem steady : Steady (t.tower n b S 𝔱) ∧ ∃ c, 𝔱.𝔫.IsFin (𝔱.fr n S).y.st (p ^ c) (t.tower n b S 𝔱) := by
  have ok := InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp
  have nil (j) := (ok.ring j).nil
  have ord : Steady ((𝔱.fr n S).ord 𝔱.𝔫) ∧ ∃ c, 𝔱.𝔫.IsFin (𝔱.fr n S).y.st (p ^ c) ((𝔱.fr n S).ord 𝔱.𝔫) := ⟨steady_ord _ ok, 0, .ord⟩
  by_cases hb : b + D.N ≤ n + 1
  swap; · cases t <;> simpa only [Test.tower, ComplexChoices.comp, ComplexChoices.crit, ComplexChoices.onBlock, dif_neg hb] using ord
  have hj {j e} (φ : TruncatedStageRing (𝔱.fr n S).Λ j →ₐ[(𝔱.fr n S).Λ] TruncatedStageRing (𝔱.fr n S).Λ e) : (fun u => φ.toRingHom.comp ((algebraMap W _).comp (𝔱.j u))) = fun u => (algebraMap W _).comp (𝔱.j u) :=
    funext fun u => RingHom.ext fun a => φ.commutes (algebraMap W _ (𝔱.j u a))
  have hr {e} (i : StageIndex₂) (φ : TruncatedStageRing (𝔱.fr n S).Λ i.1 →ₐ[(𝔱.fr n S).Λ] TruncatedStageRing (𝔱.fr n S).Λ e) :
      (fun u k => φ.toRingHom (𝔱.roots n b S i u (k - 1))) = fun u k => 𝔱.roots n b S (e, 0) u (k - 1) := funext₂ fun u k => by
    simp only [ComplexChoices.roots, An.Places.ordRoots, ← map_zpow, ← map_inv, Units.val_mul]
    rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_pow, map_natCast]
    exact congrArg _ (congrArg₂ _ (φ.commutes _) (φ.commutes (algebraMap ℤ_[p] _ _)))
  cases t
  · exact ord
  · refine ⟨?_, InductionComplexes.fin_comp 𝔱 dp hb⟩
    rw [Test.tower, ComplexChoices.comp, InductionComplexes.onBlock_eq 𝔱 hb]
    refine steady_blk _ ok 𝔱.V.set_le (InductionComplexes.tower_comp 𝔱 dp _ _) fun e i φ => ?_
    obtain ⟨_, _, h⟩ := 𝔱.V.exists_baseChange_comm_toCrit 𝔱.V.𝒱 𝔱.V.k 0 (fun u k => 𝔱.roots n b S i u (k - 1)) (fun u => (algebraMap W _).comp (𝔱.j u)) (InductionComplexes.two_lt D) (nil _) φ.toRingHom
    obtain ⟨B, -⟩ := An.KosBC.cone h
    rw [hj, hr] at B; exact ⟨B⟩
  · refine ⟨?_, InductionComplexes.fin_crit 𝔱 dp hb⟩
    rw [Test.tower, ComplexChoices.crit, InductionComplexes.onBlock_eq 𝔱 hb]
    refine steady_blk _ ok 𝔱.V.set_le ((𝔱.V.isTest_crit _ _ _ nil _ _ _ (InductionComplexes.two_lt D)).isTower _) fun e i φ => ?_
    have B := 𝔱.V.nonempty_baseChange_critical_test 𝔱.V.𝒱 𝔱.V.k 0 (fun u k => 𝔱.roots n b S i u (k - 1)) (fun u => (algebraMap W _).comp (𝔱.j u)) (InductionComplexes.two_lt D) (nil _) φ.toRingHom
      (algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w))
    rwa [hj, hr, show φ.toRingHom _ = _ from φ.commutes _] at B

end ArtinAllFields.EF.RankInduction₂.Purity₃.AdicMatrixCoefficients
