import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.NumberedSubdatum
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.OrdinaryComplexEquivalence
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.OrderingAction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open CategoryTheory IsLocalRing Gal Filter MC
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] {D : Setting p} {n b c c' a a' : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {w w' r : Bool} {f : OO ν.Λ →+* k}

variable (dp : S.IsDeep)
include dp

variable (ν w) in
theorem nonempty_numberedSubdatum (le : c + a ≤ n) : Nonempty (NumberedSubdatum ν c a w) := by
  have hp : (p : ν.Λ) ∈ maximalIdeal _ := NumberedRoots.p_of ((algebraMap (𝔱.fr n S).Λ ν.Λ).comp MvPowerSeries.C)
  obtain ⟨y, sm, nb, δ⟩ := NumberedSubdatumExistence.exists_sub (n := a) ν.small ν.nb (sh c)
  obtain ⟨φ, _, same, hw⟩ := NumberedSubdatumExistence.exists_hom dp (𝔱.fr a S) hp sm nb (x := bif w then algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w) else 0)
    (fun i x o => by
      have := ν.same.δ (sh c i) x
      rw [NumberedRoots.torsion_wildProjection_of_isOfFinOrder dp o] at this
      simp [δ, this, Sh.Datum.map, (𝔱.fr n S).tors _ x o]) (by cases w; exacts [zero_mem _, map_nonunit _ _ (Fr.X_mem _)])
  obtain ⟨st, oo, e, l, e'⟩ := NumberedSubdatumExistence.exists_st φ.toRingHom
  exact ⟨le, y, sm.ok dp hp, NumberedRootTwist.numbered_map nb _, δ, φ, same, hw, st, e, oo, l, e'⟩

omit dp in
theorem NumberedSubdatum.val_sh (ω : NumberedSubdatum ν c a w) (i : Fin (a + 1)) : (sh c i : Fin (n + 1)).1 = c + i := Nat.mod_eq_of_lt (by have := ω.le; omega)

omit dp in
seal An.Places.ordRoots in
set_option maxHeartbeats 800000 in
theorem NumberedSubdatum.roots_eq (ω : NumberedSubdatum ν c a w) (h : b + D.N ≤ a + 1) (i : StageIndex₂) (u : 𝔱.V.ι) (j : Fin D.N) : ν.st i.1 (𝔱.roots n (c + b) S i u j) = ω.st i.1 (𝔱.roots a b S i u j) := by
  have zp {A : Type} [CommRing A] [Algebra ℤ_[p] A] (φ : A →+* Sh.TruncatedStageRing ν.Λ i.1) (t) : φ (algebraMap ℤ_[p] _ t) = algebraMap _ _ t := NumberedRootTwist.padicInt_ringHom_ext_of_isNilpotent (ω.ok.ring _).nil (φ.comp _) _ t
  have wi {N} {y z : Sh.Datum N ν.Λ S} (h : y.Same z) (j g) : (z.δ j (S.loc (𝔱.V.idx u).1.1.place g)).1 = y.δ j (S.loc (𝔱.V.idx u).1.1.place g) := by rw [← NumberedRoots.wildProjection_loc, h.δ]
  refine (Ex.TransportLemmas.map_rts_eq_rts 𝔱.V (y := (𝔱.fr n S).y.st) (sh (c + b)) (z := ν.y.st) (sh (c + b)) (ν.st i.1).toRingHom (zp _) fun g => ?_).trans
    (Ex.TransportLemmas.map_rts_eq_rts 𝔱.V (y := (𝔱.fr a S).y.st) (sh b) _ (ω.st i.1) (zp _) fun g => ?_).symm
  · exact ((ν.st i.1).commutes _).trans (congrArg (algebraMap ν.Λ (Sh.TruncatedStageRing ν.Λ i.1)) (wi ν.same _ _))
  · have := wi ω.same (sh b j) g.1
    rw [ω.δ, show (sh c (sh b j : Fin (a + 1)) : Fin (n + 1)) = sh (c + b) j from Fin.ext (by rw [ω.val_sh, InductionComplexes.sh_val h, InductionComplexes.sh_val (by have := ω.le; omega), add_assoc])] at this
    exact (ω.st_eq _ _).trans (congrArg (algebraMap ν.Λ (Sh.TruncatedStageRing ν.Λ i.1)) this)

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.bcx Sh.Num.blockPatchedOperator Sh.Num.ordWild Sh.Num.patchedFlagComplex Sh.Num.patchedOperatorEnd An.Places.test
set_option maxHeartbeats 400000

theorem NumberedSubdatum.IsFac.equiv {ω : NumberedSubdatum ν c a w} {t Y op 𝒵} (h : ω.IsFac f b t Y op 𝒵) (un : p * f (Sh.lim _ ν.y.st.disc) ≠ 0) {g : 𝕋 (OO W) D.K a →+* k}
    (ov : f.comp ω.oo = g.comp (𝔱.fr a S).ι) :
    ∃ e : HomotopyEquiv ((𝔱.fr a S).cx (t.tower a b S 𝔱) g) Y, ∀ X, ArtinAllFields.OperatorCalculus.Htpy ((𝔱.fr a S).op _ g X ≫ e.hom) (e.hom ≫ op (ω.push X)) := by
  have ok := InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr a S) dp
  have nil (j) := (ok.ring j).nil
  have l : (algebraMap ν.Λ (Sh.StageRingProduct (Sh.TruncatedStageRing ν.Λ))).comp ω.φ.toRingHom = (Sh.sqMap (R := Sh.TruncatedStageRing (𝔱.fr a S).Λ) fun i => ω.st i.1).comp (algebraMap _ _) :=
    RingHom.ext fun z => funext fun i => (ω.st_eq i.1 z).symm
  have same := (congrArg (fun r => ω.y.st.Same ((𝔱.fr a S).y.map r)) l).mp (NumberedRootTwist.same_map ω.same _)
  have ae : Sh.FactorsThroughGerm (f.comp (Sh.lim _)) := (Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing ν.Λ)) (Sh.isLim_lim ν.Λ)).comp f
  have hx : g.comp (𝔱.fr a S).x = (f.comp (Sh.lim _)).comp (Sh.sqMap (R := Sh.TruncatedStageRing (𝔱.fr a S).Λ) fun i => ω.st i.1) :=
    RingHom.ext fun z => (RingHom.congr_fun ov (Sh.lim _ z)).symm.trans (congrArg f (ω.ultrapowerMap_lim z))
  replace un : IsUnit (p * f.comp (Sh.lim _) ω.y.st.disc) := isUnit_of_dvd_unit (mul_dvd_mul_left _ (map_dvd (f.comp (Sh.lim _))
    (NumberedRootTwist.disc_dvd (y := ν.y.st) ⟨sh c, fun i j => by simp [Fin.ext_iff, ω.val_sh]⟩ fun i => congrArg (MonoidHom.comp _) (ω.δ i)))) un.isUnit
  delta Frame.op Frame.cx
  induction h with
  | ord => exact NumberedRootTwist.equiv_ord 𝔱.𝔫 ok ω.ok ω.nb (fun i => ω.st i.1) same ae hx un rfl
  | @blk t ne hw h =>
  subst hw
  obtain ⟨_, d⟩ := InductionComplexes.roots_dvd (n := a) (b := b) (S := S) 𝔱
  obtain ⟨s, e, e'⟩ : ∃ s, t.tower a b S 𝔱 = 𝔱.onBlock a b S (NumberedRootTwist.tw 𝔱.V (fun _ u => (algebraMap W _).comp (𝔱.j u)) (fun _ => algebraMap (𝔱.fr a S).Λ _ (.X (𝔱.fr a S).w)) (𝔱.roots a b S) s) ∧
      ν.test (c + b) t = NumberedRootTwist.tw 𝔱.V (fun _ u => (algebraMap W _).comp (𝔱.j u)) (fun _ => algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w)) (fun i u k => ν.st _ (𝔱.roots n (c + b) S i u k)) s := by
    cases t
    exacts [absurd rfl ne, ⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩]
  simp only [ω.roots_eq h] at e'
  refine NumberedRootTwist.equiv_blk 𝔱.𝔫 (B := block 𝔱 h) ok ω.ok ω.nb (fun i => ω.st i.1) same ae hx un
    𝔱.V.set_le (NumberedRootTwist.isTest_tw _ _ _ _ nil d s).1 (NumberedRootTwist.isTest_tw _ _ _ _ nil d s).2.2 (ν.isTest dp t).1 ?_ (e.trans (InductionComplexes.onBlock_eq 𝔱 h _))
  rw [e']
  exact NumberedRootTwist.nonempty_baseChange_criticalTest _ _ _ _ nil (fun i => ω.st i.1) (fun i u z => (ω.st_eq i.1 (algebraMap W _ (𝔱.j u z))).trans (congrArg (algebraMap ν.Λ (Sh.TruncatedStageRing ν.Λ i.1)) (ω.φ.commutes _)))
    (fun i => (ω.st_eq i.1 _).trans (congrArg (algebraMap ν.Λ (Sh.TruncatedStageRing ν.Λ i.1)) ω.φ_w)) s

theorem NumberedSubdatum.exists_over (ω : NumberedSubdatum ν c a w) (f : OO ν.Λ →+* k) :
    ∃ g : 𝕋 (OO W) D.K a →+* k, f.comp ω.oo = g.comp (𝔱.fr a S).ι ∧ rel₀ _ a S ≤ RingHom.ker g := by
  obtain ⟨κ, e, z, -⟩ := (𝔱.fr a S).exists_retr
  exact ⟨(f.comp ω.oo).comp κ, by rw [RingHom.comp_assoc _ κ, e, RingHom.comp_id], fun _ m => (congrArg (f.comp ω.oo) (z m)).trans (RingHom.map_zero _)⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
