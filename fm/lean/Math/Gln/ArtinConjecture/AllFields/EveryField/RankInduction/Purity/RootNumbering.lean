import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.StageComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Correspondence
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CriticalTestBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}

instance (𝔣 : Frame W n S) [Fact S.IsDeep] : Nonempty (NumberedSplittingAlgebra 𝔣) := NumberedRoots.nonempty_selfNumbering 𝔣 Fact.out

namespace NumberedSplittingAlgebra
variable (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (dp : S.IsDeep) {R : Type} [CommRing R]
include dp

theorem ok : ν.y.st.Ok ∧ ν.oo.Finite ∧ ν.oo.Flat := ⟨ν.isOk dp, ν.finite_flat.2⟩

theorem exists_point [ArtinSoluble.CA.IsCNL R] {g : 𝕋 (OO W) D.K n →+* R} [IsLocalHom g] (k : rel₀ _ n S ≤ RingHom.ker g) {δ} (h : Numbers S ((uT _ _ n).map g) δ) :
    ∃! f : OO ν.Λ →+* R, f.comp ν.oo = g.comp (𝔱.fr n S).ι ∧ ∀ i a, f (ultraLimitHom _ fun _ => (ν.y.δ i a).1) = δ i a := by
  have := Sh.SolutionCorrespondence.local_ι (𝔱.fr n S)
  refine (ν.point dp (g.comp (𝔱.fr n S).ι) h.small (fun v a i => (h.wild v a i).trans ((RingHom.sub_mem_ker_iff g).1 (k ((𝔱.fr n S).δ v a i))).symm)
    ⟨fun v => funext fun i => ?_, fun v i => (h.chart ⟨v.1.1, v.2⟩ v.1.2 i).trans ?_⟩).imp fun _ => And.right
  · refine (congrArg g ((𝔱.fr n S).s v i)).trans ((NumberedRoots.map_auxCoefficient g (NumberedRoots.qOf ((uT _ _ n).a ⟨v.1.1, v.2⟩)) i).trans ?_)
    rw [NumberedRoots.map_qOf, ← NumberedRoots.sP_rt_eq_esym]; exact congrArg (NumberedRoots.sP n · i) (h.roots ⟨v.1.1, v.2⟩ v.1.2)
  · exact congrArg (fun a : Fin (n + 1) → R => 1 + (poly a).eval ((δ i v.φ).1 - 1)) (funext fun j => congrArg g ((𝔱.fr n S).η v j).symm)

theorem isTest (t) : Sh.IsTower 𝔱.V.set (ν.test b t) ∧ Sh.IsTest p 𝔱.V.set (ν.test b t) ∧ ∃ c, Sh.IsSlope p 𝔱.V.set (p ^ c) (ν.test b t) := by
  obtain ⟨c, d⟩ := InductionComplexes.roots_dvd (n := n) (b := b) (S := S) 𝔱
  have := NumberedRootTwist.isTest_tw (R := Sh.TruncatedStageRing ν.Λ) 𝔱.V (fun _ u => (algebraMap W _).comp (𝔱.j u)) (fun _ => algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w)) (fun i u k => ν.st _ (𝔱.roots n b S i u k))
    (fun j => ((ν.ok dp).1.ring j).nil) (c := c) fun i u a => by simpa only [map_pow, map_natCast] using map_dvd (ν.st i.1) (d i u a)
  cases t
  exacts [this false, this false, this true]

variable {g : 𝕋 (OO W) D.K n →+* R} {f : OO ν.Λ →+* R} (ov : f.comp ν.oo = g.comp (𝔱.fr n S).ι) (un : IsUnit (p * f (Sh.lim _ ν.y.st.disc)))
include ov un

theorem equiv_ord : ∃ e : HomotopyEquiv ((𝔱.fr n S).cx ((𝔱.fr n S).ord 𝔱.𝔫) g) (𝔱.𝔫.patchedFlagComplex (f.comp (Sh.lim _)) ⊥ ν.y.st),
    ∀ X, ArtinAllFields.OperatorCalculus.Htpy ((𝔱.fr n S).op _ g X ≫ e.hom) (e.hom ≫ 𝔱.𝔫.patchedOperatorEnd _ _ (𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) X) _) := by
  obtain ⟨_, ⟨e, rfl⟩, h⟩ := ν.exists_homotopyEquivalence_ord_ocx dp 𝔱.𝔫 ov (isUnit_of_mul_isUnit_right un)
  exact ⟨e, fun X => ⟨.ofEq (h X)⟩⟩

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.bcx Sh.Num.blockPatchedOperator An.Places.test in
theorem equiv_blk (h : b + D.N ≤ n + 1) {t : Test} (ne : t ≠ .ord) :
    ∃ e : HomotopyEquiv ((𝔱.fr n S).cx (t.tower n b S 𝔱) g) ((𝔱.𝔫.bcx (f.comp (Sh.lim _)) ⊥ ν.y.st (block 𝔱 h)).obj (ν.test b t)),
      ∀ X, ArtinAllFields.OperatorCalculus.Htpy ((𝔱.fr n S).op _ g X ≫ e.hom) (e.hom ≫ (𝔱.𝔫.blockPatchedOperator _ _ (𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) X) _ _).app _) := by
  have ok := InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp
  have nil (j) := (ok.ring j).nil
  obtain ⟨c, d⟩ := InductionComplexes.roots_dvd (n := n) (b := b) (S := S) 𝔱
  obtain ⟨s, e, e'⟩ : ∃ s, t.tower n b S 𝔱 = 𝔱.onBlock n b S (NumberedRootTwist.tw 𝔱.V (fun _ u => (algebraMap W _).comp (𝔱.j u)) (fun _ => algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w)) (𝔱.roots n b S) s) ∧
      ν.test b t = NumberedRootTwist.tw 𝔱.V (fun _ u => (algebraMap W _).comp (𝔱.j u)) (fun _ => algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w)) (fun i u k => ν.st _ (𝔱.roots n b S i u k)) s := by
    cases t
    exacts [absurd rfl ne, ⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩]
  have k : (algebraMap ν.Λ (Sh.StageRingProduct (Sh.TruncatedStageRing ν.Λ))).comp (algebraMap (𝔱.fr n S).Λ _) = (Sh.sqMap (R := Sh.TruncatedStageRing (𝔱.fr n S).Λ) fun i => (ν.st i.1).toRingHom).comp (algebraMap _ _) :=
    RingHom.ext fun a => funext fun i => ((ν.st i.1).commutes a).symm
  have same := (congrArg (fun r => ν.y.st.Same ((𝔱.fr n S).y.map r)) k).mp (NumberedRootTwist.same_map ν.same _)
  delta Frame.op Frame.cx
  refine NumberedRootTwist.equiv_blk 𝔱.𝔫 (B := block 𝔱 h) ok (ν.ok dp).1 (NumberedRootTwist.numbered_map ν.nb _) (fun i => (ν.st i.1).toRingHom) same
    ((Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing ν.Λ)) (Sh.isLim_lim ν.Λ)).comp f) (RingHom.ext fun a => (RingHom.congr_fun ov (Sh.lim _ a)).symm.trans (congrArg f (ν.ultrapowerMap_lim a))) un
    𝔱.V.set_le (NumberedRootTwist.isTest_tw _ _ _ _ nil d s).1 (NumberedRootTwist.isTest_tw _ _ _ _ nil d s).2.2 (ν.isTest dp t).1 ?_ (e.trans (InductionComplexes.onBlock_eq 𝔱 h _))
  rw [e']
  exact NumberedRootTwist.nonempty_baseChange_criticalTest _ _ _ _ nil (fun i => (ν.st i.1).toRingHom) (fun i u a => ((ν.st i.1).commutes (algebraMap W _ (𝔱.j u a))).trans
    (congrArg (algebraMap ν.Λ (Sh.TruncatedStageRing ν.Λ i.1)) (IsScalarTower.algebraMap_apply W (𝔱.fr n S).Λ ν.Λ _).symm)) (fun i => (ν.st i.1).commutes _) s

end NumberedSplittingAlgebra
end ArtinAllFields.EF.RankInduction₂.Purity₃
