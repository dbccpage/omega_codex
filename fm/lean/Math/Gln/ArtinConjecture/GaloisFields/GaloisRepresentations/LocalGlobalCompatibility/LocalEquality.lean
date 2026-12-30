import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.Globalization
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneLocalComparison
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

section claim
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : Hyps a ε r) (hc : CuspidalAlmostEverywhere) {F : Fld} [NumberField F]
  (hH : CharacterInductionHypothesis F) (v : RamanujanSelberg.Pl F)
include H hc hH

theorem claim : ∀ (m : ℕ) (u : WD (lf v) m), u.Irr → (Set.range u.ρ).Finite → (cls H.ha u, cls H.ha u) ∈ CompanionPairSpan H v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro u hu hfin
  have huN : u.N = 0 := ((H.hb (lf v)).2.2.2.2.1 m u hu).1
  obtain ⟨ξ, hξ⟩ := glob_mem H hc hH v u hfin
  have hsup := support_irreducible_of_mem_span H v hξ
  have hip : ip ξ ξ = 1 := by
    have := classInner_twist_eq_of_mem_span H v hξ hξ 0
    rw [classTwist_zero H.ha hsup.1, classTwist_zero H.ha hsup.2] at this
    rw [← this, ← hom_eq_classInner, ((H.ha (lf v)).2.2.1 m m u u).2 hu hu, if_pos rfl]; rfl
  obtain ⟨c, hξc⟩ := norm_one hip
  have hcmem : c ∈ IrreducibleTraces (lf v) := hsup.2 c (by rcases hξc with h | h <;> simp [h])
  obtain ⟨mc, hmc, hc1⟩ := exists_dim_of_mem_irreducibleTraces hcmem
  have hdim := dim_eq_of_mem_span H v hξ
  rw [classTrace_class_one] at hdim
  have hm : 0 < m := hu.1
  have hξ' : ξ = Finsupp.single c 1 := by
    rcases hξc with h | h
    · exact h
    · exfalso
      rw [h, classTrace_neg, classTrace_single] at hdim
      simp only [Pi.neg_apply, Pi.smul_apply, Int.cast_one, one_smul] at hdim
      rw [hc1] at hdim
      have : (m : ℂ) + mc = 0 := by rw [hdim]; ring
      have : ((m + mc : ℕ) : ℂ) = 0 := by push_cast; exact this
      have := Nat.cast_eq_zero.1 this
      omega
  subst hξ'
  have hmc' : c 1 = m := by rw [classTrace_single] at hdim; simpa using hdim.symm
  obtain ⟨s, hs, hsN, hstr⟩ := exists_rep_of_mem_irreducibleTraces hcmem hmc'
  have hcs : cls H.ha s = Finsupp.single c 1 := by rw [cls_irr_self H.ha s hs hsN, hstr]
  have hdet : ∀ w, (u.ρ w).det = (s.ρ w).det := fun w => by
    rw [cls_det H.ha H.hR H.sum, cls_det H.ha H.hR H.sum, classDet_eq_of_mem_span H v hξ w, hcs]
  suffices hus : u.tr = s.tr by
    have e : cls H.ha u = Finsupp.single c 1 := (cls_of_tr H.ha u s hus).trans hcs
    rw [e] at hξ ⊢; exact hξ
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have : m = 1 := by omega
    subst this
    funext w
    have h1 := hdet w
    simp only [WD.tr, Matrix.trace_fin_one]
    rw [Matrix.det_unique, Matrix.det_unique] at h1
    exact h1
  · obtain ⟨D⟩ := (H.M.llc.2.1.1 (lf v)).1
    obtain ⟨Φ, hΦ⟩ := frob_ex H v
    have hiso := H.M.locConv a ε r H.hL (lf v) D m u s Φ hm2 hu hs hΦ hdet (by
      intro m' W U U' Ud Ud' hm' hW hU hU' hUd hUd'
      obtain ⟨hWN, W0, hW0, hfin0, z, hz⟩ := (H.hb (lf v)).2.2.2.2.1 m' W hW
      have hq := IH m' hm' W0 hW0 hfin0
      have hG := eventually_gamma_eq_of_mem_span H v hξ hq D Φ hΦ z
      have htW : W.tr = fun w => LocalCorrespondence.LF.nrm z w * W0.tr w := funext fun w => trace_of_isTwist (isTwist_of_isSum_unique hz) w
      simp only at hG
      rw [← class_twisted_tensor H.ha H.hR z u W0 U (by
            rw [H.hR.2.2.2.1 _ _ _ _ _ _ _ hU, htW]; funext w; simp only [Pi.mul_apply]; ring),
        ← hcs, ← class_twisted_tensor H.ha H.hR z s W0 U' (by
            rw [H.hR.2.2.2.1 _ _ _ _ _ _ _ hU', htW]; funext w; simp only [Pi.mul_apply]; ring)] at hG
      exact gamma_of_Gam H.ha H.hR H.sum H.hL.2.1 (epsilonIsMonomial_of H v D Φ hΦ) H.lz hΦ U Ud U' Ud'
        (N_isTen hU huN hWN) (N_isTen hU' hsN hWN) hUd hUd' hG)
    exact iso_tr hiso

theorem tr_cmp {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {A X : Fam F} (h : IsCmp r F ρ A X) : (X.fin v).tr = (A.fin v).tr := by
  refine (H.ha (lf v)).2.2.2.2 _ _ (X.fin v) (A.fin v) fun l U hU => ?_
  obtain ⟨hUN, U0, hU0, hfin0, z, hz⟩ := (H.hb (lf v)).2.2.2.2.1 l U hU
  have hq := claim H hc hH v l U0 hU0 hfin0
  have hp : (cls H.ha (A.fin v), cls H.ha (X.fin v)) ∈ CompanionPairSpan H v :=
    AddSubgroup.subset_closure ⟨n, ρ, A, X, h, rfl⟩
  have hi := classInner_twist_eq_of_mem_span H v hp hq z
  have hcU : cls H.ha U = twC H.ha z (cls H.ha U0) :=
    cls_tw H.ha z U0 U (funext fun w => trace_of_isTwist (isTwist_of_isSum_unique hz) w)
  have : (ArtinGalois.EL.hom (X.fin v) U : ℤ) = ArtinGalois.EL.hom (A.fin v) U := by
    rw [hom_eq_classInner H.ha, hom_eq_classInner H.ha, hcU]; exact hi.symm
  exact_mod_cast this

end claim

theorem locEq_of (loc : ArtinGalois.DeligneLocalConstants.Loc) (M : Main) (B : Base) (O : Ops) (MF : MonoFun) (FG : FunGam) (FS : FunSum)
    (h22 : ParameterEqOfGammaFactorEq) (hc : CuspidalAlmostEverywhere) (ha : ArtinGalois.EL.WDa) (hb : ArtinGalois.EL.WDb) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (art : ArtinGalois.WeilDeligneLocalFacts.ArtinFamilyBounded)
    (sum : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor) (lz : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) : LocEq := by
  intro a ε r hL F _ hH n ρ A X f hRρ hI hA hf hN hInf v
  exact tr_cmp ⟨hL, loc, M, B, O, MF, FG, FS, h22, ha, hb, hR, art, sum, lz⟩ hc hH v ⟨hRρ, hI, hA, ⟨f, hf⟩, hN, hInf⟩

theorem strongArtinOfHypothesis_of_local_facts (loc : ArtinGalois.DeligneLocalConstants.Loc) (M : Main) (B : Base) (O : Ops) (MF : MonoFun) (FG : FunGam) (FS : FunSum)
    (hb21 : SmallIsoOfTraceEq) (h22 : ParameterEqOfGammaFactorEq) (hc : CuspidalAlmostEverywhere) (ha : ArtinGalois.EL.WDa) (hb : ArtinGalois.EL.WDb) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks)
    (art : ArtinGalois.WeilDeligneLocalFacts.ArtinFamilyBounded) (sum : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor) (lz : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) : StrongArtinOfHypothesis :=
  strongArtinUnderHypothesis_of (locEq_of loc M B O MF FG FS h22 hc ha hb hR art sum lz) M O MF hb21 hc

end ArtinGaloisProofs.WeilDeligneLocalComparison
