import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.CompletedComplexes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.FaceTriangle
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.PerfectFace
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Basic
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Gal Filter Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)}

namespace FaceFiniteModels
variable (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (C : Cut n) (h : b + D.N ≤ n + 1) (t : Test) (𝔈 : Set Bool) (f : OO ν.Λ →+* B) (γ : B →+* R)

abbrev ops : (𝔱.fr n S).Ops 𝔱.𝔫 → 𝔱.𝔫.Ops (n + 1) S (Sh.TruncatedStageRing ν.Λ) := 𝔱.𝔫.push S fun i => (ν.st i.1).toRingHom

theorem ordinaryFaceComplex_eq : ordinaryFaceComplex ν C 𝔈 f = oo 𝔱.𝔫 (f.comp (Sh.lim _)) (faces S 𝔱 C 𝔈) ν.y.st (ops ν) := rfl
theorem blockFaceComplex_eq : blockFaceComplex ν C h t 𝔈 f = bb 𝔱.𝔫 (f.comp (Sh.lim _)) (faces S 𝔱 C 𝔈) ν.y.st (block 𝔱 h) (ν.test b t) (ops ν) := rfl
theorem ordinaryFaceComplex_baseChange_eqv : ((ordinaryFaceComplex ν C 𝔈 f).bc γ).Eqv (ordinaryFaceComplex ν C 𝔈 (γ.comp f)) := by rw [ordinaryFaceComplex_eq, ordinaryFaceComplex_eq]; exact oo_baseChange_eqv ..
theorem bside_baseChange_eqv : ((blockFaceComplex ν C h t 𝔈 f).bc γ).Eqv (blockFaceComplex ν C h t 𝔈 (γ.comp f)) := by rw [blockFaceComplex_eq, blockFaceComplex_eq]; exact bb_baseChange_eqv ..

theorem bot_eqv (dp : S.IsDeep) (ne : t ≠ .ord) (un : IsUnit (p * f (Sh.lim _ ν.y.st.disc))) :
    ((𝔱.fr n S).cxR (t.tower n b S 𝔱) (f.comp ν.oo)).Eqv (bb 𝔱.𝔫 (f.comp (Sh.lim _)) ⊥ ν.y.st (block 𝔱 h) (ν.test b t) (ops ν)) := by
  obtain ⟨g, e⟩ := (𝔱.fr n S).exists_over (f.comp ν.oo)
  rw [← e, Frame.cxR_eq]
  exact eqv_of (ν.equiv_blk dp e.symm un h ne)

variable (dp : S.IsDeep) (hS : S.Large) (s : Bool) (hb : b + 2 * D.b ≤ C.k) {h : C.c + b + D.N ≤ n + 1} [IsCNL B] {f} (ap : Apart ν C h ((residue B).comp f))
include dp hS hb ap

theorem exists_bot (ne : t ≠ .ord) : ∃ Z : OrdinaryComplexParts B _, (hat (blockFaceComplex ν C h t ∅ f)).Eqv (hat Z) ∧ Sh.Perf (p : B) Z.X ∧
    ∀ {R : Type} [CommRing R] (γ : B →+* R), IsUnit (p : R) → (Z.bc γ).Eqv ((𝔱.fr n S).cxR (t.tower n (C.c + b) S 𝔱) ((γ.comp f).comp ν.oo)) := by
  have un : IsUnit (f (Sh.lim _ ν.y.st.disc)) := .of_map (residue B) _ ap.disc
  have ae := (Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing ν.Λ)) (Sh.isLim_lim ν.Λ)).comp f
  obtain ⟨tw, test, c, sl⟩ := ν.isTest (b := C.c + b) dp t
  have pos : C.edge < n ∧ (C.c + b + D.N ≤ C.edge + 1 ∨ C.edge + 1 ≤ C.c + b) := by
    have := C.sum
    have : D.N = 2 * D.b + 1 := rfl
    unfold Cut.edge Cut.c
    cases C.first <;> simp only [cond_true, cond_false] <;> omega
  refine ⟨bb 𝔱.𝔫 (f.comp (Sh.lim _)) ⊥ ν.y.st (block 𝔱 h) (ν.test (C.c + b) t) (ops ν), ?_, ?_, fun γ up => ?_⟩
  · rw [blockFaceComplex_eq]
    exact hat_bb_faces_eqv ⟨by omega⟩ ⟨by omega⟩ (by omega) (ν.ok dp).1 ae hS.toFull ap.char 𝔱.V.set_le (fun _ _ => pos.2) test fun J k => (ap.fam J k).imp_right And.left
  · exact perf_unit (𝔱.𝔫.perf_bcx_of_isSlope (B := block 𝔱 h) (ν.ok dp).1 ae (.inl rfl) (NumberedRootTwist.numbered_map ν.nb _) 𝔱.V.set_le tw sl) un
  · exact (bb_baseChange_eqv ..).trans (bot_eqv ν h t (γ.comp f) dp ne (up.mul (un.map γ))).symm

theorem exists_blk (ne : t ≠ .ord) : ∃ F, IsFace (C.c + b) ν C t s F ∧ Sh.Perf (p : B) (hat (blockFaceComplex ν C h t {s} f)).X ∧ ∀ {R : Type} [CommRing R] (γ : B →+* R), IsUnit (p : R) →
    InductionComplexes.Tri (F.bc (γ.comp f)).op ((hat (blockFaceComplex ν C h t {s} f)).bc γ).op ((𝔱.fr n S).cxR (t.tower n (C.c + b) S 𝔱) ((γ.comp f).comp ν.oo)).op := by
  obtain ⟨F, i, r, fa, sp, ci, cr, pf⟩ := exists_face ν C dp hS s hb h ne
  obtain ⟨Z, nr, pz, e⟩ := exists_bot ν C t dp hS hb ap ne
  have sh : Short F (blockFaceComplex ν C h t {s} (.id _)) (blockFaceComplex ν C h t ∅ (.id _)) := ⟨i, r, sp, ci, cr⟩
  have bc (𝔈) := bside_baseChange_eqv ν C h t 𝔈 (.id _) f
  replace pf := perf_baseChange pf f
  rw [RingHom.comp_id] at bc
  rw [show f (p * Sh.lim _ ν.y.st.disc) = _ from (f.map_mul _ _).trans (congrArg (· * _) (map_natCast f p))] at pf
  obtain ⟨a, k⟩ := model (sh.chg (ArtinAllFields.OperatorCalculus.tens f)) (bc _) (bc _) nr (perf_unit pf (.of_map (residue B) _ ap.disc)) pz
  exact ⟨F, fa, a, fun γ up => (k γ (by rwa [map_natCast]) _ (e γ up)).congr (F.baseChange_baseChange₂ f γ) .refl .refl⟩

end FaceFiniteModels

seal ordinaryFaceComplex blockFaceComplex FaceFiniteModels.hat Frame.cxR in
theorem exists_model (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (C : Cut n) (dp : S.IsDeep) (hS : S.Large) (s : Bool) (hb : b + 2 * D.b ≤ C.k) {h : C.c + b + D.N ≤ n + 1} [IsCNL B]
    {f : OO ν.Λ →+* B} (ap : Apart ν C h ((residue B).comp f)) : ∃ (F : Test → OrdinaryComplexParts (OO ν.Λ) ((𝔱.fr n S).Ops 𝔱.𝔫)) (X : Test → OrdinaryComplexParts B ((𝔱.fr n S).Ops 𝔱.𝔫)),
    (∀ t ≠ .ord, IsFace (C.c + b) ν C t s (F t)) ∧ ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (γ : B →+* R), IsUnit (p : R) →
      (∀ t, ((X t).bc γ).IsFin) ∧ ((X .ord).bc γ).Eqv (ordinaryFaceComplex ν C {s} (γ.comp f)) ∧
      (∀ t ≠ .ord, InductionComplexes.Tri ((F t).bc (γ.comp f)).op ((X t).bc γ).op ((𝔱.fr n S).cxR (t.tower n (C.c + b) S 𝔱) ((γ.comp f).comp ν.oo)).op) ∧
      ((𝔱.fr n S).weightIdeal₂ (blk D (C.c + b)) ≤ RingHom.ker ((γ.comp f).comp ν.oo) → γ (f (ν.oo (𝔱.fr n S).wInLimitRing)) = 0 →
        InductionComplexes.Tri ((X .ord).bc γ).op ((X .crit).bc γ).op ((X .comp).bc γ).op) := by
  have : Nonempty _ := ⟨ordinaryFaceComplex ν C ∅ (.id _)⟩
  choose! F fa pf tri using fun t => FaceFiniteModels.exists_blk ν C t dp hS s hb ap
  have po := perf_ordinaryFaceComplex ν C dp hS s ap
  obtain ⟨X, e₀, e⟩ : ∃ X : Test → OrdinaryComplexParts B _, X .ord = FaceFiniteModels.hat (ordinaryFaceComplex ν C {s} f) ∧ ∀ t ≠ .ord, X t = FaceFiniteModels.hat (blockFaceComplex ν C h t {s} f) := by
    classical exact ⟨fun t => if t = .ord then FaceFiniteModels.hat (ordinaryFaceComplex ν C {s} f) else FaceFiniteModels.hat (blockFaceComplex ν C h t {s} f), if_pos rfl, fun _ n => if_neg n⟩
  refine ⟨F, X, fa, fun γ up => ?_⟩
  have un : IsUnit (γ p) := by rwa [map_natCast]
  refine ⟨fun t => ?_, by rw [e₀]; exact (FaceFiniteModels.eqv_hat po un).trans (FaceFiniteModels.ordinaryFaceComplex_baseChange_eqv ..), fun t ne => by rw [e t ne]; exact tri t ne γ up, fun wt w => ?_⟩
  · obtain rfl | ne := eq_or_ne t .ord
    · rw [e₀]
      exact FaceFiniteModels.fin_hat (by rw [FaceFiniteModels.ordinaryFaceComplex_eq]; exact FaceFiniteModels.neat_oo_of_isSupp (𝔱.𝔫.faces_isSupp _) (FaceFiniteModels.push_hom ..)) (FaceFiniteModels.perf_hat po) un
    · rw [e t ne]
      exact FaceFiniteModels.fin_hat (by rw [FaceFiniteModels.blockFaceComplex_eq]; exact FaceFiniteModels.neat_bb_of_isSupp_of_within (𝔱.𝔫.faces_isSupp _) (FaceFiniteModels.push_hom ..) (ν.isTest dp t).1.within) (pf t ne) un
  obtain ⟨B', _, π, γ', Φ, z, k⟩ := FaceFiniteModels.exists_coeff ((𝔱.fr n S).Ops 𝔱.𝔫) γ un
  rw [e₀, e .crit nofun, e .comp nofun]
  exact (side_tri ν C dp hb h {s} (π.comp f) (fun _ m => z _ (wt m)) (z _ w) Φ up).congr (k (FaceFiniteModels.perf_hat po) (FaceFiniteModels.ordinaryFaceComplex_baseChange_eqv ..))
    (k (pf .crit nofun) (FaceFiniteModels.bside_baseChange_eqv ..)) (k (pf .comp nofun) (FaceFiniteModels.bside_baseChange_eqv ..))

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
