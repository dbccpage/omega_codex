import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.SiteDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.StageComplex
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FlatOffDiscriminant
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.WeakLimits
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.StepFunctionsDense
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.EdgeWords
open CategoryTheory IsLocalRing Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
variable {p : ℕ} [Fact p.Prime] {W₀ A B : Type} [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [CommRing A] [CommRing B]

section
open Sh Sh.PerfectComplexOperators

theorem word_act_eq_homologyMap {L : Type} {Y : ArtinAllFields.OperatorCalculus.Cx A} {u : A} (pf : Perf u Y) (T : L → End Y) {a : End Y} (h : InWeakClosure₂ A (Set.range T) a) :
    ∃ w : FreeAlgebra A L, ∀ (R : Type) [CommRing R] (φ : A →+* R) i, IsUnit (φ u) → Sh.OperatorProjectors.act φ (fun l => Sh.OperatorProjectors.hm φ i (T l)) w = Sh.OperatorProjectors.hm φ i a := by
  obtain ⟨N, _, _, ℓ, _, t⟩ := PerfectComplexOperators.exists_test pf
  obtain ⟨b, m, e⟩ := h ℓ
  obtain ⟨w, rfl⟩ := (Algebra.adjoin_range_eq_range_freeAlgebra_lift A L T).le (Algebra.span_le_adjoin A _ m)
  exact ⟨w, fun R _ φ i un => (Sh.OperatorProjectors.act_homologyMapAt φ i T w).trans
    (congrArg ModuleCat.Hom.hom ((HomotopyCategory.homotopyOfEq _ _ (t _ _ e (ArtinAllFields.OperatorCalculus.tens φ) un)).homologyMap_eq i))⟩

variable {N : ℕ} {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra W₀ (R j)]
  [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] [∀ j, Algebra W₀ (R' j)] {y : Datum (N + 1) (StageRingProduct R) S} {x : StageRingProduct R →+* A} (κ : D.KroneckerClassFamily₂ W₀)
attribute [local irreducible] patchingFunctor

theorem exists_word [IsLocalRing A] [IsNoetherianRing A] (lm : Pat.IsLim StageUltrafilter₃ x) (ok : y.Ok) (nb : y.Numbered) {L : Type} (T : L → D.Ops (N + 1) S R)
    (h : ∀ (U : OpenSubgroup S.LevelClassGroup) (g : S.LevelClassGroup), ∃ l la, D.Approx x (cell A (g : S.LevelClassGroup ⧸ U.toSubgroup)) la ∧ ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, T l i = D.katz _ S κ S la i)
    {l : S.LevelClassGroup → A} (hl : CyclicPatchedModules.IsLetter l) {la} (ap : D.Approx x l la) : ∃ w : FreeAlgebra A L, ∀ (C : Type) [CommRing C] (φ : A →+* C) i, IsUnit (p * φ (x y.disc)) →
      Sh.OperatorProjectors.act φ (fun l => Sh.OperatorProjectors.hm φ i (D.patchedOperatorEnd x ⊥ (T l) y)) w = Sh.OperatorProjectors.hm φ i (D.patchedOperatorEnd x ⊥ (D.katz (N + 1) S κ S la) y) := by
  have su (m) : D.X.IsSupp (D.lev S m) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos D.K)) m) := fun _ h _ _ => h
  suffices k : _ by
    simpa only [act_apply, RingHom.map_mul, map_natCast] using
      word_act_eq_homologyMap (D.betti_and_perf_ocx ok (factorsThroughGerm_of_isLim lm) (.inl rfl) nb).2 (fun l => PerfectComplexOperators.act D y x su (T l)) (katz_inWeakClosure D su lm ok κ le_rfl hl ap k)
  intro U q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨l, la, ap, e⟩ := h U g
  have := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  have d := PerfectComplexOperators.dense D su lm ok κ le_rfl ap (U := U) (fun q => if q = g then 1 else 0) (𝔟 := ⊥) fun a => by simp [PerfectComplexOperators.cell]
  rw [Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero, Fintype.sum_eq_single (g : S.LevelClassGroup ⧸ U.toSubgroup) fun q ne => by rw [if_neg ne, zero_smul], if_pos rfl, one_smul] at d
  refine ⟨l, .trans ?_ d⟩
  beta_reduce
  rw [act_eq, act_eq]
  exact patF_map_congr_of_eventually_eq lm (e.mono fun i e => by rw [e])

theorem push_katz (nil : ∀ j, IsNilpotent (p : R j)) (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) (al : ∀ i w, φ i (algebraMap W₀ _ w) = algebraMap W₀ _ w) {la} {T : D.Ops (N + 1) S R} {i : StageIndex₂}
    (cl : ArtinAllFields.Cx.IsClassFn (D.lev S i.2) ((la : ∀ i : StageIndex₂, _ → R i.1) i)) (e : T i = D.katz _ S κ S la i) : D.push S φ T i = D.katz _ S κ S (fun i => φ i ∘ la i) i := by
  rw [Num.push, e]
  refine (Oper.zeta_push (ArtinAllFields.Cx.Side.isStdZ (D.isLev S _) (nil _) (StageRingComparison.isKernel (N := N + 1) (κ i.2) (nil _)) cl) le_rfl (φ i) le_rfl).trans ?_
  exact congrArg (Oper.zeta _ _ _ · _) (funext₂ fun s U => al i _)
end

theorem flat_at {Q : Type} [IsNoetherianRing A] [FFinite p A] [IsLocalRing B] [Algebra A B] [CommRing Q] {q : Q →+* A} (hp : (p : B) ∈ maximalIdeal B) {d : A}
    (di : IsUnit (algebraMap A B d)) (fl : ∀ {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [FFinite p B] {u : A →+* B}, PEtale p u → (p : B) ∈ maximalIdeal B →
      IsUnit (u d) → (u.comp q).Flat) : ((algebraMap A (Localization.AtPrime ((maximalIdeal B).under A))).comp q).Flat := by
  refine fl (Stalk.etale_loc _) ?_ (IsLocalization.map_units (M := ((maximalIdeal B).under A).primeCompl) _ ⟨d, not_not.2 di⟩)
  rwa [← map_natCast (algebraMap A _), IsLocalization.AtPrime.to_map_mem_maximal_iff _ ((maximalIdeal B).under A), Ideal.mem_comap, map_natCast]

variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra W₀ W] {D : Setting p} {n : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝒪 : OrdTh D.E W₀}
  {𝔰 : Ideal (𝒰 (OO W) D.K n)} {ν : NumberedSplittingAlgebra (𝔱.fr n S)} (σ : Site 𝒪 𝔰 ν)

theorem p_mem : (p : σ.B) ∈ maximalIdeal _ := by
  rw [← map_natCast (σ.δ.map (algebraMap _ σ.B))]; exact σ.chain.seed.eis_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

theorem disc : IsUnit (σ.f (Fr.const _ ν.y.disc)) := by rw [← NumberedRoots.lim_const, ← NumberedRoots.disc_map]; exact σ.disc

theorem δ_of (i a) : σ.δ (ArtinSoluble.Iwasawa.of _ (S.emb i a)) = Fr.const _ (ν.y.δ i a).1 := by
  obtain ⟨φ, h, e⟩ := σ.under
  have := e fun j => (Pat.StageRing.of W₀ (S.emb i a : Pat.Qt (S.Tor (n + 1)) j.1)).val
  rw [Pat.lim_of tendsto_const_nhds] at this
  rw [← NumberedRoots.lim_const]
  exact this.trans (congrArg _ (funext fun j => h j i _))

theorem atSeed [Module.Finite W₀ W] : MC.MainConjecturePropagation.AtSeed σ.B (Sh.lim ν.Λ) ν.y.st σ.δ := by
  have dp := σ.chain.deep
  have : IsScalarTower W₀ W ν.Λ := .of_algebraMap_eq fun _ => rfl
  have := ν.regular.2
  obtain ⟨tf, fl⟩ := ν.flat dp σ.δ (δ_of σ)
  exact ⟨σ.chain.large, ν.isOk dp, ν.numbered, (ν.exists_under dp W₀).1, Sh.isLim_lim ν.Λ, σ.under, σ.chain.seed, σ.chain.chain, σ.disc, tf, flat_at (p_mem σ) (disc σ) fl⟩

theorem cells (dp : S.IsDeep) {𝔞 : LevelAlphabet 𝔱 S} (h : 𝔞.HasKatz 𝒪 S) (U : OpenSubgroup S.LevelClassGroup) (g : S.LevelClassGroup) : ∃ l la,
    𝔱.𝔫.Approx (Sh.lim ν.Λ) (Sh.PerfectComplexOperators.cell _ (g : S.LevelClassGroup ⧸ U.toSubgroup)) la ∧ ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, lift ν (𝔞.op n l) i = 𝔱.𝔫.katz _ S (𝔱.𝔫.kr 𝒪) S la i := by
  obtain ⟨l, k⟩ := h U g
  obtain ⟨la, ap, e⟩ := k n
  refine ⟨l, fun i => (ν.st i.1).toRingHom ∘ la i, ⟨fun i => Pat.cls_comp (ap.cls i) _, fun a => (ν.ultrapowerMap_lim fun i => la i (a i)).symm.trans ?_⟩,
    e.mono fun i => push_katz 𝔱.𝔫 (𝔱.𝔫.kr 𝒪) (fun j => ((InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp).ring j).nil) (fun i => (ν.st i.1).toRingHom) (fun i w => ?_) (ap.cls i)⟩
  · rw [ap.lim, apply_ite ν.oo, Sh.PerfectComplexOperators.cell]
    exact if_congr (QuotientGroup.eq_iff_div_mem (N := U.toSubgroup)).symm ν.oo.map_one ν.oo.map_zero
  · exact ((ν.st i.1).commutes (algebraMap W₀ _ w)).trans (congrArg (algebraMap ν.Λ (Sh.TruncatedStageRing ν.Λ i.1))
      ((congrArg (algebraMap _ ν.Λ) (IsScalarTower.algebraMap_apply W₀ W (𝔱.fr n S).Λ w)).trans (IsScalarTower.algebraMap_apply W (𝔱.fr n S).Λ ν.Λ _).symm))

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.EdgeWords
