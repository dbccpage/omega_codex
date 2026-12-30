import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Numbering
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.NumberedRoots
open CategoryTheory Sh
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {A B : Type} [CommRing A] [CommRing B]
  {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] {y : Datum N (StageRingProduct R) S}

theorem same_map {y z : Datum N A S} (h : y.Same z) (f : A →+* B) : (y.map f).Same (z.map f) :=
  ⟨fun i a => congrArg (Units.map f.toMonoidHom) (h.δ i a), by simp only [Datum.map, h.η], by simp only [Datum.map, h.s]⟩

theorem disc_map (y : Datum N A S) (f : A →+* B) : (y.map f).disc = f y.disc := by simp [Datum.disc, Sh.disc, Datum.map]

theorem exists_homotopyEquivalence_ordWild_scx (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) [∀ j, IsSt p (R' j)] (ok : y.Ok) {x : StageRingProduct R' →+* A} (ae : FactorsThroughGerm x) {x₀} (e : x₀ = x.comp (sqMap φ)) {z : Datum N (StageRingProduct R') S}
    (okz : z.Ok) (s : z.Same (y.map (sqMap φ))) : ∃ c : (D.cx S x₀ ⊥).obj ((D.sharp y).obj (D.ordWild y)) ⟶ D.borelChartComplex ⊥ x z, IsHomotopyEquivalence c ∧
      ∀ T : D.Ops N S R, (D.op x₀ ⊥ T).app _ ≫ c = c ≫ D.sop ⊥ x z (D.push S φ T) := by
  subst e
  obtain ⟨c, k, a, b⟩ := D.change_sharp φ ok ae (.inl rfl) .ord fun i => (D.nonempty_baseChange_ordWild φ ok i).some
  have sh {z w : Datum N (StageRingProduct R') S} (s : z.Same w) : D.sharp z = D.sharp w := by
    obtain ⟨_, _, _⟩ := z; obtain ⟨_, _, _⟩ := w
    obtain ⟨-, (rfl : _ = _), (rfl : _ = _)⟩ := s
    rfl
  have nu (i) {a} (h : ¬ IsUnit a) : ¬ IsUnit (φ i a) := (FixedFieldPlaces.nil_iff (p := p) inferInstance _).1 (((FixedFieldPlaces.nil_iff (ok.ring _) _).2 h).map (φ i))
  have ok' : (y.map (sqMap φ)).Ok := ⟨ok.deep, inferInstance, fun i =>
    ⟨fun k a => by simpa only [map_sub, map_one] using! nu i ((ok.small i).δ k a), fun v k => nu i ((ok.small i).η v k)⟩⟩
  unfold Num.sop Num.borelChartComplex
  rw [sh s, HomotopyMultiplicities.ordWild_congr D okz ok' fun i a => open Sh.HomotopyMultiplicities Sh.Num in by rw [← part_wild_lim_eq_wildPartLimit, s.δ]]
  exact ⟨c, b.isHomotopyEquivalence_of_isog_of_isUnit (by simp), a⟩

theorem exists_homotopyEquivalence_ocx (ok : y.Ok) (nb : y.Numbered) {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) (un : IsUnit (x y.disc)) {Y : ArtinAllFields.OperatorCalculus.Cx A} {κ : Type*} {a : κ → (Y ⟶ Y)} {T : κ → D.Ops N S R}
    (h : ∃ c : Y ⟶ D.borelChartComplex ⊥ x y, IsHomotopyEquivalence c ∧ ∀ k, a k ≫ c = c ≫ D.sop ⊥ x y (T k)) : ∃ c : Y ⟶ D.patchedFlagComplex x ⊥ y, IsHomotopyEquivalence c ∧ ∀ k, a k ≫ c = c ≫ D.patchedOperatorEnd x ⊥ (T k) y := by
  obtain ⟨_, ⟨c, rfl⟩, h⟩ := h
  obtain ⟨_, ⟨d, rfl⟩, q⟩ : ∃ d : D.borelChartComplex ⊥ x y ⟶ D.patchedFlagComplex x ⊥ y, IsHomotopyEquivalence d ∧ ∀ T, D.sop ⊥ x y T ≫ d = d ≫ D.patchedOperatorEnd x ⊥ T y :=
    let ⟨d, k, q, i⟩ := D.compare_ord ok ae (.inl rfl) nb; ⟨d, i.isHomotopyEquivalence_of_isog_of_isUnit (un.pow k), q⟩
  exact ⟨c.hom ≫ d.hom, ⟨c.trans d, rfl⟩, fun k => by rw [reassoc_of% h k, q, Category.assoc]⟩

end ArtinAllFields.EF.RankInduction₂.NumberedRoots
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.NumberedSplittingAlgebra
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Fr CategoryTheory
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (Tame Datum)
variable {p n N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {W A B σ ι : Type} [CommRing W] [CommRing A] [CommRing B]
  [IsScal p W] {𝔣 : RankInduction₂.Frame W n S} (ν : NumberedSplittingAlgebra 𝔣)
open Sh (TruncatedStageRing)

theorem res : (p : ν.Λ) ∈ maximalIdeal _ ∧ ∀ b, ∃ w, b - algebraMap W ν.Λ w ∈ maximalIdeal _ := by
  obtain ⟨e, -⟩ := ν.disc
  exact ⟨fun u => NumberedRoots.p_of (MvPowerSeries.C (σ := Fin 𝔣.r) (R := W)) (.of_map e _ (by rwa [map_natCast])),
    e.surjective.forall.2 fun f => (NumberedRoots.ps_dec f).imp fun w k u => k _ X_mem (.of_map e _ (by rwa [← e.commutes, ← map_sub] at u))⟩

theorem numbered : ν.y.st.Numbered := Sh.ChartCharacters.numbered_map ν.nb _

theorem finite_flat : IsLocalHom ν.oo ∧ ν.oo.Finite ∧ ν.oo.Flat := by
  obtain ⟨e, _, -, -, -, h⟩ := ν.exists_discs
  obtain ⟨l, a, b⟩ := h.spec
  refine ⟨⟨e.surjective.forall.2 fun a u => (l.1 a u).map e⟩, a.of_comp_finite, ?_⟩
  have := (RingHom.Flat.of_bijective (f := e.symm.toRingHom) e.symm.bijective).comp b
  rwa [RingHom.comp_assoc, e.toRingHom_comp_symm_toRingHom, RingHom.comp_id] at this

abbrev push (𝔫 : Sh.Num F) (T : 𝔣.Ops 𝔫) : 𝔫.Ops (n + 1) S (TruncatedStageRing ν.Λ) := 𝔫.push S (fun i => (ν.st i.1).toRingHom) T

theorem ae (f : OO ν.Λ →+* A) : Sh.FactorsThroughGerm (f.comp (Sh.lim _)) := Sh.FactorsThroughGerm.comp (Sh.factorsThroughGerm_of_isLim (Sh.isLim_lim ν.Λ)) f

theorem push_hecke (𝔫 : Sh.Num F) (f : OO ν.Λ →+* A) (𝒜) {v} (h : v ∉ S.primes) (k) :
    𝔫.patchedOperatorEnd (f.comp (Sh.lim _)) 𝒜 (ν.push 𝔫 (𝔫.hecke _ S _ v k)) ν.y.st = 𝔫.patchedOperatorEnd _ 𝒜 (𝔫.hecke _ S _ v k) ν.y.st :=
  (ν.ae f).map_congr <| (show ∀ᶠ i : StageIndex₂ in Sh.StageUltrafilter₃, 𝔫.pl v i.2 ∉ 𝔫.lev S i.2 from Filter.eventually_curry_iff.2 (.of_forall fun _ => (𝔫.mem_lev S v).mono fun m e => mt e.1 h)).mono fun i m =>
    congrArg (Sh.Oper.on · _ _) (Sh.Oper.push_hecke _ subset_rfl (𝔫.isLev S _) (𝔫.isLev S _) _ m k)

variable (dp : S.IsDeep)
include dp

theorem isOk : ν.y.st.Ok := ν.small.ok dp ν.res.1

theorem exists_under (O : Type) [CommRing O] [Algebra ℤ_[p] O] [IsCoef p O] [Algebra O W] [Module.Finite O W] [Algebra O ν.Λ] [IsScalarTower O W ν.Λ] :
    (∀ j, Module.Finite O (TruncatedStageRing ν.Λ j)) ∧ ∃ δ : ArtinAllFields.Pt (OO O) (S.Tor (n + 1)) (OO ν.Λ), ν.y.st.Under (Sh.lim _) δ ∧
      ∀ i a, δ (Iwasawa.of _ (S.emb i a)) = Fr.const _ (ν.y.δ i a).1 := by
  have ok := ν.isOk dp
  have l : Pat.IsLim Pat.StageUltrafilter₃ (Sh.lim ν.Λ) := Sh.isLim_lim ν.Λ
  have su (j) : Surjective (algebraMap ν.Λ (TruncatedStageRing ν.Λ j)) := Ideal.Quotient.mk_surjective
  have i3 (j) : Nontrivial (TruncatedStageRing ν.Λ j) := not_subsingleton_iff_nontrivial.1 fun _ => (Sh.FixedFieldPlaces.nil_iff (ok.ring j) 0).1 .zero (isUnit_of_subsingleton _)
  have i4 (j) := IsLocalRing.of_surjective' _ (su j)
  have i5 (j) := isNoetherianRing_of_surjective _ _ _ (su j)
  have nil (j) : nilradical (TruncatedStageRing ν.Λ j) = maximalIdeal _ := Ideal.ext (Sh.FixedFieldPlaces.nil_iff (ok.ring j))
  obtain ⟨δ, un, -⟩ := ok.exists_under O l fun j => by rw [nil, ← map_maximalIdeal_of_surjective _ (su j), ← Ideal.map_pow]; exact Ideal.map_quotient_self _
  refine ⟨fun j => ?_, δ, un, fun i a => ?_⟩
  · have := IsLocalHom.of_surjective _ (su j)
    have := (finite_of_radical ⊥ ((algebraMap ν.Λ (TruncatedStageRing ν.Λ j)).comp (algebraMap W _)) (by rw [Ideal.map_bot]; exact nil j) ((residue_surjective.comp (su j)).forall.2 fun b =>
      (ν.res.2 b).imp fun w e => congrArg (ResidueField.map (algebraMap ν.Λ (TruncatedStageRing ν.Λ j))) (Ideal.Quotient.eq.2 e).symm)).comp (RingHom.finite_algebraMap.2 ‹Module.Finite O W›)
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq O W] at this
    exact RingHom.finite_algebraMap.1 this
  obtain ⟨φ, c, d⟩ := un
  rw [← Pat.lim_of tendsto_const_nhds, d]; simp only [c]; exact NumberedRoots.lim_const _

variable [Algebra ℤ_[p] W] (𝔫 : Sh.Num F) {g : 𝕋 (OO W) F n →+* A} {f : OO ν.Λ →+* A} (ov : f.comp ν.oo = g.comp 𝔣.ι)
include ov

set_option maxHeartbeats 800000 in
theorem exists_homotopyEquivalence_ord_scx : ∃ c : 𝔣.cx (𝔣.ord 𝔫) g ⟶ 𝔫.borelChartComplex ⊥ (f.comp (Sh.lim _)) ν.y.st, Sh.IsHomotopyEquivalence c ∧ ∀ T, 𝔣.op _ g T ≫ c = c ≫ 𝔫.sop ⊥ _ _ (ν.push 𝔫 T) := by
  have := (ν.isOk dp).ring
  have x : g.comp 𝔣.x = (f.comp (Sh.lim _)).comp (Sh.sqMap (R := TruncatedStageRing 𝔣.Λ) (R' := TruncatedStageRing ν.Λ) fun i => (ν.st i.1).toRingHom) :=
    RingHom.ext fun a => (RingHom.congr_fun ov (Sh.lim _ a)).symm.trans (congrArg f (ν.ultrapowerMap_lim a))
  have H := NumberedRoots.exists_homotopyEquivalence_ordWild_scx 𝔫 _ (𝔣.small.ok dp (NumberedRoots.p_of (MvPowerSeries.C (σ := Fin 𝔣.r) (R := W)))) (ν.ae f) x (ν.isOk dp)
  unfold RankInduction₂.Frame.op RankInduction₂.Frame.cx RankInduction₂.Frame.ord push
  refine H ?_
  clear H
  have e : (Sh.sqMap fun i => (ν.st i.1).toRingHom).comp (algebraMap 𝔣.Λ (Sh.StageRingProduct (TruncatedStageRing 𝔣.Λ))) = (algebraMap ν.Λ (Sh.StageRingProduct (TruncatedStageRing ν.Λ))).comp (algebraMap 𝔣.Λ _) :=
    RingHom.ext fun a => funext fun i => (ν.st i.1).commutes a
  exact (congrArg (fun f => ν.y.st.Same (𝔣.y.map f)) e).mpr (NumberedRoots.same_map ν.same _)

theorem exists_homotopyEquivalence_ord_ocx (un : IsUnit (f (Sh.lim _ ν.y.st.disc))) :
    ∃ c : 𝔣.cx (𝔣.ord 𝔫) g ⟶ 𝔫.patchedFlagComplex (f.comp (Sh.lim _)) ⊥ ν.y.st, Sh.IsHomotopyEquivalence c ∧ ∀ T, 𝔣.op _ g T ≫ c = c ≫ 𝔫.patchedOperatorEnd _ ⊥ (ν.push 𝔫 T) _ :=
  NumberedRoots.exists_homotopyEquivalence_ocx 𝔫 (ν.isOk dp) ν.numbered (ν.ae f) un (ν.exists_homotopyEquivalence_ord_scx dp 𝔫 ov)

end ArtinAllFields.EF.RankInduction₂.Purity₃.NumberedSplittingAlgebra
