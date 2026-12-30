import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.FlagComplex
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.StageComplex
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FlatOffDiscriminant
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Lowering.RankOne
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.KatzZero
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Points
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open CategoryTheory IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [IsScal p W] [CommRing A] {S T : F.Lev} {𝔣 : Frame W 0 S}
open Sh (StageRingProduct TruncatedStageRing)
open MC.MainConjecturePropagation
open scoped RankInduction₂.Fr

variable (W) in
theorem exists_cohen (w : ArtinSoluble.Z.K.Witt p →+* W) (F : Fld E) :
    ∃ (O : Type) (_ : CommRing O) (_ : Algebra ℤ_[p] O) (_ : ArtinAllFields.IsCoef p O) (_ : Algebra O W), Module.Finite O W ∧ Nonempty (Pat.KroneckerClassFamily E O) := by
  have := ArtinSoluble.Iwasawa.charP_residueField (A := W) (Fact.out : p.Prime)
  have lift {O B : Type} [CommRing O] [ArtinAllFields.IsCoef p O] [CommRing B] [ArtinSoluble.CA.IsCNL B] (r : B →+* ResidueField W) (su : Function.Surjective r) (c : O →+* ResidueField W) : ∃ f, r.comp f = c := by
    have := ArtinSoluble.Iwasawa.charP_residueField (A := O) (Fact.out : p.Prime)
    have := ArtinAllFields.Stalk.complete_ker r
    have h := RelPerf.Perf.of_hom (p := p) (residue O) residue_surjective fun a => by rw [residue_eq_zero_iff, IsCoef.maximalIdeal_eq, Ideal.mem_span_singleton]; try exact id
    exact ((PEtale.of_perfect (mem_nonZeroDivisors_of_ne_zero (NeZero.ne (p : O))) h.inj h.surj).lift r su (by simp) (Int.castRingHom B) c (RingHom.ext_int _ _)).exists.imp fun _ => And.right
  obtain ⟨O, _, _, r, su⟩ : ∃ (O : Type) (_ : CommRing O) (_ : ArtinAllFields.IsCoef p O) (r : O →+* ResidueField W), Function.Surjective r :=
    ⟨_, _, BaseChange₃.FormalExpansion.isCoef_witt p (ResidueField W), _, WittVector.constantCoeff_surjective p⟩
  let := Zeta.ZetaKatzMeasure.wittAlg (p := p)
  have := Zeta.ZetaKatzMeasure.witt_coef (p := p)
  obtain ⟨g, -⟩ := lift r su ((residue W).comp w)
  obtain ⟨f, rfl⟩ := lift (residue W) residue_surjective r
  let z := (g.comp (algebraMap ℤ_[p] _)).toAlgebra
  refine ⟨O, _, z, ‹_›, f.toAlgebra, ArtinSoluble.CA.finite_of_radical (maximalIdeal O) f ?_ su,
    ⟨fun F' m => (Zeta.exists_kernel_eq_map ((Zeta.ZetaKatzMeasure.exists_kroneckerClassFamily E F.odd).choose F' m) (⟨g, fun _ => rfl⟩ : _ →ₐ[ℤ_[p]] O)).choose⟩⟩
  rw [IsCoef.maximalIdeal_eq (O := O), Ideal.map_span, Set.image_singleton, map_natCast, Ideal.radical_eq_sInf]
  simp only [Ideal.span_singleton_le_iff_mem]
  exact le_antisymm (sInf_le ⟨IsScal.p_mem, inferInstance⟩) (le_sInf fun J h => (eq_maximalIdeal (h.2.isMaximal fun e => NeZero.ne (p : W) (e.le h.1))).ge)

section
open ArtinAllFields.OperatorCalculus (tens)
open Pat.RankOne₂ (NullMapsInDegree)
variable (D : Sh.Num F) {B k : Type} [CommRing B] [Field k] {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A} (a : A →+* B) (b : B →+* k) {j : ℤ}

theorem homologyMap_patchFunctor_eq_zero {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (f : Y ⟶ Y) (h : (tens a).cx.map ((Sh.patchingFunctor x).map f) ∈ NullMapsInDegree _ _ ⊥ j) :
    HomologicalComplex.homologyMap ((Sh.patchingFunctor ((b.comp a).comp x)).map f) j = 0 := by
  have e := Functor.isoWhiskerRight (Sh.nonempty_patF_comp_tens_iso x a).some (tens b).cx ≪≫ (Sh.nonempty_patF_comp_tens_iso (a.comp x) b).some
  rw [← RingHom.comp_assoc] at e
  exact Lw.homologyMap_eq_zero_of_mem_nl ((congrArg (· ∈ NullMapsInDegree _ _ ⊥ j) (NatIso.naturality_1 e f)).mp (Pat.RankOne₂.comp_mem_null_of_right (Pat.RankOne₂.comp_mem_null_of_left (Lw.coeff_map_mem_nl (tens b) h) _) _))

variable [∀ j, Algebra ℤ_[p] (R j)] {y : Sh.Datum 1 (StageRingProduct R) S} {Z : D.Ops 1 S R}

theorem homologyMap_patchedOperatorEnd_eq_zero : (tens a).cx.map (D.patchedOperatorEnd x ⊥ Z y).asHom ∈ NullMapsInDegree _ _ ⊥ j → HomologicalComplex.homologyMap (D.patchedOperatorEnd ((b.comp a).comp x) ⊥ Z y) j = 0 := by
  delta Sh.Num.patchedOperatorEnd Sh.Num.patchedFlagComplex; exact homologyMap_patchFunctor_eq_zero a b _

theorem stOp_mem_nl (ok : y.Ok) (i : StageIndex₂) (z : KatzOperator.H₀ ((Z i).on (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) ∅) = 0) : (Lw.stOp D y i Z).asHom ∈ NullMapsInDegree (Lw.stageComplex₃ D y i) (Lw.stageComplex₃ D y i) ⊥ 0 :=
  Lw.mem_nullHomotopic_of_homologyMap_eq_zero D.X (Ψ := D.X.sys _ ∅) (Lw.admissible_rank_one_stage D ok i) (Pat.RankOne₂.ord_one D.X _ (D.stageCharacter₂ y i) ∅) D.X.valid_sys.isDifferentialGraded₂ (LinearMap.congr_fun z)
end

theorem rigid_of {O k : Type} [CommRing O] [Algebra ℤ_[p] O] [ArtinAllFields.IsCoef p O] (κ : Pat.KroneckerClassFamily E O) (D : Sh.Num F) [ArtinSoluble.CA.IsCNL A] [Field k] [CharZero k] {R : ℕ → Type}
    [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra O (R j)] (_ : ∀ j, Module.Finite O (R j)) {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x) (full : S.Full) {y : Sh.Datum 1 (StageRingProduct R) S}
    (ok : y.Ok) {δ : ArtinAllFields.Pt (OO O) (S.Tor 1) A} (un : y.Under x δ) {tf : tors _ _ ≤ RingHom.ker δ} (fl : (Ideal.Quotient.lift _ δ tf).Flat) {Z : D.Ops 1 S R}
    (z : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, KatzOperator.H₀ ((Z i).on (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) ∅) = 0) (f : A →+* k) (j) :
    HomologicalComplex.homologyMap (D.patchedOperatorEnd (f.comp x) ⊥ Z y) j = 0 := by
  obtain ⟨B, _, a, b, rfl, fa, u⟩ : ∃ (B : Type) (_ : CommRing B) (a : A →+* B) (b : B →+* k), b.comp a = f ∧ a.Flat ∧ IsUnit (a p) :=
    ⟨Localization.Away (p : A), _, _, _, IsLocalization.Away.lift_comp (p : A) (g := f) (by simpa using NeZero.ne p), RingHom.flat_algebraMap_iff.2 inferInstance,
      IsLocalization.Away.algebraMap_isUnit _⟩
  have fl : (a.comp δ).Flat := Lw.flat_tors (p := p) (a.comp (x.comp (algebraMap ℤ_[p] _))) (fl.comp fa) (map_natCast a p ▸ u)
  obtain ⟨Y, M, r⟩ := Lw.exists_resolved D κ l full ok un
  exact homologyMap_patchedOperatorEnd_eq_zero D a b (r.rigid (j := j) M fl (Lw.oop_mem_nl_of_eventually_stOp D y l (T := Z) (z.mono fun i => stOp_mem_nl D ok i)))

variable [Algebra ℤ_[p] W] (ρ : Root 𝔣)

def Root.selfNumbering : NumberedSplittingAlgebra 𝔣 where
  Λ := 𝔣.Λ
  alg := .id _
  tw := .right
  fin := .self _
  free := .self _
  y := ρ.y
  small := ⟨fun _ => ρ.small, 𝔣.small.η⟩
  nb := ρ.numbered (.id _)
  same := by constructor <;> first | exact Fin.forall_fin_one.2 ρ.wild | rfl
  disc := by
    let c (k) : W := if ∀ v i, 𝔣.var k ≠ .a v i then 1 else -1
    have e : (MvPowerSeries.rescaleAlgHom c).comp (MvPowerSeries.rescaleAlgHom c) = .id W _ := by
      rw [← MvPowerSeries.rescaleAlgHom_mul, ← MvPowerSeries.rescaleAlgHom_one]; exact congrArg _ (funext fun k => mul_self_eq_one_iff.2 (ite_eq_or_eq ..))
    have x (k) : MvPowerSeries.rescaleAlgHom c (.X k) = c k • .X k := MvPowerSeries.substAlgHom_X ..
    refine ⟨.ofAlgHom _ _ e e, fun k => ⟨fun v => Fin.forall_fin_one.2 fun h => (x k).trans (.trans (NumberedRoots.inc_inj 𝔣 ?_) (congrArg (· - 1) (ρ.φ v)).symm), fun h => (x k).trans ?_⟩⟩
    · have s : NumberedRoots.inc 𝔣 (𝔣.y.s v 0) = (-1) ^ 1 * (uT (OO W) F 0).rev ⟨v.1.1, v.2⟩ 1 := 𝔣.s v 0
      rw [show c k = -1 from if_neg fun n => n _ _ h, neg_one_smul, RingHom.map_neg, NumberedRoots.inc_X, h, RingHom.map_sub, s, (rev_eq _ _).2.1, RingHom.map_one, pow_one, neg_mul_neg, one_mul,
        sub_sub_cancel_left]; rfl
    · rw [show c k = 1 from if_pos h, one_smul]; rfl
  st _ := .id _ _
  oo := .id _
  ultrapowerMap_lim _ := rfl

theorem Root.exists_flat (dp : S.IsDeep) (O : Type) [CommRing O] [Algebra ℤ_[p] O] [ArtinAllFields.IsCoef p O] [Algebra O W] [Module.Finite O W] : (∀ j, Module.Finite O (TruncatedStageRing 𝔣.Λ j)) ∧
    ∃ δ : ArtinAllFields.Pt (OO O) (S.Tor 1) (OO 𝔣.Λ), ρ.y.st.Under (Sh.lim _) δ ∧ ∃ tf : tors _ _ ≤ RingHom.ker δ, (Ideal.Quotient.lift _ δ tf).Flat := by
  have k (ν : NumberedSplittingAlgebra 𝔣) (_ : Algebra O ν.Λ) (e : ∀ a, algebraMap O ν.Λ a = algebraMap W _ (algebraMap O W a)) : (∀ j, Module.Finite O (TruncatedStageRing ν.Λ j)) ∧
      ∃ δ : ArtinAllFields.Pt (OO O) (S.Tor 1) (OO ν.Λ), ν.y.st.Under (Sh.lim _) δ ∧ ∃ tf : tors _ _ ≤ RingHom.ker δ, (Ideal.Quotient.lift _ δ tf).Flat := by
    have := IsScalarTower.of_algebraMap_eq e
    obtain ⟨fin, δ, un, h⟩ := ν.exists_under dp O
    obtain ⟨tf, fl⟩ := ν.flat dp δ h
    obtain ⟨_, _⟩ := ν.regular
    exact ⟨fin, δ, un, tf, fl (u := .id _) (.of_bijective Function.bijective_id) (map_natCast (ultraLimitHom ν.Λ) p ▸ Fr.lim_mem fun _ => ν.res.1) (by simp [Sh.Datum.disc, Sh.disc])⟩
  exact k ρ.selfNumbering (inferInstance : Algebra O 𝔣.Λ) (IsScalarTower.algebraMap_apply O W 𝔣.Λ)

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
