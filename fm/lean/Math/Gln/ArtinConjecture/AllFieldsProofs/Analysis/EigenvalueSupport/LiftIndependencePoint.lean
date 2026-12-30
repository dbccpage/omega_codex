import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.LiftIndependenceBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.InducedTowerSupport.Iff3
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory ArtinAllFields.Cx ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.Sh

section pt
variable {p : ℕ} [Fact p.Prime] (E' : PField p) [FiniteDimensional ℚ_[p] E']

abbrev integersDomain₂ : EveryFieldAutomorphy.Dom E' := { R := EveryFieldAutomorphy.IntegerSubring₂ E', loc := ⟨fun _ => id⟩ }

theorem limit_comp_const_bijective : Function.Bijective ((ArtinAllFields.Pat.ultraLimitHom (EveryFieldAutomorphy.IntegerSubring₂ E')).comp (Pi.constRingHom ArtinAllFields.Pat.StageIndex₂ (EveryFieldAutomorphy.IntegerSubring₂ E'))) :=
  ArtinAllFieldsProofs.InducedTowerSupport.ultrapower_diagonal_bijective (integersDomain₂ E')

@[instance_reducible] def integersPadicAlgebra : Algebra ℤ_[p] (EveryFieldAutomorphy.IntegerSubring₂ E') := (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E').toAlgebra

attribute [local instance] integersPadicAlgebra

def evO : ArtinAllFields.Pat.OO (EveryFieldAutomorphy.IntegerSubring₂ E') →+* PadicAlgCl p :=
  (EveryFieldAutomorphy.IntegerSubring₂ E').subtype.comp (RingEquiv.ofBijective _ (limit_comp_const_bijective E')).symm.toRingHom

theorem eval_limit_const (a : EveryFieldAutomorphy.IntegerSubring₂ E') : evO E' (ArtinAllFields.Pat.ultraLimitHom (EveryFieldAutomorphy.IntegerSubring₂ E') fun _ => a) = a.1 :=
  congrArg Subtype.val ((RingEquiv.ofBijective _ (limit_comp_const_bijective E')).symm_apply_apply a)

def pt : StageRingProduct (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E')) →+* PadicAlgCl p := (evO E').comp (Sh.lim (EveryFieldAutomorphy.IntegerSubring₂ E'))

theorem pt_ae : FactorsThroughGerm (pt E') :=
  (factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing (EveryFieldAutomorphy.IntegerSubring₂ E'))) (isLim_lim (EveryFieldAutomorphy.IntegerSubring₂ E'))).comp (evO E')

theorem isSt_St_integers (j : ℕ) : IsSt p (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') j) := isSt_st (EveryFieldAutomorphy.DomainFamilyAlgebra.p_nonunit E') j

variable {E'} {E : PField p} {B : EveryFieldAutomorphy.Dom E} (b : B.Pt) (m : ∀ a, b.f a ∈ E')

def gO : B →+* EveryFieldAutomorphy.IntegerSubring₂ E' := b.f.codRestrict _ fun a => ⟨m a, b.le a⟩

omit [FiniteDimensional ℚ_[p] E'] in
theorem integralPointHom_val (a : B) : (gO b m a).1 = b.f a := rfl

omit [FiniteDimensional ℚ_[p] E'] in
theorem maximalIdeal_le_comap_integralPointHom : IsLocalRing.maximalIdeal B ≤ (IsLocalRing.maximalIdeal (EveryFieldAutomorphy.IntegerSubring₂ E')).comap (gO b m) :=
  fun a h => EveryFieldAutomorphy.IntegerSubring₂.not_isUnit.2 (b.lt a h)

omit [FiniteDimensional ℚ_[p] E'] in
theorem maximalIdeal_pow_le_comap_integralPointHom (n : ℕ) : IsLocalRing.maximalIdeal B ^ n ≤ (IsLocalRing.maximalIdeal (EveryFieldAutomorphy.IntegerSubring₂ E') ^ n).comap (gO b m) :=
  (Ideal.pow_right_mono (maximalIdeal_le_comap_integralPointHom b m) n).trans (Ideal.le_comap_pow _ n)

def φO (i : ArtinAllFields.Pat.StageIndex₂) : TruncatedStageRing B i.1 →+* TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1 := Ideal.quotientMap _ (gO b m) (maximalIdeal_pow_le_comap_integralPointHom b m _)


theorem pt_eq (f : ArtinAllFields.Pat.OO B →+* PadicAlgCl p) (fe : ∀ a, f (ArtinAllFields.Pat.ultraLimitHom B fun _ => a) = b.f a) :
    f.comp (Sh.lim B) = (pt E').comp (Sh.sqMap (φO b m)) := by
  refine RingHom.ext fun z => ?_
  obtain ⟨a, rfl⟩ := red_surjective B z
  obtain ⟨c, hc⟩ := (ArtinAllFieldsProofs.InducedTowerSupport.ultrapower_diagonal_bijective B).2 (ArtinAllFields.Pat.ultraLimitHom B a)
  have key : ArtinAllFields.Pat.ultraLimitHom (EveryFieldAutomorphy.IntegerSubring₂ E') (fun i => gO b m (a i)) = ArtinAllFields.Pat.ultraLimitHom (EveryFieldAutomorphy.IntegerSubring₂ E') fun _ => gO b m c := by
    rw [← sub_eq_zero, ← RingHom.map_sub, Sh.Tot.ultralimit_eq_zero_iff₂]
    intro n
    have z : ArtinAllFields.Pat.ultraLimitHom B (a - fun _ => c) = 0 := by rw [RingHom.map_sub]; exact sub_eq_zero.2 hc.symm
    refine ((Sh.Tot.ultralimit_eq_zero_iff₂.1 z) n).mono fun i hi => ?_
    have := maximalIdeal_pow_le_comap_integralPointHom b m n hi
    simpa using this
  show f (Sh.lim B (red B a)) = evO E' (Sh.lim (EveryFieldAutomorphy.IntegerSubring₂ E') (Sh.sqMap (φO b m) (red B a)))
  rw [Sh.lim_red, show Sh.sqMap (φO b m) (red B a) = red (EveryFieldAutomorphy.IntegerSubring₂ E') (fun i => gO b m (a i)) from rfl, Sh.lim_red, key, ← hc, fe, eval_limit_const, integralPointHom_val]

end pt

attribute [local instance] integersPadicAlgebra

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Num D.K} {V : Block D 𝔫} {S : D.K.Lev}
  {δ : EveryFieldAutomorphy.Chars D (PadicAlgCl p)} {ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)} {η : ArtinAllFields.EF.RankInduction₂.TamePrime D.K → Fin D.N → PadicAlgCl p}
  {E' : PField p} [FiniteDimensional ℚ_[p] E']

abbrev yO (L : V.Lift S δ ρ η) (m : ∀ a, L.b.f a ∈ E') : Datum D.N (StageRingProduct (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E'))) S := L.y.st.map (Sh.sqMap (φO L.b m))

abbrev OcO (V : Block D 𝔫) (y : Datum D.N (StageRingProduct (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E'))) S) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) (π : Tower D.N 𝔫.K (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E'))) : Prop :=
  SmallSlope.EigensystemOccurs₃ (ι := {v // v ∉ S.primes} × ℕ) (fun i => (ρ (ArtinAllFields.Gal.frob i.1.1)).charpolyRev.coeff i.2) (pt E') y V.blk
    (fun i => 𝔫.hecke D.N S (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E')) i.1.1 i.2) π

attribute [local irreducible] Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild in
theorem occurrence_eigenvalue_charpolyRev (L : V.Lift S δ ρ η) (π : ∀ (R : Type) [CommRing R], (L.B →+* R) → RepCochainComplex R (ArtinAllFields.Cx.GA 𝔫.K D.N)) :
    L.HeckePolynomialsOccur π ↔ SmallSlope.Eig (L.f.comp (Sh.lim L.B)) L.y.st V.blk (fun i => π (TruncatedStageRing L.B i.1) (algebraMap _ _))
      fun v i => (ρ (ArtinAllFields.Gal.frob v)).charpolyRev.coeff i := by
  delta Block.Lift.HeckePolynomialsOccur SmallSlope.Eig; exact .rfl

theorem iff_ocO (deep : S.IsDeep) (L : V.Lift S δ ρ η) (m : ∀ a, L.b.f a ∈ E')
    (π : ∀ (R : Type) [CommRing R], (L.B →+* R) → RepCochainComplex R (ArtinAllFields.Cx.GA 𝔫.K D.N)) (π₀ : Tower D.N 𝔫.K (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E'))) {c : ℕ}
    (tw : IsTower V.blk.V fun i : ArtinAllFields.Pat.StageIndex₂ => π (TruncatedStageRing L.B i.1) (algebraMap _ _))
    (sl : IsSlope p V.blk.V (p ^ c) fun i : ArtinAllFields.Pat.StageIndex₂ => π (TruncatedStageRing L.B i.1) (algebraMap _ _))
    (bc : ∀ i : ArtinAllFields.Pat.StageIndex₂, Nonempty (Sh.ComplexBaseChangeData (φO L.b m i) (π (TruncatedStageRing L.B i.1) (algebraMap _ _)) (π₀ i))) :
    L.HeckePolynomialsOccur π ↔ OcO V (yO L m) ρ π₀ := by
  have := isSt_St_integers (p := p) E'
  have ok : L.y.st.Ok := L.small.ok deep L.B.p_nonunit
  have ae : FactorsThroughGerm (L.f.comp (Sh.lim L.B)) := (factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing L.B)) (isLim_lim L.B)).comp L.f
  refine (occurrence_eigenvalue_charpolyRev L π).trans ((SmallSlope.eig_iff ok V.set_le tw sl ae).trans ?_)
  refine (SmallSlope.oc_iff_oc_baseChange ok V.set_le tw sl (pt_ae E') (pt_eq L.b m L.f L.f_eq) bc).trans ?_
  have e : (fun i : {v // v ∉ S.primes} × ℕ => 𝔫.push S (φO L.b m) (𝔫.hecke D.N S (TruncatedStageRing L.B) i.1.1 i.2)) =
      fun i => 𝔫.hecke D.N S (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E')) i.1.1 i.2 := funext fun a => funext fun i => by
    by_cases h : 𝔫.pl a.1.1 i.2 ∈ 𝔫.lev S i.2
    · simpa only [Num.push, Num.hecke, Oper.hecke, if_pos h, map_zero] using Oper.push_algebraMap (N := D.N) (X := 𝔫.X) (S := 𝔫.lev S i.2) (φO L.b m i) le_rfl 0
    · exact Oper.push_hecke (φO L.b m i) le_rfl (𝔫.isLev S i.2) (𝔫.isLev S i.2) _ h _
  exact Iff.of_eq (congrArg (fun T => SmallSlope.EigensystemOccurs₃ (ι := {v // v ∉ S.primes} × ℕ) (fun i => (ρ (ArtinAllFields.Gal.frob i.1.1)).charpolyRev.coeff i.2) (pt E') (yO L m) V.blk T π₀) e)

theorem integralOccurrence_congr_lift (L L' : V.Lift S δ ρ η) (m : ∀ a, L.b.f a ∈ E') (m' : ∀ a, L'.b.f a ∈ E') (π : Tower D.N 𝔫.K (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E'))) :
    OcO V (yO L m) ρ π ↔ OcO V (yO L' m') ρ π := by
  refine occurrence_congr_datum _ _ ?_ ?_ (blk_congr _ _ _ fun i k a ha => ?_)
  · refine funext fun v => funext fun k => funext fun i => ?_
    exact congrArg (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1))
      (Subtype.ext (((L.tame v ⟨v.1.1, v.2⟩ rfl k).1).trans ((L'.tame v ⟨v.1.1, v.2⟩ rfl k).1).symm) : gO L.b m (L.y.η v k) = gO L'.b m' (L'.y.η v k))
  · refine funext fun v => funext fun k => funext fun i => ?_
    exact congrArg (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1))
      (Subtype.ext (((L.tame v ⟨v.1.1, v.2⟩ rfl k).2).trans ((L'.tame v ⟨v.1.1, v.2⟩ rfl k).2).symm) : gO L.b m (L.y.s v k) = gO L'.b m' (L'.y.s v k))
  · have fin : (ArtinAllFields.Cx.wild p 𝔫.K \ V.blk.V).Finite := (ArtinAllFields.Cx.Lc.finite_wild (p := p) (K := 𝔫.K)).subset Set.sdiff_subset
    rw [← ha, ← ArtinAllFields.EF.Sh.FixedFieldPlaces.prod_part a fin, map_prod, map_prod]
    refine Finset.prod_congr rfl fun w hw => ?_
    obtain ⟨wd, nv⟩ := fin.mem_toFinset.1 hw
    have wi : part (ArtinAllFields.Cx.wild p 𝔫.K) (part {w} a) = part {w} a := by
      rw [ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 wd)]
    obtain ⟨v, g, hg⟩ := exists_local_element_off_block V (S := S) wd nv (part {w} a) (by rw [ArtinAllFields.Cx.part_part, Set.inter_self])
    simp only [Num.stageCharacter₂]
    rw [BlockExistence.chr_wild 𝔫 _ _ wi, BlockExistence.chr_wild 𝔫 _ _ wi, hg]
    refine Units.ext ?_
    exact congrArg (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E') (TruncatedStageRing (EveryFieldAutomorphy.IntegerSubring₂ E') i.1))
      (Subtype.ext ((L.δ_eq v g k).trans (L'.δ_eq v g k).symm) : gO L.b m (L.y.δ k _ : L.B) = gO L'.b m' (L'.y.δ k _ : L'.B))

end ArtinAllFieldsProofs.InducedTowerSupport.Iff3
