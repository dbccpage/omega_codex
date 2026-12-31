import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.Tower
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleCharts
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodFibres
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ExponentialNaturality
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.TraceForm
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodDiscreteness
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.ProjectiveModules
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.Normalisation
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.ExponentialMap
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodExistence
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ContinuousFamiliesWeilPairing
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (ContinuousFamilyCalculus ChartLoc ExpCalc FreeLoc Norm NormDet Shrink TorsionFamilyRigidity WeilPairingConstantInFamilies)
open AbS
structure Hy : Prop where
  ec : ExpCalc
  pi : PresentationIsomorphism
  po : UniformizationPresentation
  cmp : Cmp
  cnt : Cnt
  one : One
  disc : Disc
  span : SpanPsi
  ph : PresentationTransport
  cf : ContinuousFamilyCalculus
  tors : TorsionFamilyRigidity
  weil : WeilPairingConstantInFamilies
  cl : ChartLoc
  shrink₃ : Shrink
  nrm : Norm
  nd : NormDet
  fl : FreeLoc
  per : UniformisationInFamilies
  uniformisationExists₄ : UniformisationExists
  unsurj : UniformisationSurjective₂
  uniff : UniformisationRelIffHom
  ent : Entry
  lv : LevelStructureCalculus
  rc : RelCalc
  ob : ModuliObjectBaseChange
variable {c : TwistedCommonSetting} {i : Lev c.D}
theorem EquivalentVia.refl (β : c.B) (x : AdelicTowerGroup c) : EquivalentVia i β x β x 1 1 :=
  ⟨one_pos, by simp, 1, one_mem _, by simp⟩
theorem EquivalentVia.symm {β β' : c.B} {x x' γ r} (h : EquivalentVia i β x β' x' γ r) : EquivalentVia i β' x' β x γ⁻¹ r⁻¹ := by
  obtain ⟨h0, h1, δ, hδ, h2⟩ := h
  refine ⟨inv_pos.2 h0, ?_, δ⁻¹, inv_mem hδ, ?_⟩
  · have hr : (r : c.k) ≠ 0 := by exact_mod_cast h0.ne'
    have h3 : star ((γ⁻¹ : c.Bˣ) : c.B) * star (γ : c.B) = 1 := by rw [← star_mul, Units.mul_inv, star_one]
    rw [h1, ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, smul_smul, Rat.cast_inv,
      inv_mul_cancel₀ hr, one_smul, ← mul_assoc, ← mul_assoc, h3, one_mul, Units.mul_inv_cancel_right]
  · rw [map_inv, InvMemClass.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, h2, mul_inv_cancel_right]
theorem EquivalentVia.trans {β β' β'' : c.B} {x x' x'' γ r γ' r'} (h : EquivalentVia i β x β' x' γ r) (h' : EquivalentVia i β' x' β'' x'' γ' r') :
    EquivalentVia i β x β'' x'' (γ' * γ) (r * r') := by
  obtain ⟨h0, h1, δ, hδ, h2⟩ := h
  obtain ⟨h0', h1', δ', hδ', h2'⟩ := h'
  refine ⟨mul_pos h0 h0', ?_, δ' * δ, mul_mem hδ' hδ, ?_⟩
  · rw [h1, h1']
    simp only [← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, smul_smul, Rat.cast_mul, Units.val_mul, star_mul,
      mul_assoc, mul_comm (r' : c.k)]
  · rw [map_mul, mul_assoc, h2, ← mul_assoc, h2', MulMemClass.coe_mul, mul_assoc]
variable (i) in
def cls : Setoid c.Tri where
  r τ τ' := ∃ γ r, EquivalentVia i τ.β τ.x τ'.β τ'.x γ r
  iseqv := ⟨fun _ => ⟨_, _, EquivalentVia.refl _ _⟩, fun ⟨_, _, h⟩ => ⟨_, _, h.symm⟩,
    fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, h.trans h'⟩⟩
variable (i) in
abbrev TripleClasses : Type := Quotient (cls i)
variable (i) in
def GG (τ : c.Tri) : Subgroup c.Bˣ where
  carrier := {γ | EquivalentVia i τ.β τ.x τ.β τ.x γ 1}
  one_mem' := EquivalentVia.refl _ _
  mul_mem' := fun ha hb => by simpa using EquivalentVia.trans hb ha
  inv_mem' := fun ha => by simpa using EquivalentVia.symm ha
variable (c) in
def tr : c.Bˣ →* GL (Fin c.D.N) ℂ where
  toFun γ := ⟨(c.I.ψ (γ⁻¹ : c.Bˣ))ᵀ, (c.I.ψ γ)ᵀ, by rw [← Matrix.transpose_mul, psi_mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, psi_inv_mul, Matrix.transpose_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [Matrix.transpose_mul])
theorem tr_mulVec (γ : c.Bˣ) (u) : (tr c γ).val *ᵥ u = u ᵥ* c.I.ψ (γ⁻¹ : c.Bˣ) := Matrix.mulVec_transpose _ _
theorem tr_fix {τ : c.Tri} {γ} (h : γ ∈ GG i τ) : (tr c γ).valᴴ * NegInverseTranspose τ * (tr c γ).val = NegInverseTranspose τ := by
  have h1 : (τ.β : c.B) = star (γ : c.B) * τ.β * γ := by simpa using h.2.1
  have h2 : ((τ.β⁻¹ : c.Bˣ) : c.B) = (γ⁻¹ : c.Bˣ) * (τ.β⁻¹ : c.Bˣ) * star ((γ⁻¹ : c.Bˣ) : c.B) := by
    simp only [Units.val_inv_eq_inv_val]
    conv_lhs => rw [h1]
    simp [mul_assoc]
  show ((c.I.ψ (γ⁻¹ : c.Bˣ))ᵀ)ᴴ * NegInverseTranspose τ * (c.I.ψ (γ⁻¹ : c.Bˣ))ᵀ = NegInverseTranspose τ
  rw [NegInverseTranspose]
  conv_rhs => rw [h2, map_mul, map_mul, psi_star]
  simp only [Matrix.transpose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rfl
theorem eq_one_of_rationalPoint_eq_one {γ : c.Bˣ} (h : (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : AdelicTowerGroup c) = 1) : γ = 1 := by
  have h1 : (Algebra.TensorProduct.includeRight (R := c.k) (A := Ad c.k) (B := c.B)) γ = 1 := congrArg Units.val h
  have hn : Function.Injective (algebraMap c.k (Ad c.k)) := by
    obtain ⟨𝔭, h𝔭⟩ := Ideal.exists_maximal (𝓞 c.k)
    have : Nontrivial (Ad c.k) := (ev (⟨𝔭, h𝔭.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField h𝔭
      (RingOfIntegers.not_isField c.k)⟩ : Pl c.k)).toRingHom.domain_nontrivial
    exact (algebraMap c.k (Ad c.k)).injective
  exact Units.ext (Algebra.TensorProduct.includeRight_injective hn (h1.trans (map_one _).symm))
variable (c i) in
structure PeriodMapSetting : Type 1 where
  R : Type
  [cr : CommRing R]
  s₀ : 𝓞 c.k →+* R
  S : Sh i s₀
  ρ : R →+* ℂ
  Y : SmallScheme₄
  f : Y ⟶ Sp ℂ
  a : Y ⟶ S.X
  inj : Function.Injective ρ
  hs : ρ.comp s₀ = sC c.k c.I.φ
  ok : i.Ok s₀
  pb : IsPullback a f S.f (spm ρ)
attribute [instance] PeriodMapSetting.cr
namespace PeriodMapSetting
open _root_.UnitaryShimuraModels.PeriodMap₃.PeriodMapSetting₂
variable (E : PeriodMapSetting c i)
include E in
theorem dis : IsUnit (sC c.k c.I.φ c.D.dis) := by rw [← E.hs]; exact E.ok.2.2.map E.ρ
def Rep (τ : c.Tri) (y : Sp ℂ ⟶ E.Y) : Prop := y ≫ E.f = 𝟙 _ ∧
  ∃ (p : c.ComplexTowerPoint) (o : NaiveModuliObject₂ i ℂ), c.Un p τ ∧ IsImageAtLevel₂ i p o ∧ y ≫ E.a ≫ E.S.c = E.S.pt E.ρ o
theorem ext {T : SmallScheme₄} {y y' : T ⟶ E.Y} (h : y ≫ E.f = y' ≫ E.f) (h' : y ≫ E.a ≫ E.S.c = y' ≫ E.a ≫ E.S.c) :
    y = y' := by
  have := E.S.cl
  exact E.pb.hom_ext ((cancel_mono E.S.c).1 (by simpa using h')) h
theorem rep_ex (hy : Hy) (τ : c.Tri) : ∃ y, E.Rep τ y := by
  obtain ⟨p, hp⟩ := hy.unsurj c τ
  obtain ⟨o, ho⟩ := hy.ent _ _ ℂ _ i p
  have h1 : o.Adm (E.ρ.comp E.s₀) := by rw [E.hs]; exact ((hy.lv _ _ ℂ _ i E.dis).1 o).2 ⟨p, ho⟩
  obtain ⟨x, hx⟩ := (E.S.adm E.ρ o E.inj).2 h1
  have h2 : x ≫ E.S.f = 𝟙 _ ≫ spm E.ρ := by rw [← Category.assoc, hx, E.S.pt_over, Category.id_comp]
  exact ⟨E.pb.lift x _ h2, E.pb.lift_snd _ _ _, p, o, hp, ho, by rw [E.pb.lift_fst_assoc, hx]⟩
theorem adm (hy : Hy) {x : Sp ℂ ⟶ E.S.X} {o : NaiveModuliObject₂ i ℂ} (h : x ≫ E.S.c = E.S.pt E.ρ o) :
    ∃ (p : c.ComplexTowerPoint) (τ : c.Tri), c.Un p τ ∧ IsImageAtLevel₂ i p o := by
  have h1 := (E.S.adm E.ρ o E.inj).1 ⟨x, h⟩
  rw [E.hs] at h1
  obtain ⟨p, hp⟩ := ((hy.lv _ _ ℂ _ i E.dis).1 o).1 h1
  obtain ⟨τ, hτ⟩ := hy.uniformisationExists₄ c p
  exact ⟨p, τ, hτ, hp⟩
theorem rep_of (hy : Hy) {y : Sp ℂ ⟶ E.Y} (h : y ≫ E.f = 𝟙 _) {o : NaiveModuliObject₂ i ℂ}
    (ho : y ≫ E.a ≫ E.S.c = E.S.pt E.ρ o) : ∃ τ, E.Rep τ y := by
  obtain ⟨p, τ, h1, h2⟩ := E.adm hy (x := y ≫ E.a) ((Category.assoc _ _ _).trans ho)
  exact ⟨τ, h, p, o, h1, h2, ho⟩
theorem rep_surj (hy : Hy) {y : Sp ℂ ⟶ E.Y} (h : y ≫ E.f = 𝟙 _) : ∃ τ, E.Rep τ y := by
  obtain ⟨o, ho⟩ := E.S.pt_surj E.ρ (y ≫ E.a ≫ E.S.c) (by
    rw [Category.assoc, Category.assoc, E.pb.w, ← Category.assoc, h, Category.id_comp])
  exact E.rep_of hy h ho.symm
theorem rep_iff (hy : Hy) {τ τ' : c.Tri} {y y'} (h : E.Rep τ y) (h' : E.Rep τ' y') : y = y' ↔ GiveSameLevelPoint i τ τ' := by
  obtain ⟨h0, p, o, h1, h2, h3⟩ := h
  obtain ⟨h0', p', o', h1', h2', h3'⟩ := h'
  have e : y = y' ↔ o'.Iso o := by
    rw [← E.S.pt_iff E.ρ, ← h3, ← h3']
    exact ⟨fun h => by rw [h], fun h => E.ext (h0.trans h0'.symm) h.symm⟩
  rw [e, (hy.lv _ _ ℂ _ i E.dis).2.2 p' p o' o h2' h2, giveSameLevelPoint_iff]
  exact exists_congr fun δ => and_congr_right fun _ => (hy.uniff c).1 p p' τ τ' δ h1 h1'
theorem rep_of_giveSameLevelPoint (hy : Hy) {τ τ' : c.Tri} {y} (h : E.Rep τ' y) (hk : GiveSameLevelPoint i τ τ') : E.Rep τ y := by
  obtain ⟨y', h'⟩ := E.rep_ex hy τ
  rwa [← (E.rep_iff hy h' h).2 hk]
theorem exists_lattice_of_rep (hy : Hy) {τ : c.Tri} {y} (h : E.Rep τ y) : ∃ q, Lat c τ.β τ.x q := by
  obtain ⟨-, p, o, h1, h2, -⟩ := h
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds ℂ _ o.X
  obtain ⟨ex, he⟩ := hy.ec.1 _ _ d
  obtain ⟨J, q, κ, h⟩ := hy.po c i p τ o d ex h1 h2 he
  exact ⟨q, h.lat⟩
include E in
theorem lat (hy : Hy) (τ : c.Tri) : ∃ q, Lat c τ.β τ.x q := (E.rep_ex hy τ).elim fun _ h => E.exists_lattice_of_rep hy h
include E in
theorem free (hy : Hy) {τ : c.Tri} {γ r} (h : EquivalentVia i τ.β τ.x τ.β τ.x γ r) {s : ℂ}
    (hs : uu τ = s • (uu τ ᵥ* c.I.ψ γ)) : γ = 1 := by
  obtain ⟨δ, hδ, lam, h1⟩ := hom_of i h hs
  obtain ⟨p, hp⟩ := hy.unsurj c τ
  have h2 := ((hy.uniff c).1 p p τ τ δ hp hp).2 ⟨γ, lam, h1⟩
  have h3 := (hy.rc _ _ ℂ _).2.2.2.2.2 i δ p hδ h2
  have h4 := h1.2.2
  rw [h3, map_one, OneMemClass.coe_one, mul_one, mul_eq_right] at h4
  exact eq_one_of_rationalPoint_eq_one h4
end PeriodMapSetting
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (IsExp neg_ne neg_smul' prop_of)
open AbS
variable {c : TwistedCommonSetting} {i : Lev c.D}
theorem addHom_inv_natCast_mul {W : Type} [AddCommGroup W] [Module ℂ W] (J : c.B →+ W) (n : ℕ) (hn : 0 < n) (y : c.B) :
    J (algebraMap c.k c.B (n : c.k)⁻¹ * y) = (n : ℂ)⁻¹ • J y := by
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (n : c.k) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_inv_smul_iff₀ h1, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← Algebra.smul_def, ← Nat.cast_smul_eq_nsmul c.k,
    smul_smul, mul_inv_cancel₀ h2, one_smul]
variable {O : AbelianVarietyWithLevel c i} {d : O.X.Lie} {ex : d.V →+ O.X.P ℂ} {J J' : c.B →+ d.V} {q q' : ℚ} {τ τ' : c.Tri}
  {κ κ' : (Fin c.D.N → ℂ) →ₗ[ℂ] d.V}
theorem Pr0.da (hy : Hy) {β x} (h : Pr0 O d ex β x J q) {Da} (hD : Lie.IsDifferentialOf d d (End.h (O.ι c.D.a)) Da) (y) :
    J (y * aB c) = Da (J y) := by
  rw [← sub_eq_zero]
  refine hy.ec.2.2 _ _ d ex _ h.exp fun n hn => ?_
  rw [smul_sub, ← map_smul Da, ← addHom_inv_natCast_mul J n hn, ← addHom_inv_natCast_mul J n hn, map_sub, ← mul_assoc, h.lin,
    hy.ec.2.1 _ _ _ d d ex ex _ Da h.exp h.exp hD, sub_self]
theorem IsTriplePresentation.hom (hy : Hy) (h : IsTriplePresentation O d ex τ' J' q' κ') {γ r} (e : EquivalentVia i τ.β τ.x τ'.β τ'.x γ r)
    (hu : uu τ = uu τ' ᵥ* c.I.ψ γ) : IsTriplePresentation O d ex τ (J'.comp (AddMonoidHom.mulLeft (γ : c.B))) (q' / r) κ' where
  toPr0 := hy.ph c i O d ex _ _ _ _ _ _ γ r e h.toPr0
  injectivePresentation₂ := h.injectivePresentation₂
  kap y := by
    show J' (γ * (y * aB c)) - aC' c • J' (γ * y) = _
    rw [← mul_assoc, h.kap, hu, map_mul, Matrix.vecMul_vecMul]
theorem IsTriplePresentation.smul {u hu} (h : IsTriplePresentation O d ex (mkT τ u hu) J q κ) {s : ℂ} (hs : s ≠ 0) :
    IsTriplePresentation O d ex (mkT τ (s • u) (neg_smul' hu hs)) J q (s⁻¹ • κ) where
  toPr0 := h.toPr0
  injectivePresentation₂ := fun a b e => h.injectivePresentation₂ (smul_right_injective _ (inv_ne_zero hs) e)
  kap y := by
    rw [h.kap, covector_mk, covector_mk, Matrix.smul_vecMul, map_smul, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hs,
      one_smul]
theorem Pr0.ext (hy : Hy) (h : Pr0 O d ex τ.β τ.x J q) (h' : IsTriplePresentation O d ex τ' J' q' κ') :
    ∃ u hu, IsTriplePresentation O d ex (mkT τ u hu) J q κ' := by
  obtain ⟨γ, r, e, hJ⟩ := hy.cmp c i O d ex τ τ' J J' q q' κ' h h'
  refine ⟨_, neg_rel i e, h, h'.injectivePresentation₂, fun y => ?_⟩
  rw [← hJ, ← hJ, ← mul_assoc, h'.kap, covector_mk, map_mul, Matrix.vecMul_vecMul]
theorem IsTriplePresentation.cmp (hy : Hy) (h : IsTriplePresentation O d ex τ J q κ) (h' : IsTriplePresentation O d ex τ' J' q' κ') :
    ∃ γ r, EquivalentVia i τ.β τ.x τ'.β τ'.x γ r ∧ ∃ s : ℂ, uu τ = s • (uu τ' ᵥ* c.I.ψ γ) ∧ κ' = s • κ := by
  obtain ⟨γ, r, e, hJ⟩ := hy.cmp c i O d ex τ τ' J J' q q' κ' h.toPr0 h'
  refine ⟨γ, r, e, prop_of (hy.span c) h.injectivePresentation₂ (covector_ne_zero τ) ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [← h.kap, ← hJ, ← hJ, ← mul_assoc, h'.kap, map_mul, Matrix.vecMul_vecMul]
namespace PeriodMapSetting
open _root_.UnitaryShimuraModels.PeriodMap₃.PeriodMapSetting₂
variable (E : PeriodMapSetting c i)
include E in
theorem uniq (hy : Hy) (h : IsTriplePresentation O d ex τ J q κ) (h' : IsTriplePresentation O d ex τ J' q' κ') : κ' = κ := by
  obtain ⟨γ, r, e, s, h1, h2⟩ := h.cmp hy h'
  have h3 := E.free hy e h1
  rw [h3, Units.val_one, map_one, Matrix.vecMul_one, ← sub_eq_zero] at h1
  nth_rw 1 [← one_smul ℂ (uu τ)] at h1
  rw [← sub_smul, smul_eq_zero, sub_eq_zero] at h1
  rw [h2, ← h1.resolve_right (covector_ne_zero τ), one_smul]
theorem exists_isTriplePresentation_of_rep (hy : Hy) {y} (h : E.Rep τ y) {o : NaiveModuliObject₂ i ℂ} (ho : y ≫ E.a ≫ E.S.c = E.S.pt E.ρ o) (d : o.X.Lie)
    {ex} (he : IsExp o.X d ex) : ∃ J q κ, IsTriplePresentation (ob o) d ex τ J q κ := by
  obtain ⟨-, p, o₁, h1, h2, h3⟩ := h
  obtain ⟨θ, hθ⟩ := (E.S.pt_iff _ _ _).1 (h3.symm.trans ho)
  obtain ⟨⟨d₁⟩, -⟩ := lieEx_holds ℂ _ o₁.X
  obtain ⟨ex₁, he₁⟩ := hy.ec.1 _ _ d₁
  obtain ⟨J, q, κ, h⟩ := hy.po c i p τ o₁ d₁ ex₁ h1 h2 he₁
  obtain ⟨D, hD, -⟩ := lieD_holds ℂ _ _ _ _ d₁ d θ
  exact ⟨_, _, _, hy.pi c i (ob o₁) (ob o) θ d₁ d ex₁ ex D τ J q κ hθ hD he h⟩
theorem rep_of_isTriplePresentation (hy : Hy) {y : Sp ℂ ⟶ E.Y} (h0 : y ≫ E.f = 𝟙 _) {o : NaiveModuliObject₂ i ℂ}
    (ho : y ≫ E.a ≫ E.S.c = E.S.pt E.ρ o) {d : o.X.Lie} {ex J q κ} (h : IsTriplePresentation (ob o) d ex τ J q κ) : E.Rep τ y := by
  obtain ⟨τ', h1⟩ := E.rep_of hy h0 ho
  obtain ⟨J', q', κ', h2⟩ := E.exists_isTriplePresentation_of_rep hy h1 ho d h.exp
  obtain ⟨γ, r, e, s, h3, -⟩ := h.cmp hy h2
  exact E.rep_of_giveSameLevelPoint hy h1 ⟨γ, r, e, s, h3⟩
theorem rep_out (hy : Hy) {y} (h : E.Rep τ y) : ∃ (j : TripleClasses i) (u : _) (hu : _), E.Rep (mkT j.out u hu) y := by
  obtain ⟨γ, r, e⟩ : (cls i).r (Quotient.mk (cls i) τ).out τ := Quotient.mk_out τ
  exact ⟨_, _, neg_rel i e, E.rep_of_giveSameLevelPoint hy h ⟨γ, r, e, 1, by rw [covector_mk, one_smul]⟩⟩
def π (hy : Hy) (j : TripleClasses i) (u : Fin c.D.N → ℂ) : Sp ℂ ⟶ E.Y :=
  (E.rep_ex hy (if h : u ∈ UnitarySimilitudeShimura.Neg (NegInverseTranspose j.out) then mkT j.out u h else j.out)).choose
theorem π_rep (hy : Hy) (j : TripleClasses i) {u} (hu : u ∈ UnitarySimilitudeShimura.Neg (NegInverseTranspose j.out)) : E.Rep (mkT j.out u hu) (E.π hy j u) := by
  have : E.Rep (if h : u ∈ UnitarySimilitudeShimura.Neg (NegInverseTranspose j.out) then mkT j.out u h else j.out) (E.π hy j u) :=
    (E.rep_ex hy _).choose_spec
  rwa [dif_pos hu] at this
theorem π_eq (hy : Hy) {j : TripleClasses i} {u hu y} (h : E.Rep (mkT j.out u hu) y) : E.π hy j u = y :=
  (E.rep_iff hy (E.π_rep hy j hu) h).2 ⟨1, 1, EquivalentVia.refl _ _, 1, by simp⟩
def Hol : Prop := ∀ (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
  [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (a : Sp T ⟶ E.Y) (σ₀ : T →ₐ[ℂ] ℂ),
  a ≫ E.f = spm (algebraMap ℂ T) → ∃ (ch : Chart T n σ₀) (j : TripleClasses i) (v : (Fin n → ℂ) → Fin c.D.N → ℂ),
    DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧
    ∀ z ∈ Metric.ball 0 ch.r, ∃ hu, E.Rep (mkT j.out (v z) hu) (spm (ch.σ z).toRingHom ≫ a)
def per (hy : Hy) (hol : E.Hol) : Per E.f c.D.N where
  J := TripleClasses i
  cnt := by
    obtain ⟨A, _, F, hF⟩ := hy.cnt c i (E.lat hy)
    exact Function.Injective.countable (f := fun j : TripleClasses i => F j.out) fun j j' h =>
      Quotient.out_equiv_out.1 (hF _ _ h)
  Q j := NegInverseTranspose j.out
  Γ j := (GG i j.out).map (tr c)
  lor j := lor _
  fix := by rintro j _ ⟨γ, h, rfl⟩; exact tr_fix h
  disc j R := by
    obtain ⟨q, hq⟩ := E.lat hy j.out
    refine ((hy.disc c i j.out q R hq).image fun γ => tr c γ⁻¹).subset ?_
    rintro _ ⟨⟨γ, h, rfl⟩, h2⟩
    exact ⟨γ⁻¹, ⟨inv_mem h, fun a b => h2 b a⟩, by simp⟩
  free := by
    rintro j _ ⟨γ, h, rfl⟩ v hv s hs
    rw [tr_mulVec] at hs
    have : γ = 1 := E.free hy (τ := mkT j.out v hv) h (s := s) (by
      rw [covector_mk, ← Matrix.smul_vecMul, ← hs, Matrix.vecMul_vecMul, psi_inv_mul, Matrix.vecMul_one])
    rw [this, map_one]
  π := E.π hy
  ovr j v hv := (E.π_rep hy j hv).1
  surj x hx := by
    obtain ⟨τ, h⟩ := E.rep_surj hy hx
    obtain ⟨j, u, hu, h1⟩ := E.rep_out hy h
    exact ⟨j, u, hu, E.π_eq hy h1⟩
  eq_iff j j' v hv v' hv' := by
    rw [E.rep_iff hy (E.π_rep hy j hv) (E.π_rep hy j' hv')]
    constructor
    · rintro ⟨γ, r, e, s, hs⟩
      obtain rfl : j = j' := Quotient.out_equiv_out.1 ⟨γ, r, e⟩
      obtain ⟨q, hq⟩ := E.lat hy j.out
      obtain rfl := hy.one c i _ _ q γ r hq e
      rw [covector_mk, covector_mk] at hs
      have h0 : s ≠ 0 := fun h => neg_ne hv (by rw [hs, h, zero_smul])
      refine ⟨rfl, _, ⟨γ, e, rfl⟩, s⁻¹, ?_⟩
      rw [tr_mulVec, hs, Matrix.smul_vecMul, smul_smul, inv_mul_cancel₀ h0, one_smul, Matrix.vecMul_vecMul,
        psi_mul_inv, Matrix.vecMul_one]
    · rintro ⟨rfl, _, ⟨γ, e, rfl⟩, s, hs⟩
      have h0 : s ≠ 0 := fun h => neg_ne hv' (by rw [hs, h, zero_smul])
      refine ⟨γ, 1, e, s⁻¹, ?_⟩
      rw [covector_mk, covector_mk, hs, tr_mulVec, Matrix.smul_vecMul, smul_smul, inv_mul_cancel₀ h0, one_smul,
        Matrix.vecMul_vecMul, psi_inv_mul, Matrix.vecMul_one]
  hol T _ _ _ n _ a σ₀ ha := by
    obtain ⟨ch, j, v, h1, h2⟩ := hol T n a σ₀ ha
    exact ⟨ch, j, v, h1, fun z hz => (h2 z hz).elim fun hu h => ⟨hu, E.π_eq hy h⟩⟩
end PeriodMapSetting
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (CF IsExp mkExp val)
open AbS
variable {c : TwistedCommonSetting} {i : Lev c.D}
section
variable {T : Type} [CommRing T] {g : ℕ} {X : AbS T g} {σ : T →+* ℂ} {Y : AbS ℂ g} {gA : Y.A ⟶ X.A}
end
theorem torsion_sections_eq_of_eq_at_point (hy : Hy) {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z] {T : Type} [CommRing T] [Algebra ℂ T]
    {g : ℕ} {X : AbS T g} {σ : Z → (T →+* ℂ)} (s s' : ∀ z, X.Pt (spm (σ z))) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, m • s z = 0) (h' : ∀ z, m' • s' z = 0) (hs : CF fun z => (s z).1) (hs' : CF fun z => (s' z).1)
    (z₀ : Z) (h0 : (s z₀).1 = (s' z₀).1) (z : Z) : (s z).1 = (s' z).1 :=
  congrArg Subtype.val (hy.tors Z T g X σ s s' (m * m') (Nat.mul_pos hm hm')
    (fun z => by rw [mul_comm, mul_smul, h, smul_zero]) (fun z => by rw [mul_smul, h', smul_zero]) hs hs' z₀
    (Subtype.ext h0) z)
theorem embNsmul (x : AdelicTowerGroup c) (n : ℕ) (y : c.B) : emb c x (n • y) = n • emb c x y := by
  rw [emb, emb, ← map_nsmul, TensorProduct.tmul_smul, mul_smul_comm]
variable {T : Type} [CommRing T]
structure Fib (o : NaiveModuliObject₂ i T) (d : o.X.Lie) (b : Fin c.D.g → d.V) (σ : T →+* ℂ)
    (lam : Fin (2 * c.D.g) → Fin c.D.g → ℂ) (exz : (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A)) : Type 1 where
  o' : NaiveModuliObject₂ i ℂ
  g : o'.X.A ⟶ o.X.A
  bc : o.IsNaiveObjectBaseChange₂ σ o' g
  d' : o'.X.Lie
  b' : Fin c.D.g → d'.V
  tan : IsTangentBaseChange σ d d' g b b'
  ℓ : d'.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)
  hℓ : ∀ j, ℓ (b' j) = Pi.single j 1
  ex : d'.V →+ o'.X.P ℂ
  exp : IsExp o'.X d' ex
  ker : ∀ v, ex v = 0 ↔ ℓ v ∈ Submodule.span ℤ (Set.range lam)
  ind : LinearIndependent ℝ lam
  val : ∀ v, (ex v).1 ≫ g = exz (ℓ v)
theorem exists_period_family_fibres (hy : Hy) [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (o : NaiveModuliObject₂ i T) (d : o.X.Lie)
    (b : Module.Basis (Fin c.D.g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) :
    ∃ (ch : Chart T n σ₀) (exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A))
      (lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ),
      (∀ r, DifferentiableOn ℂ (lam r) (Metric.ball 0 ch.r)) ∧
      (∀ w : Metric.ball (0 : Fin n → ℂ) ch.r → Fin c.D.g → ℂ, Continuous w → CF fun z => exz z.1 (w z)) ∧
      ∀ z ∈ Metric.ball 0 ch.r, Nonempty (Fib o d b (ch.σ z).toRingHom (fun r => lam r z) (exz z)) := by
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := hy.per T n _ o.X d b σ₀
  refine ⟨ch, exz, lam, h1, fun w hw z₀ U h0 => ?_, fun z hz => ?_⟩
  · have hc : Continuous fun z : Metric.ball (0 : Fin n → ℂ) ch.r => (z.1, w z) := continuous_subtype_val.prodMk hw
    have ho := (h2 U 0).1
    have he : ∀ᶠ z in 𝓝 z₀, ⊤ ≤ exz z.1 (w z) ⁻¹ᵁ U :=
      (hc.continuousAt.eventually_mem (ho.mem_nhds ⟨z₀.2, h0⟩)).mono fun z h => h.2
    refine ⟨he, fun φ => ?_⟩
    obtain ⟨F, hF, hv⟩ := (h2 U φ).2
    have := ContinuousAt.comp (f := fun z : Metric.ball (0 : Fin n → ℂ) ch.r => (z.1, w z))
      (hF.continuousOn.continuousAt (ho.mem_nhds ⟨z₀.2, h0⟩)) hc.continuousAt
    refine this.congr (he.mono fun z h => ?_)
    show F (z.1, w z) = val _ U φ
    rw [val, dif_pos h, hv z.1 _ h z.2]
  · obtain ⟨o', g, bc⟩ := (hy.ob _ _ T ℂ (ch.σ z).toRingHom).1 i o
    obtain ⟨⟨d'⟩, -⟩ := lieEx_holds ℂ _ o'.X
    obtain ⟨b', tan⟩ := Om.tan_ex bc.1 d d' b
    obtain ⟨e, ℓ, hU, hL, h4, h5, h6⟩ := h3 z hz o'.X g d' b' bc.1 fun j => tan _ _ _ _ j
    obtain ⟨ex, e1, e2, e3⟩ := mkExp hU hL
    exact ⟨⟨o', g, bc, d', b', tan, ℓ, h4, ex, e1, e3, h5, fun v => by rw [e2, h6]⟩⟩
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (CF LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff P_over fib_ext psh psh_val)
open AbS
variable {c : TwistedCommonSetting} {i : Lev c.D} {T : Type} [CommRing T] [Algebra ℂ T]
theorem exists_isLatticePresentation_family (hy : Hy) [IsNoetherianRing T] {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z] {o : NaiveModuliObject₂ i T}
    {d : o.X.Lie} {b : Fin c.D.g → d.V} {σ : Z → (T →ₐ[ℂ] ℂ)} (hσ : ∀ t, Continuous fun z => σ z t)
    {lam : Z → Fin (2 * c.D.g) → Fin c.D.g → ℂ} (hl : ∀ r, Continuous fun z => lam z r)
    {exz : Z → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A)} (hx : ∀ w : Z → Fin c.D.g → ℂ, Continuous w → CF fun z => exz z (w z))
    (F : ∀ z, Fib o d b (σ z).toRingHom (lam z) (exz z)) (z₀ : Z) {β x J₀ q}
    (h : Pr0 (ob (F z₀).o') (F z₀).d' (F z₀).ex β x J₀ q) :
    ∃ cf : c.B →+ (Fin (2 * c.D.g) → ℝ), ∀ z, ∃ J, Pr0 (ob (F z).o') (F z).d' (F z).ex β x J q ∧
      ∀ y, (F z).ℓ (J y) = LL (lam z) (cf y) := by
  let L₀ := LinearEquiv.ofBijective _ (LL_bijective_of_linearIndependent (F z₀).ind)
  let cf : c.B →+ (Fin (2 * c.D.g) → ℝ) :=
    L₀.symm.toLinearMap.toAddMonoidHom.comp ((F z₀).ℓ.toLinearMap.toAddMonoidHom.comp J₀)
  let J : ∀ z, c.B →+ (F z).d'.V := fun z =>
    (F z).ℓ.symm.toLinearMap.toAddMonoidHom.comp ((LL (lam z)).toAddMonoidHom.comp cf)
  have hJ : ∀ z y, (F z).ℓ (J z y) = LL (lam z) (cf y) := fun z y => (F z).ℓ.apply_symm_apply _
  have h0 : ∀ y, J z₀ y = J₀ y := fun y => (F z₀).ℓ.injective ((hJ z₀ y).trans (L₀.apply_symm_apply _))
  have hk : ∀ z y, (F z).ex (J z y) = 0 ↔ emb c x y ∈ c.D.Λ := fun z y => by
    rw [← h.ker, ← h0, (F z).ker, (F z₀).ker, hJ, hJ, linearCombination_mem_span_iff (F z).ind, linearCombination_mem_span_iff (F z₀).ind]
  have ht : ∀ z {n : ℕ} {y}, n • emb c x y ∈ c.D.Λ → n • (F z).ex (J z y) = 0 := fun z n y hn => by
    rw [← map_nsmul, ← map_nsmul, hk, embNsmul]; exact hn
  have hc : ∀ y, CF fun z => ((F z).ex (J z y)).1 ≫ (F z).g := fun y => by
    simp only [Fib.val, hJ]
    refine hx _ ?_
    simp only [Fintype.linearCombination_apply]
    exact continuous_finsetSum _ fun r _ => (hl r).const_smul (cf y r)
  have hc' : ∀ y, CF fun z => (psh (F z).bc.1 ((F z).ex (J z y))).1 := fun y => by
    simp only [psh_val]; exact hc y
  have hsec : ∀ (P : o.X.Pt (𝟙 _)) (n : ℕ) y, 0 < n → n • P = 0 →
      ((F z₀).ex (J z₀ y)).1 ≫ (F z₀).g = spm (σ z₀).toRingHom ≫ P.1 →
      ∀ z, ((F z).ex (J z y)).1 ≫ (F z).g = spm (σ z).toRingHom ≫ P.1 := fun P n y hn hP e z => by
    obtain ⟨m, hm, hm'⟩ := c.D.tors (emb c x y)
    have := torsion_sections_eq_of_eq_at_point hy (fun z => psh (F z).bc.1 ((F z).ex (J z y)))
      (fun z => Pt.res o.X (spm (σ z).toRingHom) (Category.comp_id _) P) hm hn
      (fun z => by rw [← map_nsmul, ht z hm', map_zero]) (fun z => by rw [← map_nsmul, hP, map_zero]) (hc' y)
      ((hy.cf Z).1 _ _ P.1 _ ((hy.cf Z).2 T (fun z => (σ z).toRingHom) hσ)) z₀ ((psh_val _ _).trans e) z
    exact (psh_val _ _).symm.trans this
  refine ⟨cf, fun z => ⟨J z, ⟨(F z).exp, h.lat, fun y y' e => ?_, hk z, fun v hv => ?_, fun a y => ?_,
    fun j y e => ?_, fun s y e => ?_, fun m y y' hm e e' => ?_⟩, hJ z⟩⟩
  · have e1 := congrArg (F z).ℓ e
    rw [hJ, hJ] at e1
    refine h.inj ?_
    rw [← h0, ← h0]
    exact (F z₀).ℓ.injective (by rw [hJ, hJ, (LL_bijective_of_linearIndependent (F z).ind).1 e1])
  · obtain ⟨t, ht⟩ := (LL_bijective_of_linearIndependent (F z).ind).2 ((F z).ℓ v)
    rw [(F z).ker, ← ht, linearCombination_mem_span_iff (F z).ind, ← linearCombination_mem_span_iff (F z₀).ind] at hv
    obtain ⟨y, hy'⟩ := h.onto ((F z₀).ℓ.symm (LL (lam z₀) t)) (by
      rw [(F z₀).ker, LinearEquiv.apply_symm_apply]; exact hv)
    refine ⟨y, (F z).ℓ.injective ?_⟩
    rw [hJ, ← ht]
    congr 1
    apply (LL_bijective_of_linearIndependent (F z₀).ind).1
    rw [← hJ, h0, hy', LinearEquiv.apply_symm_apply]
  · obtain ⟨m, hm, hm'⟩ := c.D.tors (emb c x y)
    obtain ⟨n, hn, hn'⟩ := c.D.tors (emb c x (y * (c.b.eO a).unop))
    have hv : ∀ z (p : (F z).o'.X.P ℂ), (orderActionOnPoints (F z).o'.ι a p).1 ≫ (F z).g = (p.1 ≫ (F z).g) ≫ Hom.m (End.h (o.ι a)) :=
      fun z p => by rw [Hom.app_val, Category.assoc, (F z).bc.2.1, Category.assoc]
    have := torsion_sections_eq_of_eq_at_point hy (fun z => psh (F z).bc.1 ((F z).ex (J z (y * (c.b.eO a).unop))))
      (fun z => psh (F z).bc.1 (orderActionOnPoints (F z).o'.ι a ((F z).ex (J z y)))) hn hm
      (fun z => by rw [← map_nsmul, ht z hn', map_zero])
      (fun z => by rw [← map_nsmul, ← map_nsmul, ht z hm', map_zero, map_zero]) (hc' _)
      (by simp only [psh_val, hv]; exact (hy.cf Z).1 _ _ _ _ (hc y)) z₀ (by rw [h0, h0, h.lin]) z
    rw [psh_val, psh_val] at this
    exact Subtype.ext (fib_ext (F z).bc.1 (P_over _) (P_over _) this)
  · have := hsec (o.u.P j) i.n y (by have := i.hn; omega) (o.u.P_torsion j)
      (by rw [h0, h.P j y e]; exact (F z₀).bc.2.2.2.1 j) z
    exact fib_ext (F z).bc.1 (P_over _) ((F z).o'.u.P j).2 (this.trans ((F z).bc.2.2.2.1 j).symm)
  · have := hsec (o.Q s) i.m y i.hm (o.Q_tors s) (by rw [h0, h.Q s y e]; exact (F z₀).bc.2.2.2.2 s) z
    exact fib_ext (F z).bc.1 (P_over _) ((F z).o'.Q s).2 (this.trans ((F z).bc.2.2.2.2 s).symm)
  · exact hy.weil Z T _ o.X o.u.pol σ (fun z => (F z).o'.X) (fun z => (F z).g) (fun z => (F z).o'.u.pol)
      (fun z => (F z).ex (J z y)) (fun z => (F z).ex (J z y')) m hm o.u.pol_isInvertible (fun z => (F z).bc.1)
      (fun z => (F z).bc.2.2.1) (fun z => ht z e) (fun z => ht z e') (hc y) (hc y') z₀ _
      (by rw [h0, h0]; exact h.weil m y y' hm e e') z
structure At (E : PeriodMapSetting c i) (o : NaiveModuliObject₂ i T) (d : o.X.Lie) (b : Fin c.D.g → d.V) (σ : T →+* ℂ) (j : TripleClasses i)
    (w : c.B → Fin c.D.g → ℂ) (u : Fin c.D.N → ℂ) : Type 1 where
  o' : NaiveModuliObject₂ i ℂ
  g : o'.X.A ⟶ o.X.A
  bc : o.IsNaiveObjectBaseChange₂ σ o' g
  d' : o'.X.Lie
  b' : Fin c.D.g → d'.V
  tan : IsTangentBaseChange σ d d' g b b'
  ℓ : d'.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)
  hℓ : ∀ j, ℓ (b' j) = Pi.single j 1
  ex : d'.V →+ o'.X.P ℂ
  hu : u ∈ UnitarySimilitudeShimura.Neg (NegInverseTranspose j.out)
  J : c.B →+ d'.V
  q : ℚ
  κ : (Fin c.D.N → ℂ) →ₗ[ℂ] d'.V
  pr : IsTriplePresentation (ob o') d' ex (mkT j.out u hu) J q κ
  hJ : ∀ y, ℓ (J y) = w y
theorem PeriodMapSetting.pt_fib (E : PeriodMapSetting c i) {y : Sp T ⟶ E.Y} (h : y ≫ E.f = spm (algebraMap ℂ T)) {o : NaiveModuliObject₂ i T} {s : E.R →+* T}
    (ho : y ≫ E.a ≫ E.S.c = E.S.pt s o) (σ : T →ₐ[ℂ] ℂ) {o' g} (bc : o.IsNaiveObjectBaseChange₂ σ.toRingHom o' g) :
    (spm σ.toRingHom ≫ y) ≫ E.f = 𝟙 _ ∧ (spm σ.toRingHom ≫ y) ≫ E.a ≫ E.S.c = E.S.pt E.ρ o' := by
  have h1 : (spm σ.toRingHom ≫ y) ≫ E.f = 𝟙 _ := by
    rw [Category.assoc, h, ← specMap_comp₂₈, ← specMap_id₁₀]; congr 1; ext x; simp
  have h2 := E.S.pt_bc s _ o o' g bc
  have h3 : σ.toRingHom.comp s = E.ρ := by
    apply SpecialisationMapLemmas.eq_of_specMap_eq₃
    rw [← E.S.pt_over _ o', h2, ← ho, ← Category.id_comp (spm E.ρ), ← h1]
    simp only [Category.assoc, ← E.pb.w]
  rw [h3] at h2
  exact ⟨h1, by rw [h2, Category.assoc, ho]⟩
theorem fam (hy : Hy) (E : PeriodMapSetting c i) [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] {y : Sp T ⟶ E.Y} (h : y ≫ E.f = spm (algebraMap ℂ T))
    {o : NaiveModuliObject₂ i T} {s : E.R →+* T} (ho : y ≫ E.a ≫ E.S.c = E.S.pt s o) (d : o.X.Lie)
    (b : Module.Basis (Fin c.D.g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) :
    ∃ (ch : Chart T n σ₀) (j : TripleClasses i) (w : (Fin n → ℂ) → c.B → Fin c.D.g → ℂ) (u : (Fin n → ℂ) → Fin c.D.N → ℂ),
      (∀ t, DifferentiableOn ℂ (fun z => w z t) (Metric.ball 0 ch.r)) ∧
      ∀ z ∈ Metric.ball 0 ch.r, Nonempty (At E o d b (ch.σ z).toRingHom j (w z) (u z)) := by
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℂ T
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := exists_period_family_fibres hy n o d b σ₀
  let Z := Metric.ball (0 : Fin n → ℂ) ch.r
  have : PreconnectedSpace Z := Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  let F := fun z : Z => (h3 z.1 z.2).some
  have hp : ∀ z : Z, ∃ (j : TripleClasses i) (u hu J q κ : _), IsTriplePresentation (ob (F z).o') (F z).d' (F z).ex (mkT j.out u hu) J q κ :=
    fun z => by
      obtain ⟨e1, e2⟩ := E.pt_fib h ho (ch.σ z) (F z).bc
      obtain ⟨τ, hτ⟩ := E.rep_of hy e1 e2
      obtain ⟨j, u, hu, h4⟩ := E.rep_out hy hτ
      exact ⟨j, u, hu, E.exists_isTriplePresentation_of_rep hy h4 e2 _ (F z).exp⟩
  obtain ⟨j, u₀, hu₀, J₀, q, κ₀, h0⟩ := hp ⟨0, Metric.mem_ball_self ch.pos⟩
  obtain ⟨cf, hcf⟩ := exists_isLatticePresentation_family hy (σ := fun z : Z => ch.σ z) (lam := fun z r => lam r z.1) (exz := fun z => exz z.1)
    (fun t => (ch.hol t).continuousOn.domRestrict) (fun r => (h1 r).continuousOn.domRestrict) h2 F _ h0.toPr0
  have h5 : ∀ z : Fin n → ℂ, ∃ u, z ∈ Z →
      Nonempty (At E o d b (ch.σ z).toRingHom j (fun t => LL (fun r => lam r z) (cf t)) u) := fun z => by
    by_cases hz : z ∈ Z
    · obtain ⟨J, h6, h7⟩ := hcf ⟨z, hz⟩
      obtain ⟨j', u', hu', J', q', κ', h8⟩ := hp ⟨z, hz⟩
      obtain ⟨u, hu, h9⟩ := Pr0.ext (τ := j.out) hy h6 h8
      let G := F ⟨z, hz⟩
      exact ⟨u, fun _ => ⟨⟨G.o', G.g, G.bc, G.d', G.b', G.tan, G.ℓ, G.hℓ, G.ex, hu, J, q, κ', h9, h7⟩⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose u hu using h5
  refine ⟨ch, j, _, u, fun t => ?_, hu⟩
  simp only [Fintype.linearCombination_apply]
  exact DifferentiableOn.fun_sum fun r _ => (h1 r).const_smul (cf t r)
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (neg_ne vecMul_rows)
open AbS
variable {c : TwistedCommonSetting} {i : Lev c.D} {T : Type} [CommRing T] [Algebra ℂ T]
theorem chart_ex (hy : Hy) [Algebra.FiniteType ℂ T] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T]
    {g : ℕ} (X : AbS ℂ g) (σ₀ : T →ₐ[ℂ] ℂ) : Nonempty (Chart T n σ₀) := by
  obtain ⟨⟨d⟩, hd⟩ := lieEx_holds ℂ _ X
  obtain ⟨X', gA, hb⟩ := bcEx_holds ℂ T (algebraMap ℂ T) g X
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds T _ X'
  obtain ⟨e, -⟩ := Om.tan_e hb d d'
  have h1 : Module.finrank ℂ d.V = g := by
    have := hd d ⟨⊥, Ideal.isPrime_bot⟩
    rwa [Module.rankAtStalk_eq_finrank_of_free] at this
  obtain ⟨ch, -⟩ := hy.per T n g X' d' ((Algebra.TensorProduct.basis T (Module.finBasisOfFinrankEq ℂ d.V h1)).map e) σ₀
  exact ⟨ch⟩
def HasHolomorphicLift (E : PeriodMapSetting c i) (Φ : TripleClasses i → (Fin c.D.N → ℂ) → (Sp ℂ ⟶ E.Y) → Prop) (n : ℕ) (y : Sp T ⟶ E.Y) (σ₀ : T →ₐ[ℂ] ℂ) :
    Prop := ∃ (ch : Chart T n σ₀) (j : TripleClasses i) (v : (Fin n → ℂ) → Fin c.D.N → ℂ),
  DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧ ∀ z ∈ Metric.ball 0 ch.r, Φ j (v z) (spm (ch.σ z).toRingHom ≫ y)
theorem loc (hy : Hy) (E : PeriodMapSetting c i) (Φ) [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] {y : Sp T ⟶ E.Y} (h : y ≫ E.f = spm (algebraMap ℂ T))
    (σ₀ : T →ₐ[ℂ] ℂ)
    (H : ∀ (T' : Type) [CommRing T'] [Algebra ℂ T'] [Algebra.FiniteType ℂ T']
      [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T'] (φ : T →+* T') (o : NaiveModuliObject₂ i T') (s : E.R →+* T')
      (d : o.X.Lie) (_ : Module.Basis (Fin c.D.g) T' d.V) (σ : T' →ₐ[ℂ] ℂ),
      (spm φ ≫ y) ≫ E.f = spm (algebraMap ℂ T') → (spm φ ≫ y) ≫ E.a ≫ E.S.c = E.S.pt s o →
      HasHolomorphicLift E Φ n (spm φ ≫ y) σ) : HasHolomorphicLift E Φ n y σ₀ := by
  obtain ⟨o, ho⟩ := E.S.pt_surj ((algebraMap ℂ T).comp E.ρ) (y ≫ E.a ≫ E.S.c) (by
    rw [Category.assoc, Category.assoc, E.pb.w, ← Category.assoc, h, specMap_comp₂₈])
  obtain ⟨⟨d⟩, hd⟩ := lieEx_holds T _ o.X
  obtain ⟨f, hf, ⟨b⟩⟩ := hy.fl T d.V _ σ₀.toRingHom (hd d)
  let T' := Localization.Away f
  have i0 := Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := T') f
  have i1 : Algebra.IsStandardSmoothOfRelativeDimension n ℂ T' := by
    have := Algebra.IsStandardSmoothOfRelativeDimension.trans n 0 ℂ T T'
    rwa [zero_add] at this
  have i2 := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := ℂ) (S := T')
  let σ' : T' →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom f (f := σ₀) (Ne.isUnit hf)
  have hσ : ∀ t, σ' (algebraMap T T' t) = σ₀ t := fun t => IsLocalization.Away.lift_eq f (Ne.isUnit hf) t
  obtain ⟨o', g, bc⟩ := (hy.ob _ _ T T' (algebraMap T T')).1 i o
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds T' _ o'.X
  obtain ⟨e, -⟩ := Om.tan_e bc.1 d d'
  obtain ⟨ch', j, v, h1, h2⟩ := H T' (algebraMap T T') o' _ d' (b.map e) σ'
    (by rw [Category.assoc, h, ← specMap_comp₂₈, ← IsScalarTower.algebraMap_eq])
    (by rw [E.S.pt_bc _ _ o o' g bc, ho, Category.assoc])
  obtain ⟨X₀, -⟩ := bcEx_holds T ℂ σ₀.toRingHom _ o.X
  obtain ⟨ch₀⟩ := chart_ex hy n X₀ σ₀
  obtain ⟨ch, w, h3, h4⟩ := hy.cl T T' f n σ₀ σ' hσ ch₀ ch'
  refine ⟨ch, j, v ∘ w, h1.comp h3 fun z hz => (h4 z hz).1, fun z hz => ?_⟩
  have e1 : (ch.σ z).toRingHom = (ch'.σ (w z)).toRingHom.comp (algebraMap T T') :=
    RingHom.ext fun t => ((h4 z hz).2 t).symm
  rw [e1, specMap_comp₂₈, Category.assoc]
  exact h2 _ (h4 z hz).1
theorem hol (hy : Hy) (E : PeriodMapSetting c i) : E.Hol := by
  intro T _ _ _ n _ y σ₀ h
  refine loc hy E (fun j u p => ∃ hu, E.Rep (mkT j.out u hu) p) n h σ₀ ?_
  intro T' _ _ _ _ φ o s d b σ h ho
  obtain ⟨ch, j, w, u, h1, h2⟩ := fam hy E n h ho d b σ
  have h0 := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) ch.pos
  let A := fun z hz => (h2 z hz).some
  let M : (Fin n → ℂ) → Matrix (Fin c.D.N) (Fin c.D.g) ℂ := fun z => if hz : z ∈ Metric.ball 0 ch.r then
    Matrix.of fun m l => ((A z hz).ℓ.toLinearMap ∘ₗ (A z hz).κ) (Pi.single m 1) l else 0
  have hM : ∀ z hz t, t ᵥ* M z = (A z hz).ℓ ((A z hz).κ t) := fun z hz t => by
    simp only [M, dif_pos hz]; exact vecMul_rows _ t
  obtain ⟨r, sc, hr, hr', h3, h4, -⟩ := hy.nrm n _ _ _ ch.r u M ch.pos (hy.span c) (neg_ne (A 0 h0).hu)
    (fun e => by
      have := hM 0 h0 1
      rw [e, Matrix.vecMul_zero, eq_comm, LinearEquiv.map_eq_zero_iff, map_eq_zero_iff _ (A 0 h0).pr.injectivePresentation₂] at this
      exact one_ne_zero this) (by
      rintro _ ⟨t, rfl⟩
      refine ((h1 (t * aB c)).sub ((h1 t).const_smul (aC' c))).congr fun z hz => ?_
      have := (A z hz).pr.kap t
      rw [covector_mk] at this
      rw [hM z hz, ← this, map_sub, map_smul, (A z hz).hJ, (A z hz).hJ]; rfl)
  obtain ⟨ch₁, e1, e2⟩ := hy.shrink₃ _ n σ ch r hr hr'
  refine ⟨ch₁, j, _, e1 ▸ h4, fun z hz => ?_⟩
  rw [e1] at hz
  have hz' := Metric.ball_subset_ball hr' hz
  obtain ⟨p1, p2⟩ := E.pt_fib h ho (ch.σ z) (A z hz').bc
  rw [e2]
  exact ⟨_, E.rep_of_isTriplePresentation hy p1 p2 ((A z hz').pr.smul (h3 z hz))⟩
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (D_tan det_ne)
open AbS
variable {c : TwistedCommonSetting} {i : Lev c.D} {T T' : Type} [CommRing T] [CommRing T']
theorem baseChange_of_levelBaseChange₂ {φ : T →+* ℂ} {u : NaiveModuliObject₂ i T} {o : NaiveModuliObject₂ i ℂ} {g} (h : Md.NaiveObjectLocalBaseChange φ u o g) : u.IsNaiveObjectBaseChange₂ φ o g :=
  ⟨h.b.bc, h.ι, (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1
    ((Cl.locIso_iff o.u.f (Cl.invertible_pullback _ u.u.pol_isInvertible) o.u.pol_isInvertible).2 h.b.li), h.b.P, h.Q⟩
theorem exists_iso_of_baseChange_id {o o' : NaiveModuliObject₂ i ℂ} {G} (h : Md.NaiveObjectLocalBaseChange (RingHom.id ℂ) o o' G) :
    ∃ θ : Hom o'.X o.X, Hom.m θ = G ∧ AbelianVarietyWithLevel.Iso (ob o') (ob o) θ := by
  obtain ⟨h0, w, hh⟩ := Md.isBaseChange_id_iff.1 h.b.bc
  exact ⟨⟨⟨G, w⟩, hh⟩, rfl, h0, fun b => Hom.ext' (h.ι b),
    (Cl.locIso_iff o'.u.f (Cl.invertible_pullback _ o.u.pol_isInvertible) o'.u.pol_isInvertible).2 h.b.li,
    fun j => (h.b.P j).trans (by rw [specMap_id₁₀]; exact Category.id_comp _),
    fun j => (h.Q j).trans (by rw [specMap_id₁₀]; exact Category.id_comp _)⟩
theorem kap_mem (hy : Hy) {O : AbelianVarietyWithLevel c i} {d ex τ J q κ} (h : IsTriplePresentation O d ex τ J q κ) {Da}
    (hD : Lie.IsDifferentialOf d d (End.h (O.ι c.D.a)) Da) (t) : κ t ∈ LinearMap.ker (Da - aC c • (1 : Module.End ℂ d.V)) := by
  obtain ⟨Dv, hDv⟩ := Obj.diffHom lieD_holds d O.ι
  have e0 : Dv c.D.a = Da := (lieD_holds ℂ _ _ _ _ d d _).unique (hDv _) hD
  have hq := Obj.quad c.D Dv (sC c.k c.I.φ)
  rw [e0, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hq
  have h1 : ∀ Y, κ (uu τ ᵥ* Y) ∈ LinearMap.ker (Da - aC c • (1 : Module.End ℂ d.V)) := fun Y => by
    have hY : Y ∈ Submodule.span ℂ (Set.range c.I.ψ) := hy.span c ▸ Submodule.mem_top
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨y, rfl⟩ := hY
      rw [← h.kap, h.toPr0.da hy hD]
      exact LinearMap.congr_fun hq (J y)
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.vecMul_add, map_add]; exact add_mem ha hb
    | smul s a _ ha => rw [Matrix.vecMul_smul, map_smul]; exact Submodule.smul_mem _ _ ha
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (covector_ne_zero τ)
  have ha' : uu τ a ≠ 0 := ha
  have e : t = uu τ ᵥ* Matrix.of fun a' b => if a' = a then (uu τ a)⁻¹ * t b else 0 := by
    ext b; simp [Matrix.vecMul, dotProduct, ha']
  rw [e]; exact h1 _
variable {E : PeriodMapSetting c i} {ω : Coc E.S.X} (W : HodgeBundleData E.S ω)
theorem str_eq {a : ω.I} {φ : Γ(E.S.X, ω.U a) →+* T} {x : Sp T ⟶ E.S.X} (hx : spm φ ≫ (ω.aff a).fromSpec = x)
    {s : E.R →+* T} (hs : x ≫ E.S.f = spm s) : φ.comp (W.str a) = s := by
  apply SpecialisationMapLemmas.eq_of_specMap_eq₃
  rw [specMap_comp₂₈, ← E.S.pt_over _ (W.u a), ← W.hu, ← hs, ← hx]; simp only [Category.assoc]
theorem comp_eq_pt_of_baseChange (hy : Hy) {a : ω.I} {φ : Γ(E.S.X, ω.U a) →+* T} {x : Sp T ⟶ E.S.X}
    (hx : spm φ ≫ (ω.aff a).fromSpec = x) {s : E.R →+* T} (hs : x ≫ E.S.f = spm s) {o g}
    (h : Md.NaiveObjectLocalBaseChange φ (W.u a) o g) : x ≫ E.S.c = E.S.pt s o := by
  rw [← str_eq W hx hs, Om.moduliPoint_comp_of_localBaseChange hy.ob E.S.toMod _ h, ← W.hu, ← hx, Category.assoc]
theorem exists_baseChange_of_comp_eq_pt (hy : Hy) {a : ω.I} {φ : Γ(E.S.X, ω.U a) →+* T} {x : Sp T ⟶ E.S.X}
    (hx : spm φ ≫ (ω.aff a).fromSpec = x) {s : E.R →+* T} {o} (h : x ≫ E.S.c = E.S.pt s o) :
    ∃ g, Md.NaiveObjectLocalBaseChange φ (W.u a) o g := by
  have hs : x ≫ E.S.f = spm s := by rw [← Category.assoc, h, E.S.pt_over]
  obtain ⟨o₁, g₁, h₁⟩ := (hy.ob _ _ _ T φ).1 i (W.u a)
  obtain ⟨θ, hθ⟩ := Md.NaiveObjectLocalBaseChange.iso_iff.1 ((E.S.pt_iff _ _ _).1 (h.symm.trans (comp_eq_pt_of_baseChange W hy hx hs (Om.moduli_localBaseChange_of_baseChange h₁))))
  exact ⟨_, (Om.moduli_localBaseChange_of_baseChange h₁).comp hθ (RingHom.id_comp _)⟩
theorem fr_at {a : ω.I} {φ : Γ(E.S.X, ω.U a) →+* T} {o g} (h : Md.NaiveObjectLocalBaseChange φ (W.u a) o g) {d : o.X.Lie} {f'}
    (ht : IsTangentBaseChange φ (W.d a) d g (W.f a) f') {Da} (hD : Lie.IsDifferentialOf d d (End.h (o.ι c.D.a)) Da) :
    Om.Fr f' Da ((φ.comp (W.str a)) (E.s₀ (c.D.τ c.D.a))) :=
  Om.isEigenspaceFrame_baseChange h.b.bc h.ι (W.hD a) hD ((W.str a).comp E.s₀) (E.ok.2.2.map (W.str a)) ⟨W.ind a, W.spn a⟩ ht
def HasFrameDeterminant (a : ω.I) (φ : Γ(E.S.X, ω.U a) →+* ℂ) (j : TripleClasses i) (u : Fin c.D.N → ℂ) (t : ℂ) : Prop :=
  ∃ (hu : u ∈ UnitarySimilitudeShimura.Neg (NegInverseTranspose j.out)) (o : NaiveModuliObject₂ i ℂ) (g : _) (d : o.X.Lie) (f' ex J q κ : _)
    (M : Matrix (Fin c.D.N) (Fin c.D.N) ℂ), Md.NaiveObjectLocalBaseChange φ (W.u a) o g ∧ IsTangentBaseChange φ (W.d a) d g (W.f a) f' ∧
    IsTriplePresentation (ob o) d ex (mkT j.out u hu) J q κ ∧ (∀ m, κ (Pi.single m 1) = ∑ l, M m l • f' l) ∧ M.det = t
variable {W} {a : ω.I} {φ : Γ(E.S.X, ω.U a) →+* ℂ} {j : TripleClasses i} {u : Fin c.D.N → ℂ} {t t' : ℂ}
theorem HasFrameDeterminant.ne (h : HasFrameDeterminant W a φ j u t) : t ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, M, -, -, h1, h2, rfl⟩ := h
  exact det_ne h1.injectivePresentation₂ h2
theorem HasFrameDeterminant.smul (h : HasFrameDeterminant W a φ j u t) {s : ℂ} (hs : s ≠ 0) : HasFrameDeterminant W a φ j (s • u) ((s ^ c.D.N)⁻¹ * t) := by
  obtain ⟨hu, o, g, d, f', ex, J, q, κ, M, h0, h1, h2, h3, rfl⟩ := h
  refine ⟨_, o, g, d, f', ex, J, q, _, s⁻¹ • M, h0, h1, h2.smul hs, fun m => ?_, by simp⟩
  simp [h3, Finset.smul_sum, smul_smul]
theorem HasFrameDeterminant.uniq (hy : Hy) (h : HasFrameDeterminant W a φ j u t) (h' : HasFrameDeterminant W a φ j u t') : t = t' := by
  obtain ⟨hu, o, g, d, f, ex, J, q, κ, M, h0, h1, h2, h3, rfl⟩ := h
  obtain ⟨_, o', g', d', f', ex', J', q', κ', M', h0', h1', h2', h3', rfl⟩ := h'
  obtain ⟨G, rfl, hG⟩ := Om.moduli_localBaseChange_cancel h0 h0' (RingHom.id_comp _)
  obtain ⟨θ, rfl, hθ⟩ := exists_iso_of_baseChange_id hG
  obtain ⟨D, hD, -⟩ := lieD_holds ℂ _ _ _ _ d' d θ
  have h4 := Om.tan_cancel h0.b.bc hG.b.bc h1 h1'
  have h5 : ∀ l, D (f' l) = f l := fun l => D_tan hD (Om.tangentBaseChange_iff_forall.1 h4 l)
  have h6 := E.uniq hy h2 (hy.pi c i (ob o') (ob o) θ d' d ex' ex D _ J' q' κ' hθ hD h2.exp h2')
  obtain ⟨Da, hDa, -⟩ := lieD_holds ℂ _ _ _ _ d d (End.h (o.ι c.D.a))
  have hi := (fr_at W h0 h1 hDa).1
  congr 1
  ext m l
  refine Fintype.linearIndependent_iffₛ.1 hi (M m) (M' m) ?_ l
  rw [← h3, ← h6, LinearMap.comp_apply, h3']
  simp [h5]
theorem HasFrameDeterminant.inv (hy : Hy) (h : HasFrameDeterminant W a φ j u t) {γ} (hγ : γ ∈ GG i j.out) :
    HasFrameDeterminant W a φ j (u ᵥ* c.I.ψ (γ⁻¹ : c.Bˣ)) t := by
  obtain ⟨hu, o, g, d, f', ex, J, q, κ, M, h0, h1, h2, h3, h4⟩ := h
  have e : EquivalentVia i j.out.β j.out.x j.out.β j.out.x γ⁻¹ 1 := inv_mem hγ
  have hu' := neg_rel i (τ := j.out) (τ' := mkT j.out u hu) e
  rw [covector_mk] at hu'
  exact ⟨hu', o, g, d, f', ex, _, _, κ, M, h0, h1, h2.hom hy (τ := mkT j.out _ hu') e (by rw [covector_mk, covector_mk]), h3, h4⟩
theorem over_rho {y : Sp ℂ ⟶ E.Y} (h : y ≫ E.f = 𝟙 _) : (y ≫ E.a) ≫ E.S.f = spm E.ρ := by
  rw [Category.assoc, E.pb.w, ← Category.assoc, h, Category.id_comp]
theorem HasFrameDeterminant.rep (hy : Hy) (h : HasFrameDeterminant W a φ j u t) {y : Sp ℂ ⟶ E.Y} (h0 : y ≫ E.f = 𝟙 _)
    (hx : spm φ ≫ (ω.aff a).fromSpec = y ≫ E.a) : E.π hy j u = y := by
  obtain ⟨hu, o, g, d, f', ex, J, q, κ, M, h1, -, h2, -⟩ := h
  exact E.π_eq hy (E.rep_of_isTriplePresentation hy h0 ((Category.assoc _ _ _).symm.trans (comp_eq_pt_of_baseChange W hy hx (over_rho h0) h1)) h2)
theorem exists_frameMatrix_of_isTriplePresentation (hy : Hy) {y : Sp ℂ ⟶ E.Y} (h0 : y ≫ E.f = 𝟙 _) (hx : spm φ ≫ (ω.aff a).fromSpec = y ≫ E.a)
    {o g} (h : Md.NaiveObjectLocalBaseChange φ (W.u a) o g) {d : o.X.Lie} {f'} (ht : IsTangentBaseChange φ (W.d a) d g (W.f a) f') {τ ex J q κ}
    (hp : IsTriplePresentation (ob o) d ex τ J q κ) :
    ∃ M : Matrix (Fin c.D.N) (Fin c.D.N) ℂ, ∀ m, κ (Pi.single m 1) = ∑ l, M m l • f' l := by
  obtain ⟨Da, hDa, -⟩ := lieD_holds ℂ _ _ _ _ d d (End.h (o.ι c.D.a))
  have h1 := (fr_at W h ht hDa).2
  rw [str_eq W hx (over_rho h0), show E.ρ (E.s₀ (c.D.τ c.D.a)) = aC c from RingHom.congr_fun E.hs _] at h1
  choose M hM using fun m => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h1 ▸ kap_mem hy hp hDa (Pi.single m 1))
  exact ⟨M, fun m => (hM m).symm⟩
theorem exists_hasFrameDeterminant (hy : Hy) (hu : u ∈ UnitarySimilitudeShimura.Neg (NegInverseTranspose j.out)) (hx : spm φ ≫ (ω.aff a).fromSpec = E.π hy j u ≫ E.a) :
    ∃ t, HasFrameDeterminant W a φ j u t := by
  obtain ⟨o, g, h₁⟩ := (hy.ob _ _ _ ℂ φ).1 i (W.u a)
  have h := Om.moduli_localBaseChange_of_baseChange h₁
  have hr := E.π_rep hy j hu
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds ℂ _ o.X
  obtain ⟨f', ht⟩ := Om.tan_ex h₁.1 (W.d a) d (W.f a)
  obtain ⟨ex, he⟩ := hy.ec.1 _ _ d
  obtain ⟨J, q, κ, hp⟩ := E.exists_isTriplePresentation_of_rep hy hr
    ((Category.assoc _ _ _).symm.trans (comp_eq_pt_of_baseChange W hy hx (over_rho hr.1) h)) d he
  obtain ⟨M, hM⟩ := exists_frameMatrix_of_isTriplePresentation hy hr.1 hx h ht hp
  exact ⟨_, hu, o, g, d, f', ex, J, q, κ, M, h, ht, hp, hM, rfl⟩
theorem HasFrameDeterminant.chg (hy : Hy) (h : HasFrameDeterminant W a φ j u t) {a' : ω.I} {φ' : Γ(E.S.X, ω.U a') →+* ℂ} {x : Sp ℂ ⟶ E.S.X}
    (hx : spm φ ≫ (ω.aff a).fromSpec = x) (hx' : spm φ' ≫ (ω.aff a').fromSpec = x) (hs : x ≫ E.S.f = spm E.ρ)
    (hU : ⊤ ≤ x ⁻¹ᵁ (ω.U a ⊓ ω.U a')) :
    HasFrameDeterminant W a' φ' j u (t * evalAt _ _ hU (ω.c a a' : Γ(E.S.X, ω.U a ⊓ ω.U a'))) := by
  obtain ⟨hu, o, g, d, f, ex, J, q, κ, M, h0, h1, h2, h3, rfl⟩ := h
  obtain ⟨g', h0'⟩ := exists_baseChange_of_comp_eq_pt W hy hx' (comp_eq_pt_of_baseChange W hy hx hs h0)
  obtain ⟨f', h1'⟩ := Om.tan_ex h0'.b.bc (W.d a') d (W.f a')
  subst hx
  obtain ⟨m, h4, h5⟩ := W.chg a a' ℂ φ φ' o d g g' f f' hU (baseChange_of_levelBaseChange₂ h0) (baseChange_of_levelBaseChange₂ h0') hx'.symm h1 h1'
  refine ⟨hu, o, g', d, f', ex, J, q, κ, M * m, h0', h1', h2, fun k => ?_, by rw [Matrix.det_mul, h5]⟩
  simp only [h3, h4, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (kap_eq neg_ne)
open AbS
variable {c : TwistedCommonSetting} {i : Lev c.D} {E : PeriodMapSetting c i} {ω : Coc E.S.X} (W : HodgeBundleData E.S ω) {T : Type} [CommRing T] [Algebra ℂ T]
theorem at_fr (hy : Hy) {a : ω.I} {φ : Γ(E.S.X, ω.U a) →+* T} {y : Sp T ⟶ E.Y} (h : y ≫ E.f = spm (algebraMap ℂ T))
    (hx : spm φ ≫ (ω.aff a).fromSpec = y ≫ E.a) {o g} (h0 : Md.NaiveObjectLocalBaseChange φ (W.u a) o g) {d : o.X.Lie} {f}
    (hf : IsTangentBaseChange φ (W.d a) d g (W.f a) f) {Da} (hD : Lie.IsDifferentialOf d d (End.h (o.ι c.D.a)) Da) {b : Fin c.D.g → d.V}
    {tt : Fin c.D.g → Fin c.D.N → T}
    (ht : ∀ j, Da (b j) = φ (W.str a (E.s₀ (c.D.τ c.D.a'))) • b j + ∑ l, tt j l • f l)
    (σ : T →ₐ[ℂ] ℂ) {j w u} (A : At E o d b σ.toRingHom j w u) :
    ∃ M : Matrix (Fin c.D.N) (Fin c.D.N) ℂ, HasFrameDeterminant W a (σ.toRingHom.comp φ) j u M.det ∧
      ∀ y l, ((u ᵥ* c.I.ψ y) ᵥ* M) l = ∑ r, w y r * σ (tt r l) := by
  have p1 : (spm σ.toRingHom ≫ y) ≫ E.f = 𝟙 _ := by
    rw [Category.assoc, h, ← specMap_comp₂₈, ← specMap_id₁₀]; congr 1; ext x; simp
  have p2 : spm (σ.toRingHom.comp φ) ≫ (ω.aff a).fromSpec = (spm σ.toRingHom ≫ y) ≫ E.a := by
    rw [specMap_comp₂₈, Category.assoc, hx, Category.assoc]
  have n1 := h0.comp (Om.moduli_localBaseChange_of_baseChange A.bc) rfl
  obtain ⟨f', hf'⟩ := Om.tan_ex A.bc.1 d A.d' f
  have t1 := Om.tan_comp hf hf'
  obtain ⟨M, hM⟩ := exists_frameMatrix_of_isTriplePresentation hy p1 p2 n1 t1 A.pr
  refine ⟨M, ⟨A.hu, A.o', _, A.d', f', A.ex, A.J, A.q, A.κ, M, n1, t1, A.pr, hM, rfl⟩, fun y l => ?_⟩
  obtain ⟨Da', hD', -⟩ := lieD_holds ℂ _ _ _ _ A.d' A.d' (End.h (A.o'.ι c.D.a))
  have hi := (fr_at W n1 t1 hD').1
  have ha : σ (φ (W.str a (E.s₀ (c.D.τ c.D.a')))) = aC' c :=
    (RingHom.congr_fun (str_eq W p2 (over_rho p1)) _).trans (RingHom.congr_fun E.hs _)
  have h1 : ∀ r, Da' (A.b' r) = aC' c • A.b' r + ∑ l, σ (tt r l) • f' l := fun r => by
    have e1 := Om.tan_D (A.bc.2.1 c.D.a) hD hD' (Om.tangentBaseChange_iff_forall.1 A.tan r)
    have e2 : IsTangentBaseChange σ.toRingHom d A.d' A.g (Fin.cons (b r) f : Fin (c.D.N + 1) → _) (Fin.cons (A.b' r) f') :=
      Om.tangentBaseChange_iff_forall.2 (Fin.cases (Om.tangentBaseChange_iff_forall.1 A.tan r) (Om.tangentBaseChange_iff_forall.1 hf'))
    have e3 := Om.tan_lin A.bc.1 e1 e2 (fun _ => Fin.cons (φ (W.str a (E.s₀ (c.D.τ c.D.a')))) (tt r))
      (fun _ => by rw [Fin.sum_univ_succ]; exact ht r) ()
    rw [Fin.sum_univ_succ] at e3
    rw [← ha]; exact e3
  have h2 : A.J y = ∑ r, w y r • A.b' r := A.ℓ.injective (by
    rw [A.hJ, map_sum]; ext s; simp [A.hℓ, Pi.single_apply])
  have h3 := A.pr.kap y
  rw [covector_mk, kap_eq hM, A.pr.toPr0.da hy hD', h2] at h3
  refine Fintype.linearIndependent_iffₛ.1 hi _ (fun l => ∑ r, w y r * σ (tt r l)) ?_ l
  rw [← h3]
  simp only [map_sum, map_smul, h1, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Finset.sum_smul,
    mul_comm (aC' c), add_sub_cancel_left]
  exact Finset.sum_comm
def Fr (hy : Hy) (a : ω.I) (j : TripleClasses i) (u : Fin c.D.N → ℂ) : Prop :=
  ∃ φ, spm φ ≫ (ω.aff a).fromSpec = E.π hy j u ≫ E.a ∧ HasFrameDeterminant W a φ j u 1
variable {W}
theorem HasFrameDeterminant.mem {a φ j u t} (h : HasFrameDeterminant W a φ j u t) : u ∈ UnitarySimilitudeShimura.Neg (NegInverseTranspose j.out) := h.elim fun hu _ => hu
theorem fr_of (hy : Hy) {a φ j u} (h : HasFrameDeterminant W a φ j u 1) {y : Sp ℂ ⟶ E.Y} (h0 : y ≫ E.f = 𝟙 _)
    (hx : spm φ ≫ (ω.aff a).fromSpec = y ≫ E.a) : Fr W hy a j u ∧ E.π hy j u = y :=
  ⟨⟨φ, by rw [h.rep hy h0 hx, hx], h⟩, h.rep hy h0 hx⟩
theorem fr_hol (hy : Hy) (a : ω.I) [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (y : Sp T ⟶ E.Y) (σ₀ : T →ₐ[ℂ] ℂ)
    (h : y ≫ E.f = spm (algebraMap ℂ T)) (hU : ⊤ ≤ (y ≫ E.a) ⁻¹ᵁ ω.U a) :
    HasHolomorphicLift E (fun j u p => Fr W hy a j u ∧ E.π hy j u = p) n y σ₀ := by
  refine loc hy E _ n h σ₀ ?_
  intro T' _ _ _ _ χ o s d b σ h ho
  have hx : spm (χ.comp (Om.ev _ _ hU)) ≫ (ω.aff a).fromSpec = (spm χ ≫ y) ≫ E.a := by
    rw [specMap_comp₂₈, Category.assoc, Om.ev_spec, Category.assoc]
  generalize χ.comp (Om.ev _ _ hU) = φ at hx
  generalize spm χ ≫ y = y at *
  obtain ⟨g, h0⟩ := exists_baseChange_of_comp_eq_pt W hy hx ((Category.assoc _ _ _).trans ho)
  obtain ⟨f, hf⟩ := Om.tan_ex h0.b.bc (W.d a) d (W.f a)
  obtain ⟨Dv, hDv⟩ := Obj.diffHom lieD_holds d o.ι
  have hq := Obj.quad c.D Dv ((φ.comp (W.str a)).comp E.s₀)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hq
  have h1 := (fr_at W h0 hf (hDv c.D.a)).2
  have hm : ∀ r, Dv c.D.a (b r) - φ (W.str a (E.s₀ (c.D.τ c.D.a'))) • b r ∈ Submodule.span T' (Set.range f) :=
    fun r => by rw [h1]; exact LinearMap.congr_fun hq (b r)
  choose tt htt using fun r => (Submodule.mem_span_range_iff_exists_fun T').1 (hm r)
  have ht : ∀ j, Dv c.D.a (b j) = φ (W.str a (E.s₀ (c.D.τ c.D.a'))) • b j + ∑ l, tt j l • f l := fun r => by
    rw [htt]; simp
  obtain ⟨ch, j, w, u, h2, h3⟩ := fam hy E n h ho d b σ
  have hz0 := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) ch.pos
  have h4 : ∀ z, ∃ M : Matrix (Fin c.D.N) (Fin c.D.N) ℂ, z ∈ Metric.ball 0 ch.r →
      HasFrameDeterminant W a ((ch.σ z).toRingHom.comp φ) j (u z) M.det ∧
      ∀ y l, ((u z ᵥ* c.I.ψ y) ᵥ* M) l = ∑ r, w z y r * ch.σ z (tt r l) := fun z => by
    by_cases hz : z ∈ Metric.ball 0 ch.r
    · obtain ⟨M, hM⟩ := at_fr W hy h hx h0 hf (hDv _) ht (ch.σ z) (h3 z hz).some
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose M hM using h4
  obtain ⟨r, sc, hr, hr', h5, h6⟩ := hy.nd n _ _ ch.r u M (NeZero.pos _) ch.pos (hy.span c)
    (neg_ne (hM 0 hz0).1.mem) (hM 0 hz0).1.ne (by
      rintro _ ⟨t, rfl⟩
      refine differentiableOn_pi.2 fun l => DifferentiableOn.congr ?_ fun z hz => (hM z hz).2 t l
      exact DifferentiableOn.fun_sum fun r _ => (differentiableOn_pi.1 (h2 t) r).mul (ch.hol _))
  obtain ⟨ch₁, e1, e2⟩ := hy.shrink₃ _ n σ ch r hr hr'
  refine ⟨ch₁, j, _, e1 ▸ h6, fun z hz => ?_⟩
  rw [e1] at hz
  have hz' := Metric.ball_subset_ball hr' hz
  have h7 := (hM z hz').1.smul (h5 z hz).1
  rw [(h5 z hz).2, inv_mul_cancel₀ (hM z hz').1.ne] at h7
  rw [e2]
  exact fr_of hy h7 (by rw [Category.assoc, h, ← specMap_comp₂₈, ← specMap_id₁₀]; congr 1; ext x; simp)
    (by rw [specMap_comp₂₈, Category.assoc, hx, Category.assoc])
variable (W) in
def taut (hy : Hy) : (E.per hy (hol hy E)).Taut ω E.a where
  Fr := Fr W hy
  mem := by
    rintro a j v ⟨φ, h1, h2⟩
    refine ⟨h2.mem, ?_⟩
    show ⊤ ≤ (E.π hy j v ≫ E.a) ⁻¹ᵁ ω.U a
    rw [← h1, Scheme.Hom.comp_preimage, (ω.aff a).fromSpec_preimage_self]
    exact le_rfl
  ex a j v hv hU := by
    have hx := Om.ev_spec _ (ω.aff a) hU
    obtain ⟨t, ht⟩ := exists_hasFrameDeterminant (W := W) hy hv hx
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos c.D.N)
    have h0 : s ≠ 0 := fun e => ht.ne (by rw [← hs, e, zero_pow (NeZero.ne _)])
    have h1 := ht.smul h0
    rw [hs, inv_mul_cancel₀ ht.ne] at h1
    exact ⟨s, (fr_of hy h1 (E.π_rep hy j hv).1 hx).1⟩
  uniq := by
    rintro a j v s ⟨φ, h1, h2⟩
    have h0 := (E.π_rep hy j h2.mem).1
    constructor
    · rintro ⟨φ', h1', h2'⟩
      have hs : s ≠ 0 := fun e => neg_ne h2'.mem (by rw [e, zero_smul])
      have h3 := h2.smul hs
      rw [h3.rep hy h0 h1, ← h1] at h1'
      rw [Om.ring_ext _ h1'] at h2'
      simpa using h3.uniq hy h2'
    · intro hs
      have h3 := h2.smul (s := s) fun e => by simp [e, NeZero.ne] at hs
      rw [hs, inv_one, one_mul] at h3
      exact (fr_of hy h3 h0 h1).1
  inv := by
    rintro a j v ⟨φ, h1, h2⟩ _ ⟨γ, hγ, rfl⟩
    rw [tr_mulVec]
    exact (fr_of hy (h2.inv hy hγ) (E.π_rep hy j h2.mem).1 h1).1
  chg := by
    rintro a a' j v s h ⟨φ, h1, h2⟩ hs
    have h0 := (E.π_rep hy j h2.mem).1
    have hx := Om.ev_spec _ (ω.aff a') (h.trans ((E.π hy j v ≫ E.a).preimage_mono inf_le_right))
    have h3 := h2.chg hy h1 hx (over_rho h0) h
    have hs' : s ^ c.D.N = evalAt (E.π hy j v ≫ E.a) _ h (ω.c a a' : Γ(E.S.X, ω.U a ⊓ ω.U a')) := hs
    rw [one_mul, ← hs'] at h3
    have h4 : s ^ c.D.N ≠ 0 := h3.ne
    have h5 := h3.smul (s := s) fun e => h4 (by rw [e, zero_pow (NeZero.ne _)])
    rw [inv_mul_cancel₀ h4] at h5
    exact (fr_of hy h5 h0 hx).1
  hol a T _ _ _ n _ y σ₀ h hU := fr_hol hy a n y σ₀ h hU
theorem perEx (hy : Hy) : PerEx := by
  intro c i R _ _ s₀ S ρ Y f a h1 h2 h3 h4
  let E : PeriodMapSetting c i := ⟨R, s₀, S, ρ, Y, f, a, h1, h2, h3, h4⟩
  refine ⟨E.per hy (hol hy E), fun j => (Quotient.out j : c.Tri).β, fun j => (Quotient.out j : c.Tri).x,
    fun j => ⟨rfl, (Quotient.out j : c.Tri).herm⟩, fun j u hu => ?_, fun ω W => ⟨taut (E := E) W hy⟩⟩
  obtain ⟨-, p, o, h⟩ := E.π_rep hy j hu
  exact ⟨mkT _ u hu, p, o, rfl, rfl, covector_mk _ u hu, h⟩
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (W_tr app_inj exp_app exp_zero)
open AbS Cl
variable {g g' : ℕ} {X : AbS ℂ g} {Y : AbS ℂ g'}
variable {c : TwistedCommonSetting}
def invMulAddHom (x : AdelicTowerGroup c) : c.B →+ c.D.V :=
  AddMonoidHom.mk' (emb c x) fun a b => by simp [emb, TensorProduct.tmul_add, mul_add]
theorem emb_nsmul (x : AdelicTowerGroup c) (m : ℕ) (y : c.B) : emb c x (m • y) = m • emb c x y := map_nsmul (invMulAddHom x) m y
theorem presentationIsomorphism_holds : PresentationIsomorphism := by
  intro c i O O' θ d d' ex ex' D τ J q κ hI hD hE' hP
  have hE := hP.exp
  have hT := exp_app hE hE' hD
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun v hv => exp_zero hE fun n hn =>
    app_inj θ hI.1 (by rw [← hT, map_smul, hv, smul_zero, map_zero])
  have hsurj : Function.Surjective D := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
    obtain ⟨_, _, ℓ, _⟩ := hE
    obtain ⟨_, _, ℓ', _⟩ := hE'
    rw [ℓ.finrank_eq, ℓ'.finrank_eq]
  have hz : ∀ v, ex' (D v) = 0 ↔ ex v = 0 := fun v => by
    rw [hT]; exact ⟨app_inj θ hI.1, fun h => by rw [h, map_zero]⟩
  have tor : ∀ (m : ℕ) (y : c.B), m • emb c τ.x y ∈ c.D.Λ → m • ex (J y) = 0 := fun m y h => by
    rw [← map_nsmul, ← map_nsmul]; exact (hP.ker _).2 (by rw [emb_nsmul]; exact h)
  refine ⟨⟨hE', hP.lat, hinj.comp hP.inj, fun y => ?_, fun v hv => ?_, fun b y => ?_, fun j y h => ?_, fun s y h => ?_,
    fun m y y' hm hy hy' => ?_⟩, hinj.comp hP.injectivePresentation₂, fun y => ?_⟩
  · exact (hz _).trans (hP.ker y)
  · obtain ⟨w, rfl⟩ := hsurj v
    obtain ⟨y, rfl⟩ := hP.onto w ((hz w).1 hv)
    exact ⟨y, rfl⟩
  · show ex' (D (J _)) = orderActionOnPoints O'.ι b (ex' (D (J y)))
    rw [hT, hT, hP.lin, orderActionOnPoints, orderActionOnPoints, ← Hom.comp_app, ← Hom.comp_app, hI.2.1 b]
  · show (ex' (D (J y))).1 = O'.P j
    rw [hT, Hom.app_val, hP.P j y h]; exact hI.2.2.2.1 j
  · show (ex' (D (J y))).1 = O'.Q s
    rw [hT, Hom.app_val, hP.Q s y h]; exact hI.2.2.2.2 s
  · show Lvc.W O'.X O'.M m (ex' (D (J y))) (ex' (D (J y'))) _
    rw [hT, hT]
    exact W_tr θ O.inv O'.inv hI.2.2.1 hm (tor m y hy) (tor m y' hy') (hP.weil m y y' hm hy hy')
  · show D (J _) - aC' c • D (J y) = D (κ _)
    rw [← map_smul, ← map_sub, hP.kap y]
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (IsExp exp_app)
open AbS Cl
variable {c : TwistedCommonSetting}
def obP (i : Lev c.D) (p : c.ComplexTowerPoint) : AbelianVarietyWithLevel c i :=
  ⟨p.X, p.i, tp p.L i.t, invertible_tensorPower p.inv _, fun j => (p.μ.η ((i.n : ℚ)⁻¹ • c.D.e j)).1, fun s => (p.μ.η (i.x s)).1⟩
theorem dv (n : ℕ) (hn : 0 < n) (y : c.B) : ∃ y', n • y' = y :=
  ⟨((n : c.k)⁻¹) • y, by
    rw [← Nat.cast_smul_eq_nsmul c.k, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]⟩
theorem emb_mul (x : AdelicTowerGroup c) (b : c.D.O) (y : c.B) : emb c x (y * (c.b.eO b).unop) = b • emb c x y := by
  apply c.b.eV.injective
  rw [c.b.eV_lin]
  simp [emb, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
theorem rationalTrace_one_ne_zero : trQ c.k (1 : c.B) ≠ 0 := by
  have h : LinearMap.mulLeft c.k (1 : c.B) = 1 := LinearMap.mulLeft_one _ _
  rw [trQ, h, LinearMap.trace_one]
  have h2 : ((Module.finrank c.k c.B : ℕ) : c.k) = algebraMap ℚ c.k (Module.finrank c.k c.B : ℕ) := by simp
  rw [h2, Algebra.trace_algebraMap]
  have : 0 < Module.finrank c.k c.B := Module.finrank_pos
  have : 0 < Module.finrank ℚ c.k := Module.finrank_pos
  simp; omega
theorem frm_ne {y : c.B} (hy : y ≠ 0) (β : c.Bˣ) : ∃ y', frm c β y y' ≠ 0 := by
  have h1 : star y * (β : c.B) ≠ 0 := mul_ne_zero (star_ne_zero.2 hy) β.ne_zero
  have h2 : algebraMap c.k c.B c.b.ξ ≠ 0 := by simpa using c.b.ξ_ne
  refine ⟨(star y * (β : c.B))⁻¹ * (algebraMap c.k c.B c.b.ξ)⁻¹, ?_⟩
  rw [frm, ← mul_assoc (star y * _) , mul_inv_cancel₀ h1, one_mul, mul_inv_cancel₀ h2]
  exact rationalTrace_one_ne_zero
theorem exists_isTriplePresentation_of_uniformisation (i : Lev c.D) (p : c.ComplexTowerPoint) (τ : c.Tri) (hU : c.Un p τ) :
    ∃ (d₀ : p.X.Lie) (ex₀ : d₀.V →+ p.X.P ℂ) (J : c.B →+ d₀.V) (q : ℚ) (κ : (Fin c.D.N → ℂ) →ₗ[ℂ] d₀.V),
      IsTriplePresentation (obP i p) d₀ ex₀ τ J q κ := by
  obtain ⟨Γ, e, d₀, ℓ, Da, j, E, c₀, κ₀, hU, hL, hDa, hjΓ, hΓj, hη, hR, hPE, hE, hκ, hkap⟩ := hU
  have hη' : ∀ y, p.μ.η (emb c τ.x y) = Un.pt hU (j y) := fun y =>
    Subtype.ext ((hη y).trans (Un.pt_val hU _).symm)
  have van : ∀ (f : c.B →+ (Fin c.D.g → ℂ)), (∀ y, f y ∈ Γ) → ∀ y, f y = 0 := fun f hf y =>
    Un.lat_zero hU.lat fun n hn => by
      obtain ⟨y', rfl⟩ := dv n hn y
      exact ⟨f y', hf y', (map_nsmul f n y').symm⟩
  have hc₀ : c₀ ≠ 0 := by
    rintro rfl
    have h0 : E = 0 := Un.lat_ext₂ hU.lat fun a ha b hb => by
      obtain ⟨y, rfl⟩ := hΓj a ha
      obtain ⟨y', rfl⟩ := hΓj b hb
      rw [hE y y']; simp
    have hg := c.D.g_pos
    have hv : (fun _ => 1 : Fin c.D.g → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hg⟩)
    have := hR.2 _ hv
    simp [h0] at this
  have jinj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun y hy => by
    by_contra h
    obtain ⟨y', h'⟩ := frm_ne h τ.β
    have := hE y y'
    rw [hy, map_zero, LinearMap.zero_apply] at this
    have h2 : c₀ * trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * τ.β * y')) = 0 := by exact_mod_cast this.symm
    exact (mul_ne_zero hc₀ h') h2
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℤ, (s : ℝ) = c.sg ∧ s ≠ 0 := by
    rcases c.hsg with h | h
    · exact ⟨1, by simp [h], one_ne_zero⟩
    · exact ⟨-1, by simp [h], by simp⟩
  have ht : 0 < i.t := by have := i.ht; omega
  let ex₀ : d₀.V →+ p.X.P ℂ := (Un.pt hU).comp ℓ.toLinearMap.toAddMonoidHom
  let J : c.B →+ d₀.V := ℓ.symm.toLinearMap.toAddMonoidHom.comp j
  have hex : ∀ y, ex₀ (J y) = p.μ.η (emb c τ.x y) := fun y => by
    rw [hη']; simp [ex₀, J]
  have hexp : IsExp p.X d₀ ex₀ := ⟨Γ, e, ℓ, hU, hL, fun v => Un.pt_val hU _⟩
  have hmem : ∀ y, emb c τ.x y ∈ c.D.Λ ↔ j y ∈ Γ := fun y => (hjΓ y).symm
  have hT := exp_app hexp hexp hDa
  have hDJ : ∀ y, J (y * aB c) = Da (J y) := fun y => by
    have h0 := van (AddMonoidHom.mk' (fun y => j (y * aB c) - ℓ (Da (ℓ.symm (j y)))) fun a b => by
      simp only [add_mul, map_add]; abel) (fun y => by
        show j _ - _ ∈ Γ
        rw [← Un.pt_zero hU, map_sub, ← hη', emb_mul, p.μ.lin, hη', sub_eq_zero]
        exact (congrArg (Hom.app (End.h (p.i c.D.a)) _) (by simp [ex₀, J])).trans
          ((hT (J y)).symm.trans (by simp [ex₀, J]))) y
    have h1 : j (y * aB c) = ℓ (Da (ℓ.symm (j y))) := sub_eq_zero.1 h0
    apply ℓ.injective
    simp only [J, AddMonoidHom.comp_apply]
    simpa using h1
  refine ⟨d₀, ex₀, J, s * i.t * c₀, ℓ.symm.toLinearMap ∘ₗ κ₀, ⟨hexp, ⟨fun w => ?_, ?_, fun y y' hy hy' => ?_⟩,
    ?_, fun y => ?_, fun v hv => ?_, fun b y => ?_, fun a y h => ?_, fun a y h => ?_,
    fun m y y' hm hy hy' => ?_⟩, ?_, fun y => ?_⟩
  · obtain ⟨n, hn, hw⟩ := c.D.tors w
    have h1 : n • p.μ.η w = 0 := by rw [← map_nsmul]; exact (p.μ.ker _).2 hw
    obtain ⟨a, ha, hx⟩ := Un.tors_pt hU hn h1
    obtain ⟨y, rfl⟩ := hΓj a ha
    obtain ⟨y', rfl⟩ := dv n hn y
    refine ⟨y', (p.μ.ker _).1 ?_⟩
    rw [map_sub, hη', hx, sub_eq_zero, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  · have : (i.t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    have : (s : ℚ) ≠ 0 := by exact_mod_cast hs0
    positivity
  · obtain ⟨n, hn⟩ := hR.1.int _ ((hmem y).1 hy) _ ((hmem y').1 hy')
    rw [hE y y'] at hn
    have h2 : c₀ * frm c τ.β y y' = n := by exact_mod_cast hn
    exact ⟨s * i.t * n, by push_cast; rw [← h2, mul_assoc (_ * _ : ℚ)]⟩
  · exact ℓ.symm.injective.comp jinj |>.comp (fun _ _ h => h) 
  · exact (by rw [hex] : ex₀ (J y) = 0 ↔ p.μ.η (emb c τ.x y) = 0).trans ((p.μ.ker _).trans (Iff.rfl))
  · refine ((hΓj (ℓ v) ((Un.pt_zero hU).1 hv))).imp fun y hy => ?_
    simp [J, hy]
  · show ex₀ (J _) = orderActionOnPoints p.i b (ex₀ (J y))
    rw [hex, hex, emb_mul]; exact p.μ.lin b _
  · show (ex₀ (J y)).1 = (p.μ.η _).1
    rw [hex, sub_eq_zero.1 (show p.μ.η _ - p.μ.η _ = 0 by rw [← map_sub]; exact (p.μ.ker _).2 h)]
  · show (ex₀ (J y)).1 = (p.μ.η _).1
    rw [hex, sub_eq_zero.1 (show p.μ.η _ - p.μ.η _ = 0 by rw [← map_sub]; exact (p.μ.ker _).2 h)]
  · have ha : j (m • y) ∈ Γ := (hmem _).1 (by rw [emb_nsmul]; exact hy)
    have hb : j (m • y') ∈ Γ := (hmem _).1 (by rw [emb_nsmul]; exact hy')
    have W0 := Un.weilPairing_tensorPower₂ hU p.inv hPE hm ht ha hb
    have e1 : ∀ y, Un.pt hU ((m : ℂ)⁻¹ • j (m • y)) = ex₀ (J y) := fun y => by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
      simp [ex₀, J]
    rw [e1, e1] at W0
    have hx : E (j y) (j y') = ((c₀ * frm c τ.β y y' : ℚ) : ℝ) := hE y y'
    have e2 : c.sg * (i.t * E (j (m • y)) (j (m • y'))) / m = ((m * (s * i.t * c₀ * frm c τ.β y y') : ℚ) : ℝ) := by
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have a1 : ∀ y, j (m • y) = (m : ℝ) • j y := fun y => by rw [map_nsmul, Nat.cast_smul_eq_nsmul]
      rw [a1, a1]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hx, ← hs]
      push_cast
      field_simp
    rw [e2, Complex.ofReal_ratCast] at W0
    exact W0
  · exact ℓ.symm.injective.comp hκ
  · have hJ : J y = ℓ.symm (j y) := rfl
    have h2 : Da (J y) - aC' c • J y = ℓ.symm (κ₀ (star τ.v ᵥ* (c.I.ψ τ.β * c.I.ψ y))) := by
      rw [← hkap y, map_sub, ℓ.symm.map_smul, ℓ.symm_apply_apply, hJ]
    refine (congrArg (· - aC' c • J y) (hDJ y)).trans (h2.trans ?_)
    simp [uu, Matrix.vecMul_vecMul]
theorem uniformizationPresentation_holds : UniformizationPresentation := by
  intro c i p τ o d ex hU hv hE
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := hv
  obtain ⟨d₀, ex₀, J, q, κ, hP⟩ := exists_isTriplePresentation_of_uniformisation i p τ hU
  obtain ⟨D, hD, -⟩ := lieD_holds ℂ _ _ p.X o.X d₀ d θ
  have sp : spm (algebraMap ℂ ℂ) = 𝟙 (Sp ℂ) := Un.id_comp_id_eq_specMap_algebraMap.symm.trans (Category.id_comp _)
  refine ⟨_, _, _, presentationIsomorphism_holds c i (obP i p) (ob o) θ d₀ d ex₀ ex D τ J q κ
    ⟨h1, h2, h3, fun j => ?_, fun s => ?_⟩ hD hE hP⟩
  · refine (h4 j).trans ?_
    rw [sp, Category.id_comp]
  · refine (h5 s).trans ?_
    rw [sp, Category.id_comp]
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
section
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
open TraceFormLinearAlgebra
variable {c : TwistedCommonSetting}
theorem emb_add (x : AdelicTowerGroup c) (y y' : c.B) : emb c x (y + y') = emb c x y + emb c x y' := by
  simp only [emb, TensorProduct.tmul_add, mul_add, map_add]
def invMulAddMonoidHom (x : AdelicTowerGroup c) : c.B →+ c.D.V := AddMonoidHom.mk' (emb c x) (emb_add x)
theorem emb_rat (x : AdelicTowerGroup c) (n : ℕ) [CharZero c.B] (y : c.B) : emb c x ((n : ℚ) • y) = n • emb c x y := by
  rw [Nat.cast_smul_eq_nsmul ℚ n y]
  exact map_nsmul (invMulAddMonoidHom x) n y
theorem emb_tors (x : AdelicTowerGroup c) [CharZero c.B] (y : c.B) : ∃ n : ℕ, 0 < n ∧ emb c x ((n : ℚ) • y) ∈ c.D.Λ := by
  obtain ⟨n, hn, h⟩ := c.D.tors (emb c x y)
  exact ⟨n, hn, by rwa [emb_rat]⟩
theorem emb_gam {x : AdelicTowerGroup c} {γ : c.Bˣ} {δ₀ : c.D.G} (h : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x = x * (c.b.eG δ₀).1) (y : c.B) :
    emb c x (γ * y) = δ₀ • emb c x y := by
  apply c.b.eV.injective
  rw [c.b.groupEquiv_smul]
  simp only [emb, AddEquiv.apply_symm_apply]
  have h1 : (1 : Ad c.k) ⊗ₜ[c.k] ((γ : c.B) * y) = (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B).val * (1 ⊗ₜ[c.k] y) := by
    change _ = ((1 : Ad c.k) ⊗ₜ[c.k] (γ : c.B)) * _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have h2 : x⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ = (c.b.eG δ₀).1 * x⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
  rw [h1, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, h2]
theorem fr_gam {ξ : c.k} {β : c.B} {γ : c.B} {r : ℚ}
    (h : β = algebraMap c.k c.B r * (star γ * β * γ)) (y y' : c.B) :
    fr ξ β y y' = r * fr ξ β (γ * y) (γ * y') := by
  rw [fr, fr, ← rationalTrace_ratCast_mul]
  congr 1
  set ar := algebraMap c.k c.B (r : c.k) with har
  have e1 : star y * β * y' = ar * (star (γ * y) * β * (γ * y')) := by
    conv_lhs => rw [h]
    rw [← mul_assoc (star y), ← Algebra.commutes, star_mul]
    simp only [mul_assoc]
    rfl
  rw [e1]
  generalize star (γ * y) * β * (γ * y') = Z
  rw [← mul_assoc, ← mul_assoc, har, ← map_mul, ← map_mul, mul_comm]
theorem one_holds₂ : One := by
  intro c i β x q γ r hL hE
  have : CharZero c.B := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective c.k c.B)
  obtain ⟨hr, hb, δ, hδ, hg⟩ := hE
  obtain ⟨δ₀, hδ₀, rfl⟩ := hδ
  have hK := hδ₀.1
  have hemb := emb_gam (c := c) (x := x) (γ := γ) (δ₀ := δ₀) hg
  have hfr := fr_gam (ξ := c.b.ξ) hb
  have hβ : (β : c.B) ≠ 0 := β.ne_zero
  have h1 : 1 ≤ r⁻¹ := one_core c.b.ξ_ne hβ (fun y => emb c x y ∈ c.D.Λ) (emb_tors x) hL.ne
    (fun y y' => hL.int y y') (γ : c.B) (inv_pos.2 hr) (fun y hy => by rw [hemb]; exact (hK _).2 hy)
    (fun y y' => by rw [hfr y y', inv_mul_cancel_left₀ hr.ne'])
  have h2 : 1 ≤ r := one_core c.b.ξ_ne hβ (fun y => emb c x y ∈ c.D.Λ) (emb_tors x) hL.ne
    (fun y y' => hL.int y y') ((γ⁻¹ : c.Bˣ) : c.B) hr
    (fun y hy => by
      have := hemb (((γ⁻¹ : c.Bˣ) : c.B) * y)
      rw [Units.mul_inv_cancel_left] at this
      rw [this] at hy
      exact (hK _).1 hy)
    (fun y y' => by
      rw [hfr, Units.mul_inv_cancel_left, Units.mul_inv_cancel_left])
  have h3 : r ≤ 1 := (one_le_inv₀ hr).1 h1
  exact le_antisymm h3 h2
theorem discreteness_holds : Disc := by
  intro c i τ q R hL
  have : CharZero c.B := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective c.k c.B)
  have := c.dat.central
  refine disc_core c.dat.dim (c.I.φ.comp (algebraMap c.k Qb)) c.I.ψ c.I.arch c.dat.definite c.b.ξ_ne
    τ.β.ne_zero τ.defn (fun y => emb c τ.x y ∈ c.D.Λ) (emb_tors τ.x) hL.ne (fun y y' => hL.int y y') _ ?_ ?_ R ?_
  · rintro γ ⟨⟨-, hb, -⟩, -⟩
    simpa using hb.symm
  · rintro γ ⟨⟨-, -, δ, hδ, hg⟩, -⟩ y hy
    obtain ⟨δ₀, hδ₀, rfl⟩ := hδ
    rw [emb_gam hg]
    exact (hδ₀.1 _).2 hy
  · rintro γ ⟨-, h⟩ a b
    exact h a b
theorem span_psi_holds : SpanPsi := by
  intro c
  have := c.dat.central
  exact UniformisationSurjectivity.span_top c.dat.dim (c.I.φ.comp (algebraMap c.k Qb)) c.I.ψ c.I.arch.1
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : TwistedCommonSetting}
def embeddingAddHom (x : AdelicTowerGroup c) : c.B →+ c.D.V where
  toFun := emb c x
  map_zero' := by simp [emb, TensorProduct.tmul_zero]
  map_add' y y' := by simp [emb, TensorProduct.tmul_add, mul_add]
theorem embeddingAddHom_apply (x : AdelicTowerGroup c) (y : c.B) : embeddingAddHom x y = emb c x y := rfl
theorem eV_emb (x : AdelicTowerGroup c) (y : c.B) : c.b.eV (emb c x y) = (x⁻¹).val * (1 ⊗ₜ[c.k] y) := by
  simp [emb]
theorem smul_emb {x x' : AdelicTowerGroup c} {γ : c.Bˣ} {δ₀ : c.D.G}
    (h : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x = x' * (c.b.eG δ₀).1) (y : c.B) : δ₀ • emb c x y = emb c x' (γ * y) := by
  apply c.b.eV.injective
  rw [c.b.groupEquiv_smul, eV_emb, eV_emb]
  have h1 : ((c.b.eG δ₀).1 : AdelicTowerGroup c) * x⁻¹ = x'⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, h, inv_mul_cancel_left]
  have h2 := congrArg Units.val h1
  rw [Units.val_mul, Units.val_mul] at h2
  rw [← mul_assoc, h2, mul_assoc]
  congr 1
  show (1 ⊗ₜ[c.k] (γ : c.B)) * (1 ⊗ₜ[c.k] y) = _
  simp
variable (c) in
abbrev rB (t : ℚ) : c.B := algebraMap c.k c.B (t : c.k)
theorem rationalTrace_add (y y' : c.B) : trQ c.k (y + y') = trQ c.k y + trQ c.k y' := by
  have h : LinearMap.mulLeft c.k (y + y') = LinearMap.mulLeft c.k y + LinearMap.mulLeft c.k y' := by
    ext z; simp [add_mul]
  simp only [trQ]
  rw [h, map_add, map_add]
theorem rationalTrace_ratCast_mul₂ (t : ℚ) (y : c.B) : trQ c.k (rB c t * y) = t * trQ c.k y := by
  have h : LinearMap.mulLeft c.k (rB c t * y) = (t : c.k) • LinearMap.mulLeft c.k y := by
    ext z; simp [Algebra.smul_def]
  have h2 : ((t : c.k) * LinearMap.trace c.k c.B (LinearMap.mulLeft c.k y)) =
      t • LinearMap.trace c.k c.B (LinearMap.mulLeft c.k y) := by
    rw [Rat.smul_def]
  simp only [trQ]
  rw [h, map_smul, smul_eq_mul, h2, map_smul, smul_eq_mul]
theorem ratTrace_one_ne_zero : trQ c.k (1 : c.B) ≠ 0 := by
  have h : LinearMap.mulLeft c.k (1 : c.B) = LinearMap.id := by ext z; simp
  have h2 : ((Module.finrank c.k c.B : ℕ) : c.k) = algebraMap ℚ c.k (Module.finrank c.k c.B : ℕ) := by simp
  simp only [trQ]
  rw [h, LinearMap.trace_id, h2, Algebra.trace_algebraMap]
  have h3 : 0 < Module.finrank c.k c.B := Module.finrank_pos
  have h4 : 0 < Module.finrank ℚ c.k := Module.finrank_pos
  simp; omega
theorem star_ratScalar (t : ℚ) : star (rB c t) = rB c t := by
  have h : star (t : c.k) = (t : c.k) := map_ratCast (starRingEnd c.k) t
  rw [rB, Algebra.algebraMap_eq_smul_one, star_smul, star_one, h]
theorem frm_add_left (β y z y' : c.B) : frm c β (y + z) y' = frm c β y y' + frm c β z y' := by
  simp [frm, add_mul, mul_add, rationalTrace_add]
theorem frm_add_right (β y z y' : c.B) : frm c β y' (y + z) = frm c β y' y + frm c β y' z := by
  simp [frm, mul_add, rationalTrace_add]
theorem traceForm_ratScalar_mul_left (β y y' : c.B) (t : ℚ) : frm c β (rB c t * y) y' = t * frm c β y y' := by
  have : algebraMap c.k c.B c.b.ξ * (star (rB c t * y) * β * y') =
      rB c t * (algebraMap c.k c.B c.b.ξ * (star y * β * y')) := by
    rw [star_mul, star_ratScalar, ← Algebra.commutes (t : c.k) (star y)]
    simp only [← mul_assoc]
    rw [← Algebra.commutes (t : c.k) (algebraMap c.k c.B c.b.ξ)]
  rw [frm, this, rationalTrace_ratCast_mul₂, frm]
theorem traceForm_ratScalar_mul_right (β y y' : c.B) (t : ℚ) : frm c β y (rB c t * y') = t * frm c β y y' := by
  have : algebraMap c.k c.B c.b.ξ * (star y * β * (rB c t * y')) =
      rB c t * (algebraMap c.k c.B c.b.ξ * (star y * β * y')) := by
    rw [← mul_assoc (star y * β), ← Algebra.commutes (t : c.k) (star y * β), mul_assoc _ _ y']
    simp only [← mul_assoc]
    congr 2
    rw [← map_mul, ← map_mul, mul_comm]
  rw [frm, this, rationalTrace_ratCast_mul₂, frm]
theorem frm_scale (r : ℚ) (β' γ y y' : c.B) :
    frm c (algebraMap c.k c.B r * (star γ * β' * γ)) y y' = r * frm c β' (γ * y) (γ * y') := by
  have : algebraMap c.k c.B c.b.ξ * (star y * (algebraMap c.k c.B r * (star γ * β' * γ)) * y') =
      rB c r * (algebraMap c.k c.B c.b.ξ * (star (γ * y) * β' * (γ * y'))) := by
    rw [star_mul, ← mul_assoc (star y), ← Algebra.commutes (r : c.k) (star y)]
    simp only [← mul_assoc]
    rw [← map_mul, mul_comm c.b.ξ, map_mul]
  rw [frm, this, rationalTrace_ratCast_mul₂, frm]
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
open AbS
theorem nsmul_smul_comm {c : TwistedCommonSetting} (δ : c.D.G) (m : ℕ) (w : c.D.V) : m • δ • w = δ • m • w :=
  (map_nsmul (DistribSMul.toAddMonoidHom c.D.V δ) m w).symm
theorem presentationTransport_holds : PresentationTransport := by
  intro c i O d ex β β' x x' J' q' γ r h P
  obtain ⟨hr, hβ, δ, hδ, hx⟩ := h
  rw [Br.K, Subgroup.mem_map] at hδ
  obtain ⟨δ₀, hK, rfl⟩ := hδ
  have hs : ∀ y, δ₀ • emb c x y = emb c x' (γ * y) := smul_emb hx
  have hL := hK.1
  have hbar : ∀ y, δ₀ • emb c x ((γ⁻¹ : c.Bˣ) * y) = emb c x' y := fun y => by
    rw [hs]; simp
  have hm : ∀ (m : ℕ) y, m • emb c x y ∈ c.D.Λ → m • emb c x' (γ * y) ∈ c.D.Λ := fun m y h => by
    rw [← hs, nsmul_smul_comm]; exact (hL _).2 h
  subst hβ
  refine { exp := P.exp, lat := ⟨?_, div_ne_zero P.lat.ne hr.ne', ?_⟩, inj := ?_, ker := ?_, onto := ?_, lin := ?_,
           P := ?_, Q := ?_, weil := ?_ }
  · intro w
    obtain ⟨y, hy⟩ := P.lat.dens (δ₀ • w)
    refine ⟨(γ⁻¹ : c.Bˣ) * y, ?_⟩
    rw [← hL, smul_sub, hbar]; exact hy
  · intro y y' h1 h2
    obtain ⟨n, hn⟩ := P.lat.int (γ * y) (γ * y') (by rw [← hs]; exact (hL _).2 h1) (by rw [← hs]; exact (hL _).2 h2)
    refine ⟨n, ?_⟩
    rw [frm_scale, ← hn]; field_simp
  · intro y y' h
    exact mul_left_cancel₀ (Units.ne_zero γ) (P.inj h)
  · intro y
    show ex (J' (γ * y)) = 0 ↔ _
    rw [P.ker, ← hs, hL]
  · intro v hv
    obtain ⟨y, rfl⟩ := P.onto v hv
    exact ⟨(γ⁻¹ : c.Bˣ) * y, by simp⟩
  · intro b y
    show ex (J' (γ * (y * _))) = orderActionOnPoints _ _ (ex (J' (γ * y)))
    rw [← mul_assoc]; exact P.lin b _
  · intro j y h
    refine P.P j (γ * y) ?_
    rw [← hs]
    have := c.D.Λ.add_mem ((hL _).2 h) (hK.2.1 j)
    rwa [smul_sub, sub_add_sub_cancel] at this
  · intro s y h
    refine P.Q s (γ * y) ?_
    rw [← hs]
    have := c.D.Λ.add_mem ((hL _).2 h) (hK.2.2 s)
    rwa [smul_sub, sub_add_sub_cancel] at this
  · intro m y y' hm0 h1 h2
    have := P.weil m (γ * y) (γ * y') hm0 (hm m y h1) (hm m y' h2)
    have heq : q' / r * frm c (algebraMap c.k c.B r * (star (γ : c.B) * β' * γ)) y y' =
        q' * frm c β' (γ * y) (γ * y') := by
      rw [frm_scale]; field_simp
    rw [heq]; exact this
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (ring_core)
open AbS
variable {c : TwistedCommonSetting}
def ratToRatAdele (c : TwistedCommonSetting) : ℚ →+* UnitarySimilitudeShimura.RationalFiniteAdeles c.k :=
  ((algebraMap c.k (Ad c.k)).comp (algebraMap ℚ c.k)).codRestrict (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)
    (fun t => Subring.le_topologicalClosure _ ⟨t, rfl⟩)
theorem one_tmul_rat (r : ℚ) (w : c.B) :
    (1 : Ad c.k) ⊗ₜ[c.k] (algebraMap c.k c.B r * w) = (((ratToRatAdele c r : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) * (1 ⊗ₜ[c.k] w) := by
  have h : ((ratToRatAdele c r : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) = ((r : c.k)) • (1 : Ad c.k) := by
    show algebraMap c.k (Ad c.k) (algebraMap ℚ c.k r) = _
    rw [Algebra.algebraMap_eq_smul_one]; simp
  rw [h, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← Algebra.smul_def, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
theorem sim_h {β β' : c.B} {x x' : AdelicTowerGroup c} {ν ν' : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ} (γ : c.Bˣ) (r : ℚ) (hr : 0 < r)
    (hβ : β = algebraMap c.k c.B r * (star (γ : c.B) * β' * γ))
    (sx : TwistedShimuraCohomology.Sim c.C β x ν) (sx' : TwistedShimuraCohomology.Sim c.C β' x' ν') :
    ∃ v, TwistedShimuraCohomology.Sim c.C (c.C.b0 : c.B) (x'⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x) v := by
  set rU : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ := Units.map (ratToRatAdele c).toMonoidHom (Units.mk0 r hr.ne') with hrU
  set t : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ := ν' * rU with ht
  refine ⟨t⁻¹ * ν, ?_⟩
  have i2 : dag c.B (adc c.C) (x'⁻¹).val * dag c.B (adc c.C) x'.val = 1 := by
    rw [← adjointInvolution_mul, Units.mul_inv, dagger_one]
  have hG : dag c.B (adc c.C) ((1 : Ad c.k) ⊗ₜ[c.k] (γ : c.B)) = 1 ⊗ₜ[c.k] star (γ : c.B) := by
    rw [dagger_tmul₂]; simp [adc]
  have w : (1 : Ad c.k) ⊗ₜ[c.k] β = (((ratToRatAdele c r : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) *
      (dag c.B (adc c.C) (1 ⊗ₜ[c.k] (γ : c.B)) * (1 ⊗ₜ[c.k] β') * (1 ⊗ₜ[c.k] (γ : c.B))) := by
    rw [hG, hβ, one_tmul_rat]
    simp
  have s2 : dag c.B (adc c.C) x'.val * (1 ⊗ₜ[c.k] β') * (x'.val * (bA c.C)⁻¹.val) =
      ((ν' : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B) := by
    have e : ((ν' : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (c.C.b0 : c.B) =
        (((ν' : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) * (bA c.C).val := by rw [bA_val_eq_one_tmul]; simp
    rw [← mul_assoc, show _ = _ from sx', e, mul_assoc, Units.mul_inv, mul_one]
  have key := ring_core (X := x.val) (Xi := (bA c.C).val * (x'⁻¹).val) (G := (1 : Ad c.k) ⊗ₜ[c.k] (γ : c.B))
    (fun y => _root_.UnitarySimilitudeShimura.cen _ y) (fun y => _root_.UnitarySimilitudeShimura.cen _ y) sx s2
    (by rw [mul_assoc, ← mul_assoc (bA c.C)⁻¹.val, Units.inv_mul, one_mul, Units.mul_inv]) i2 w
  have hH : (x'⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x : AdelicTowerGroup c).val = (x'⁻¹).val * (1 ⊗ₜ[c.k] (γ : c.B)) * x.val := rfl
  have hrU' : (((rU : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) = ((ratToRatAdele c r : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) := rfl
  have ht' : ((((t : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) =
      (((ν' : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) * (((ratToRatAdele c r : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← hrU', ← Subring.coe_mul, ← Units.val_mul]
  rw [← ht'] at key
  have hinv : (((((t⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ)) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) *
      ((((t : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Subring.coe_mul, ← Units.val_mul]
    simp [Algebra.TensorProduct.one_def]
  unfold TwistedShimuraCohomology.Sim
  rw [hH, adjointInvolution_mul, adjointInvolution_mul, ← bA_val_eq_one_tmul]
  have e3 : ∀ E, ((((t : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) * E = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (c.C.b0 : c.B) →
      E = (((t⁻¹ * ν : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (c.C.b0 : c.B) := fun E hE =>
    calc E = ((((t⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) *
        (((((t : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) * E) := by rw [← mul_assoc, hinv, one_mul]
      _ = _ := by rw [hE, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Subring.coe_mul, ← Units.val_mul]
  exact e3 _ (by simpa only [mul_assoc] using key)
theorem pres {x x' : AdelicTowerGroup c} {β : c.B} {q : ℚ} (L : Lat c β x q) (δ : c.D.G) (f : c.B →+ c.B)
    (hs : ∀ y, δ • emb c x y = emb c x' (f y)) (hΛ : ∀ y, emb c x y ∈ c.D.Λ → emb c x' (f y) ∈ c.D.Λ) :
    ∀ w ∈ c.D.Λ, δ • w ∈ c.D.Λ := by
  intro w hw
  obtain ⟨n, hn, hG⟩ := c.D.G_commensurable δ
  obtain ⟨y, hy⟩ := L.dens ((n : ℚ)⁻¹ • w)
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : n • (n : ℚ)⁻¹ • w = w := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn', one_smul]
  set z := (n : ℚ)⁻¹ • w - emb c x y with hz
  have h2 : w = emb c x (n • y) + n • z := by
    rw [← embeddingAddHom_apply, map_nsmul, embeddingAddHom_apply, hz, smul_sub, h1]; abel
  have hzn : n • z ∈ c.D.Λ := nsmul_mem hy n
  have h3 : emb c x (n • y) ∈ c.D.Λ := by
    have := c.D.Λ.sub_mem hw hzn
    rwa [h2, add_sub_cancel_right] at this
  rw [h2, smul_add, hs, ← nsmul_smul_comm]
  exact c.D.Λ.add_mem (hΛ _ h3) (hG z hy)
theorem smul_sub_self_mem_lattice {x x' : AdelicTowerGroup c} {δ : c.D.G} {e : c.D.V} {y y' : c.B} (f : c.B)
    (hs : δ • emb c x y = emb c x' f) (hP : emb c x' (f - y') ∈ c.D.Λ) (hL : ∀ w ∈ c.D.Λ, δ • w ∈ c.D.Λ)
    (h1 : e - emb c x y ∈ c.D.Λ) (h2 : e - emb c x' y' ∈ c.D.Λ) : δ • e - e ∈ c.D.Λ := by
  have := c.D.Λ.sub_mem (c.D.Λ.add_mem (hL _ h1) hP) h2
  have e1 : δ • (e - emb c x y) + emb c x' (f - y') - (e - emb c x' y') = δ • e - e := by
    rw [smul_sub, hs, ← embeddingAddHom_apply, ← embeddingAddHom_apply, ← embeddingAddHom_apply, map_sub]; abel
  rwa [e1] at this
theorem neg_mem' {a b : c.D.V} (h : a - b ∈ c.D.Λ) : b - a ∈ c.D.Λ := by
  rw [← neg_sub]; exact c.D.Λ.neg_mem h
theorem eq1_of {i : Lev c.D} {β β' : c.B} {x x' : AdelicTowerGroup c} {ν ν' : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ} {q q' : ℚ}
    (γ : c.Bˣ) (r : ℚ) (hr : 0 < r) (hβ : β = algebraMap c.k c.B r * (star (γ : c.B) * β' * γ))
    (sx : TwistedShimuraCohomology.Sim c.C β x ν) (sx' : TwistedShimuraCohomology.Sim c.C β' x' ν') (L : Lat c β x q) (L' : Lat c β' x' q')
    (hΛ : ∀ y, emb c x y ∈ c.D.Λ ↔ emb c x' (γ * y) ∈ c.D.Λ)
    (hP : ∀ j y y', emb c x y - (i.n : ℚ)⁻¹ • c.D.e j ∈ c.D.Λ → emb c x' y' - (i.n : ℚ)⁻¹ • c.D.e j ∈ c.D.Λ →
      emb c x' (γ * y - y') ∈ c.D.Λ)
    (hQ : ∀ s y y', emb c x y - i.x s ∈ c.D.Λ → emb c x' y' - i.x s ∈ c.D.Λ →
      emb c x' (γ * y - y') ∈ c.D.Λ) : EquivalentVia i β x β' x' γ r := by
  obtain ⟨v, hv⟩ := sim_h γ r hr hβ sx sx'
  let δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup c.B c.C := ⟨x'⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x, ⟨v, hv⟩⟩
  set δ₀ := c.b.eG.symm δ with hδ₀
  have hδ : c.b.eG δ₀ = δ := by simp [hδ₀]
  have hx : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x = x' * (c.b.eG δ₀).1 := by
    rw [hδ]; show _ = x' * (x'⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x); group
  have hs : ∀ y, δ₀ • emb c x y = emb c x' (γ * y) := smul_emb hx
  have hs' : ∀ y, δ₀⁻¹ • emb c x' y = emb c x ((γ⁻¹ : c.Bˣ) * y) := fun y => by
    rw [inv_smul_eq_iff, hs]; simp
  have hL := pres L δ₀ (AddMonoidHom.mulLeft (γ : c.B)) hs (fun y h => (hΛ y).1 h)
  have hL' := pres L' δ₀⁻¹ (AddMonoidHom.mulLeft ((γ⁻¹ : c.Bˣ) : c.B)) hs' (fun y h => (hΛ _).2 (by simpa using h))
  refine ⟨hr, hβ, δ, ?_, hx.trans (by rw [hδ])⟩
  rw [Br.K, Subgroup.mem_map]
  refine ⟨δ₀, ⟨fun y => ⟨fun h => ?_, hL y⟩, fun j => ?_, fun s => ?_⟩, hδ⟩
  · have := hL' _ h
    rwa [inv_smul_smul] at this
  · obtain ⟨y, hy⟩ := L.dens ((i.n : ℚ)⁻¹ • c.D.e j)
    obtain ⟨y', hy'⟩ := L'.dens ((i.n : ℚ)⁻¹ • c.D.e j)
    exact smul_sub_self_mem_lattice _ (hs y) (hP j y y' (neg_mem' hy) (neg_mem' hy')) hL hy hy'
  · obtain ⟨y, hy⟩ := L.dens (i.x s)
    obtain ⟨y', hy'⟩ := L'.dens (i.x s)
    exact smul_sub_self_mem_lattice _ (hs y) (hQ s y y' (neg_mem' hy) (neg_mem' hy')) hL hy hy'
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real ComplexOrder
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : TwistedCommonSetting}
instance instCharZeroB (c : TwistedCommonSetting) : CharZero c.B := charZero_of_injective_algebraMap (algebraMap c.k c.B).injective
theorem other_place (c : TwistedCommonSetting) :
    ∃ φ : c.k →+* ℂ, InfinitePlace.mk φ ≠ InfinitePlace.mk (c.I.φ.comp (algebraMap c.k Qb)) := by
  obtain ⟨m, x, hm, hx, e⟩ := c.base.rq
  have hm0 : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd (h ▸ IsSquare.zero) hm
    · exact_mod_cast h
  have irr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two fun q h =>
      hm (Rat.isSquare_natCast_iff.1 ⟨q, by rw [← h, sq]⟩)
  have hp := minpoly.eq_of_irreducible_of_monic (x := x) irr (by simp [e]) (Polynomial.monic_X_pow_sub_C _ two_ne_zero)
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (x := -x) (y := x)
    (Algebra.IsAlgebraic.isAlgebraic x) (by rw [← hp]; simp [e])
  refine ⟨(c.I.φ.comp (σ : Qb →+* Qb)).comp (algebraMap c.k Qb), fun h => ?_⟩
  set z := c.I.φ x with hz
  have hz2 : z ^ 2 = (m : ℂ) := by rw [hz, ← map_pow, e, map_natCast]
  have h1 : ((c.I.φ.comp (σ : Qb →+* Qb)).comp (algebraMap c.k Qb)) ⟨x, hx⟩ = -z := by
    show c.I.φ (σ x) = _
    rw [hσ, map_neg]
  have h2 : (c.I.φ.comp (algebraMap c.k Qb)) ⟨x, hx⟩ = z := rfl
  have z0 : z ≠ 0 := fun h0 => hm0.ne' (by exact_mod_cast (by rw [← hz2, h0]; simp : (m : ℂ) = 0))
  rcases InfinitePlace.mk_eq_iff.1 h with h | h
  · have := DFunLike.congr_fun h ⟨x, hx⟩
    rw [h1, h2] at this
    exact z0 (by linear_combination (-1 / 2 : ℂ) * this)
  · have := DFunLike.congr_fun h ⟨x, hx⟩
    rw [ComplexEmbedding.conjugate_coe_eq, h1, h2, map_neg, neg_eq_iff_eq_neg] at this
    have e1 := Complex.mul_conj z
    rw [this, mul_neg, ← sq, hz2] at e1
    have e2 := congrArg Complex.re e1
    simp only [Complex.neg_re, Complex.natCast_re, Complex.ofReal_re] at e2
    linarith [Complex.normSq_nonneg z]
theorem pos_of_sign (τ τ' : c.Tri) (γ : c.Bˣ) (r : ℚ)
    (h : (τ.β : c.B) = algebraMap c.k c.B r * (star (γ : c.B) * τ'.β * γ)) : 0 < r := by
  obtain ⟨φ, hφ⟩ := other_place c
  obtain ⟨ψ, hψ⟩ := c.dat.definite φ
  have a := τ.defn φ ψ hψ hφ
  have a' := τ'.defn φ ψ hψ hφ
  set M := ψ (γ : c.B) with hM
  have hMinv : ψ ((γ⁻¹ : c.Bˣ) : c.B) * M = 1 := by
    rw [hM, ← map_mul]; simp
  have hHeq : ψ (τ.β : c.B) = (r : ℂ) • (Mᴴ * ψ (τ'.β : c.B) * M) := by
    rw [h, map_mul, map_mul, map_mul, hψ.2, hψ.1, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
    simp [hM]
  let y : Fin c.D.N → ℂ := Pi.single 0 1
  have hy0 : y ≠ 0 := fun h0 => by simpa [y] using congrFun h0 0
  have hMy : M *ᵥ y ≠ 0 := fun h0 => hy0 (by
    have : y = ψ ((γ⁻¹ : c.Bˣ) : c.B) *ᵥ (M *ᵥ y) := by
      rw [Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
    rw [this, h0, Matrix.mulVec_zero])
  have a1 := a.dotProduct_mulVec_pos hy0
  have a2 := a'.dotProduct_mulVec_pos hMy
  have e3 : star y ⬝ᵥ (ψ (τ.β : c.B) *ᵥ y) = (r : ℂ) * (star (M *ᵥ y) ⬝ᵥ (ψ (τ'.β : c.B) *ᵥ (M *ᵥ y))) := by
    rw [hHeq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.star_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  rw [e3] at a1
  have b1 := (Complex.pos_iff.1 a1).1
  have b2 := (Complex.pos_iff.1 a2).1
  rw [show (r : ℂ) = ((r : ℝ) : ℂ) by simp, Complex.re_ofReal_mul] at b1
  exact_mod_cast (mul_pos_iff_of_pos_right b2).1 b1
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (ex_div)
open AbS
variable {c : TwistedCommonSetting}
theorem ratScalar_natCast_mul (n : ℕ) (y : c.B) : rB c (n : ℚ) * y = n • y := by simp [rB, nsmul_eq_mul]
theorem ratScalar_mul_ratScalar (s t : ℚ) : rB c s * rB c t = rB c (s * t) := by simp [rB, map_mul]
theorem ratScalar_one : rB c 1 = 1 := by simp [rB]
theorem mul_ratScalar_mul_left_comm (t : ℚ) (y y' : c.B) : y * (rB c t * y') = rB c t * (y * y') := by
  rw [← mul_assoc, ← mul_assoc, Algebra.commutes]
theorem emb_ratScalar_natCast_mul (n : ℕ) (x : AdelicTowerGroup c) (y : c.B) : emb c x (rB c n * y) = n • emb c x y := by
  rw [ratScalar_natCast_mul, ← embeddingAddHom_apply, map_nsmul]; rfl
theorem J_div {V : Type} [AddCommGroup V] [Module ℂ V] (J : c.B →+ V) (n : ℕ) (hn : 0 < n) (y : c.B) :
    J (rB c (n : ℚ)⁻¹ * y) = (n : ℂ)⁻¹ • J y := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : n • J (rB c (n : ℚ)⁻¹ * y) = J y := by
    rw [← map_nsmul, ← ratScalar_natCast_mul, ← mul_assoc, ratScalar_mul_ratScalar, mul_inv_cancel₀ hn', ratScalar_one, one_mul]
  rw [← h, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
section
variable {i : Lev c.D} {O : AbelianVarietyWithLevel c i} {d : O.X.Lie} {ex : d.V →+ O.X.P ℂ} {β β' : c.B} {x x' : AdelicTowerGroup c}
  {J J' : c.B →+ d.V} {q q' : ℚ}
theorem fac (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') (y : c.B) : ∃ y', J' y' = J y := by
  obtain ⟨n, hn, h⟩ := c.D.tors (emb c x y)
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ex (J (rB c n * y)) = 0 := (P.ker _).2 (by rwa [emb_ratScalar_natCast_mul])
  obtain ⟨z, hz⟩ := P'.onto _ h1
  refine ⟨rB c (n : ℚ)⁻¹ * z, ?_⟩
  rw [J_div J' n hn, hz, ratScalar_natCast_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
def presentationTransition (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') : c.B →+ c.B where
  toFun y := (fac P P' y).choose
  map_zero' := P'.inj (by rw [(fac P P' 0).choose_spec, map_zero, map_zero])
  map_add' y y' := P'.inj (by
    rw [map_add J', (fac P P' y).choose_spec, (fac P P' y').choose_spec, (fac P P' (y + y')).choose_spec, map_add])
theorem apply_presentationTransition (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') (y : c.B) :
    J' (presentationTransition P P' y) = J y := (fac P P' y).choose_spec
theorem presentationTransition_mul_order (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') (y : c.B) (o : c.D.O) :
    presentationTransition P P' (y * (c.b.eO o).unop) = presentationTransition P P' y * (c.b.eO o).unop := by
  apply sub_eq_zero.1
  apply P'.inj
  rw [map_zero]
  refine ex_div P'.exp _ fun n hn => ?_
  have hw : J' (rB c (n : ℚ)⁻¹ * presentationTransition P P' y) = J (rB c (n : ℚ)⁻¹ * y) := by
    rw [J_div J' n hn, J_div J n hn, apply_presentationTransition]
  have h1 : J' (rB c (n : ℚ)⁻¹ * presentationTransition P P' (y * (c.b.eO o).unop)) = J ((rB c (n : ℚ)⁻¹ * y) * (c.b.eO o).unop) := by
    rw [J_div J' n hn, mul_assoc, J_div J n hn, apply_presentationTransition]
  rw [← J_div J' n hn, mul_sub, map_sub, map_sub, h1, ← mul_assoc, P.lin, P'.lin, hw, sub_self]
theorem presentationTransition_mul_right (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') (y b : c.B) :
    presentationTransition P P' (y * b) = presentationTransition P P' y * b := by
  obtain ⟨n, o, hn, hb⟩ := c.b.orderEmbedding_span b
  have h := presentationTransition_mul_order P P' y o
  rw [← hb, mul_smul_comm, map_nsmul, mul_smul_comm, nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hn.ne') h
theorem exists_gamma (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') :
    ∃ γ : c.Bˣ, ∀ y, J' (γ * y) = J y := by
  have h1 : ∀ y, presentationTransition P P' y = presentationTransition P P' 1 * y := fun y => by simpa using presentationTransition_mul_right P P' 1 y
  have h0 : presentationTransition P P' 1 ≠ 0 := fun h => one_ne_zero (P.inj (by
    rw [map_zero, ← apply_presentationTransition P P' 1, h, map_zero]))
  exact ⟨Units.mk0 _ h0, fun y => by rw [Units.val_mk0, ← h1, apply_presentationTransition]⟩
theorem weil_step (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') {γ : c.Bˣ}
    (hγ : ∀ y, J' (γ * y) = J y) (m : ℕ) (hm : 0 < m) (a b : c.B) (h1 : m • emb c x a ∈ c.D.Λ)
    (h2 : m • emb c x b ∈ c.D.Λ) :
    ∃ k : ℤ, (m : ℚ) * (q * frm c β a b) - m * (q' * frm c β' (γ * a) (γ * b)) = k := by
  have t : ∀ a, m • emb c x a ∈ c.D.Λ → m • emb c x' (γ * a) ∈ c.D.Λ ∧ m • ex (J a) = 0 := fun a h => by
    have h3 : ex (J (rB c m * a)) = 0 := (P.ker _).2 (by rwa [emb_ratScalar_natCast_mul])
    refine ⟨?_, by rw [← map_nsmul, ← map_nsmul, ← ratScalar_natCast_mul, h3]⟩
    rw [← hγ, ← mul_assoc, ← Algebra.commutes, mul_assoc] at h3
    rw [← emb_ratScalar_natCast_mul]
    exact (P'.ker _).1 h3
  have W1 := P.weil m a b hm h1 h2
  have W2 := P'.weil m (γ * a) (γ * b) hm (t a h1).1 (t b h2).1
  rw [hγ, hγ] at W2
  have e := (Lvc.W.existsUnique_weilPairing_value O.inv hm (t a h1).2 (t b h2).2).unique W1 W2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  refine ⟨k, ?_⟩
  have h2π : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hk' : (((m * (q * frm c β a b) : ℚ)) : ℂ) = ((m * (q' * frm c β' (γ * a) (γ * b)) : ℚ) : ℂ) + k := by
    apply mul_left_cancel₀ h2π
    rw [hk]; ring
  have hk2 : ((m * (q * frm c β a b) : ℚ)) = (m * (q' * frm c β' (γ * a) (γ * b)) : ℚ) + k := by
    exact_mod_cast hk'
  rw [hk2]; ring
end
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
export _root_.UnitaryShimuraModels.PeriodMap₃ (zero_of_div)
open AbS
variable {c : TwistedCommonSetting}
theorem frm_eq {i : Lev c.D} {O : AbelianVarietyWithLevel c i} {d : O.X.Lie} {ex : d.V →+ O.X.P ℂ} {β β' : c.B} {x x' : AdelicTowerGroup c}
    {J J' : c.B →+ d.V} {q q' : ℚ} (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') {γ : c.Bˣ}
    (hγ : ∀ y, J' (γ * y) = J y) (y y' : c.B) :
    q * frm c β y y' = q' * frm c β' (γ * y) (γ * y') := by
  obtain ⟨n₁, hn₁, h₁⟩ := c.D.tors (emb c x y)
  obtain ⟨n₂, hn₂, h₂⟩ := c.D.tors (emb c x y')
  set n := n₁ * n₂ with hnn
  have hn : 0 < n := Nat.mul_pos hn₁ hn₂
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have a1 : n • emb c x y ∈ c.D.Λ := by
    rw [hnn, mul_nsmul]; exact nsmul_mem h₁ _
  have a2 : n • emb c x y' ∈ c.D.Λ := by
    rw [hnn, mul_comm, mul_nsmul]; exact nsmul_mem h₂ _
  set D := q * frm c β y y' - q' * frm c β' (γ * y) (γ * y') with hD
  have hz := zero_of_div (((n : ℚ) ^ 2 * D : ℚ) : ℝ) (fun m hm => by
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hs : ∀ z : c.B, m • emb c x (rB c ((n : ℚ) / m) * z) = n • emb c x z := fun z => by
      rw [← emb_ratScalar_natCast_mul, ← mul_assoc, ratScalar_mul_ratScalar, mul_div_cancel₀ _ hmq, emb_ratScalar_natCast_mul]
    obtain ⟨k, hk⟩ := weil_step P P' hγ m hm (rB c ((n : ℚ) / m) * y) (rB c ((n : ℚ) / m) * y')
      (by rw [hs]; exact a1) (by rw [hs]; exact a2)
    rw [mul_ratScalar_mul_left_comm, mul_ratScalar_mul_left_comm, traceForm_ratScalar_mul_left, traceForm_ratScalar_mul_right, traceForm_ratScalar_mul_left, traceForm_ratScalar_mul_right] at hk
    refine ⟨k, ?_⟩
    have : (n : ℚ) ^ 2 * D / m = k := by
      rw [← hk, hD]; field_simp
    exact_mod_cast this)
  have hz' : (n : ℚ) ^ 2 * D = 0 := by exact_mod_cast hz
  have hD0 : D = 0 := (mul_eq_zero.1 hz').resolve_left (pow_ne_zero _ hnq)
  exact sub_eq_zero.1 hD0
theorem beta_eq {β β' : c.B} {q q' : ℚ} (hq : q ≠ 0) {γ : c.Bˣ}
    (h : ∀ y y', q * frm c β y y' = q' * frm c β' (γ * y) (γ * y')) :
    β = algebraMap c.k c.B ((q' / q : ℚ) : c.k) * (star (γ : c.B) * β' * γ) := by
  set w := star (γ : c.B) * β' * γ with hw
  set T := algebraMap c.k c.B c.b.ξ * (rB c q * β + rB c (-q') * w) with hT
  have hT0 : ∀ y', trQ c.k (T * y') = 0 := fun y' => by
    have e : T * y' = rB c q * (algebraMap c.k c.B c.b.ξ * (star (1 : c.B) * β * y')) +
        rB c (-q') * (algebraMap c.k c.B c.b.ξ * (star ((γ : c.B) * 1) * β' * (γ * y'))) := by
      rw [hT, hw, mul_add, add_mul, star_one, one_mul, mul_one, mul_ratScalar_mul_left_comm, mul_ratScalar_mul_left_comm]
      simp only [mul_assoc]
    have h1 := h 1 y'
    rw [e, rationalTrace_add, rationalTrace_ratCast_mul₂, rationalTrace_ratCast_mul₂]
    simp only [frm] at h1
    rw [h1]; ring
  have hT1 : T = 0 := by
    by_contra hne
    have := hT0 T⁻¹
    rw [mul_inv_cancel₀ hne] at this
    exact ratTrace_one_ne_zero this
  have hξ : algebraMap c.k c.B c.b.ξ ≠ 0 := by
    simpa using c.b.ξ_ne
  have h2 := (mul_eq_zero.1 hT1).resolve_left hξ
  have hqq : rB c q⁻¹ * rB c q = 1 := by rw [ratScalar_mul_ratScalar, inv_mul_cancel₀ hq, ratScalar_one]
  have h3 : rB c q * β = rB c q' * w := by
    have : rB c (-q') = - rB c q' := by simp [rB]
    rw [this, neg_mul] at h2
    exact add_neg_eq_zero.1 h2
  calc β = rB c q⁻¹ * (rB c q * β) := by rw [← mul_assoc, hqq, one_mul]
    _ = rB c (q' / q) * w := by rw [h3, ← mul_assoc, ratScalar_mul_ratScalar, div_eq_inv_mul]
theorem periodMap_first_statement_holds : Cmp := by
  intro c i O d ex τ₀ τ' J J' q q' κ' P Q
  obtain ⟨γ, hγ⟩ := exists_gamma P Q.toPr0
  have hβ := beta_eq P.lat.ne (frm_eq P Q.toPr0 hγ)
  have hr := pos_of_sign τ₀ τ' γ (q' / q) hβ
  obtain ⟨ν, s⟩ := τ₀.sim
  obtain ⟨ν', s'⟩ := τ'.sim
  refine ⟨γ, q' / q, eq1_of γ _ hr hβ s s' P.lat Q.lat (fun y => ?_) (fun j y y' h1 h2 => ?_) (fun j y y' h1 h2 => ?_), hγ⟩
  · rw [← P.ker, ← Q.ker, hγ]
  · refine (Q.ker _).1 ?_
    rw [map_sub, map_sub, hγ, sub_eq_zero]
    exact Subtype.ext ((P.P j y h1).trans (Q.P j y' h2).symm)
  · refine (Q.ker _).1 ?_
    rw [map_sub, map_sub, hγ, sub_eq_zero]
    exact Subtype.ext ((P.Q j y h1).trans (Q.Q j y' h2).symm)
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace TwistedShimuraGeometry.ComplexPointPresentation
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : TwistedCommonSetting}
theorem countable_k (c : TwistedCommonSetting) : Countable c.k :=
  (Module.finBasis ℚ c.k).equivFun.injective.countable
theorem countable_B (c : TwistedCommonSetting) : Countable c.B := by
  have := countable_k c
  exact (Module.finBasis c.k c.B).equivFun.injective.countable
instance instFiniteDimensionalRatB (c : TwistedCommonSetting) : FiniteDimensional ℚ c.B := Module.Finite.trans c.k c.B
def rationalLattice (x : AdelicTowerGroup c) : Submodule ℤ c.B :=
  AddSubgroup.toIntSubmodule ((c.D.Λ.toAddSubgroup).comap (embeddingAddHom x))
theorem mem_rationalLattice {x : AdelicTowerGroup c} {y : c.B} : y ∈ rationalLattice x ↔ emb c x y ∈ c.D.Λ := Iff.rfl
def traceFormLeft (β y : c.B) : c.B →+ ℚ where
  toFun b := frm c β b y
  map_zero' := by simp [frm, trQ]
  map_add' a b := frm_add_left β a b y
def traceFormRight₂ (β b : c.B) : c.B →+ ℚ where
  toFun y := frm c β b y
  map_zero' := by simp [frm, trQ]
  map_add' y z := frm_add_right β y z b
theorem frm_nondeg {β y : c.B} (hβ : β ≠ 0) (hy : y ≠ 0) : ∃ b, frm c β b y ≠ 0 := by
  have hξ : algebraMap c.k c.B c.b.ξ ≠ 0 := by simpa using c.b.ξ_ne
  have hby : β * y ≠ 0 := mul_ne_zero hβ hy
  refine ⟨star ((algebraMap c.k c.B c.b.ξ)⁻¹ * (β * y)⁻¹), ?_⟩
  have : algebraMap c.k c.B c.b.ξ * (star (star ((algebraMap c.k c.B c.b.ξ)⁻¹ * (β * y)⁻¹)) * β * y) = 1 := by
    rw [star_star, mul_assoc _ β y, mul_assoc, inv_mul_cancel₀ hby, mul_one, mul_inv_cancel₀ hξ]
  rw [frm, this]
  exact ratTrace_one_ne_zero
theorem lat_fg {β : c.B} {x : AdelicTowerGroup c} {q : ℚ} (hβ : β ≠ 0) (L : Lat c β x q) : (rationalLattice x).FG := by
  have e := Module.finBasis ℚ c.B
  set n := Module.finrank ℚ c.B
  choose m hm hmΛ using fun i => c.D.tors (emb c x (e i))
  let b : Fin n → c.B := fun i => rB c (m i) * e i
  have hb : ∀ i, b i ∈ rationalLattice x := fun i => by
    rw [mem_rationalLattice, emb_ratScalar_natCast_mul]; exact hmΛ i
  let g : c.B →+ (Fin n → ℚ) :=
    { toFun := fun y i => q * frm c β (b i) y
      map_zero' := by ext i; have := (traceFormRight₂ β (b i)).map_zero; simp only [traceFormRight₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this; simp [this]
      map_add' := fun y z => by ext i; simp [frm_add_right, mul_add] }
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun y h0 => by
    by_contra hy
    obtain ⟨b', hb'⟩ := frm_nondeg hβ hy
    have h1 : ∀ i, frm c β (e i) y = 0 := fun i => by
      have h2 := congrFun h0 i
      have h3 : q * frm c β (b i) y = 0 := h2
      rw [traceForm_ratScalar_mul_left] at h3
      have hmi : ((m i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (hm i).ne'
      exact ((mul_eq_zero.1 h3).resolve_left L.ne |> mul_eq_zero.1).resolve_left hmi
    have h4 : (traceFormLeft β y).toRatLinearMap = 0 := e.ext fun i => h1 i
    exact hb' (congrArg (fun f => f b') h4)
  let cst : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) := ((Int.castAddHom ℚ).toIntLinearMap).compLeft (Fin n)
  let Z := LinearMap.range cst
  have hZ : ∀ y ∈ rationalLattice x, g.toIntLinearMap y ∈ Z := fun y hy => by
    choose k hk using fun i => L.int (b i) y (hb i) hy
    exact ⟨k, funext fun i => (hk i).symm⟩
  let ρ : rationalLattice x →ₗ[ℤ] Z := (g.toIntLinearMap.domRestrict (rationalLattice x)).codRestrict Z fun y => hZ y.1 y.2
  have hρ : Function.Injective ρ := fun y z h => Subtype.ext (hg (congrArg Subtype.val h))
  have := Module.Finite.of_injective ρ hρ
  exact Module.Finite.iff_fg.1 this
theorem cnt_pt {x x' : AdelicTowerGroup c} (hΛ : ∀ y, emb c x y ∈ c.D.Λ ↔ emb c x' y ∈ c.D.Λ) {e : c.D.V} {Y y y' : c.B}
    (a : e - emb c x Y ∈ c.D.Λ) (b : e - emb c x' Y ∈ c.D.Λ) (h1 : emb c x y - e ∈ c.D.Λ)
    (h2 : emb c x' y' - e ∈ c.D.Λ) : emb c x' (y - y') ∈ c.D.Λ := by
  have h3 : emb c x (y - Y) ∈ c.D.Λ := by
    have := c.D.Λ.add_mem h1 a
    rw [sub_add_sub_cancel] at this
    rw [← embeddingAddHom_apply, map_sub]; exact this
  have h4 := c.D.Λ.sub_mem (c.D.Λ.add_mem ((hΛ _).1 h3) (neg_mem' b)) h2
  have e1 : emb c x' (y - Y) + (emb c x' Y - e) - (emb c x' y' - e) = emb c x' (y - y') := by
    rw [← embeddingAddHom_apply, ← embeddingAddHom_apply, ← embeddingAddHom_apply, ← embeddingAddHom_apply, map_sub, map_sub]; abel
  rwa [e1] at h4
theorem auxiliary_statement_holds₃ : Cnt := by
  intro c i hq
  choose q L using hq
  have := countable_B c
  have hfg : ∀ τ : c.Tri, (rationalLattice τ.x).FG := fun τ => lat_fg τ.β.ne_zero (L τ)
  choose G hG using hfg
  choose Y hY using fun (τ : c.Tri) j => (L τ).dens ((i.n : ℚ)⁻¹ • c.D.e j)
  choose Y' hY' using fun (τ : c.Tri) s => (L τ).dens (i.x s)
  refine ⟨c.B × Finset c.B × (Fin (2 * c.D.g) → c.B) × (Fin i.r → c.B), inferInstance,
    fun τ => ((τ.β : c.B), G τ, Y τ, Y' τ), fun τ τ' h => ?_⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨hβ, h1, h2, h3⟩ := h
  have hL : rationalLattice τ.x = rationalLattice τ'.x := by rw [← hG, ← hG, h1]
  have hΛ : ∀ y, emb c τ.x y ∈ c.D.Λ ↔ emb c τ'.x y ∈ c.D.Λ := fun y => by
    rw [← mem_rationalLattice, hL, mem_rationalLattice]
  obtain ⟨ν, s⟩ := τ.sim
  obtain ⟨ν', s'⟩ := τ'.sim
  refine ⟨1, 1, eq1_of 1 1 one_pos (by simp [hβ]) s s' (L τ) (L τ') (fun y => by simpa using hΛ y)
    (fun j y y' a b => ?_) (fun j y y' a b => ?_)⟩
  · have := cnt_pt hΛ (hY τ j) (by rw [congrFun h2 j]; exact hY τ' j) a b
    simpa using this
  · have := cnt_pt hΛ (hY' τ j) (by rw [congrFun h3 j]; exact hY' τ' j) a b
    simpa using this
end TwistedShimuraGeometry.ComplexPointPresentation

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Entry LevelStructureCalculus ModuliObjectBaseChange UniformisationInFamilies RelCalc)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.ComplexPointPresentation in
open _root_.UnitaryShimuraModels.PeriodMap₃ hiding At Cmp comparison_holds₂ Cnt auxiliary_statement_holds₃ Disc periodDiscreteness_holds IsEquivalentThrough Fib Fr HasFrameDeterminant₂ GG FiniteAdelicUnitGroupData IsSameLevelPoint HasHolomorphicLift₂ Hy TripleClasses₂ J_div addHom_inv_natCast_mul Lat AbelianVarietyWithLevel₂ One one_holds₂ IsPeriodPresentation Pr0 PresentationTransport presentationTransport_holds₂ PresentationIsomorphism presentationIsomorphism_holds₂ PresentationOfUniformisation presentationOfUniformisation_holds exists_isPeriodPresentation_of_uniformisation NegTransposeInverseForm dotProduct_negTransposeInverseForm PeriodMapSetting₂ SpanPsi spanPsi_holds aB aC aC' at_fr baseChange_of_localBaseChange_complex beta_eq chart_ex cls cnt_pt countable_B countable_k dv eV_emb emb embeddingAddHom₂ adelicInvMulAddHom invMulAddMonoidHom₂ embeddingAddHom_apply₂ embNsmul emb_add emb_gam emb_mul emb_nsmul embedding_ratScalar_mul emb_rat emb_tors eq1_of exists_gamma fac presentationTransition₂ presentationTransition_mul_order₂ presentationTransition_mul_right₂ apply_presentationTransition₂ fam exists_continuous_period_fibres exists_isLatticePresentation_family₂ smul_sub_mem_lattice exists_hasFrameDeterminant₂ exists_frame_matrix_of_isPeriodPresentation fr_at fr_gam fr_hol fr_of frm traceFormLeftAddHom traceFormRightAddHom frm_add_left frm_add_right frm_eq frm_ne frm_nondeg traceForm_ratScalar_mul_left₂ traceForm_ratScalar_mul_right₂ frm_scale herm herm_inv isSameLevelPoint_iff hol hom_of instCharZeroB instFiniteDimensionalRatB exists_iso_of_localBaseChange_id kap_mem preimageLattice lat_fg loc lor mem_preimageLattice mkT exists_localBaseChange_of_point comp_eq_point_of_localBaseChange neg_iff neg_mem' neg_rel ob obP one_tmul_rat over_rho perEx pos_of_sign pres psi_inv_mul psi_mul_inv psi_rat psi_rel psi_star ratToRatAdele rB mul_ratScalar_mul_comm ratScalar_mul ratScalar_natCast_mul₂ ratScalar_one₂ eq_one_of_rationalUnit_eq_one sim_h smul_emb nsmul_smul_comm₂ star_ratScalar₂ str_eq taut three_le torsion_family_eq_of_connected tr rationalTrace_map_add rationalTrace_one_ne_zero₃ rationalTrace_map_one_ne_zero rationalTrace_ratScalar_mul tr_fix tr_mulVec uu uu_mkT uu_ne_zero uu_mem_neg uu_eq_smul_of_conj vecMul_cancel vv star_vv_vecMul triple_vector_apply_eq weil_step in
theorem period_exists_of_uniformisation (per : UniformisationInFamilies) (uniformisationExists₄ : UniformisationExists) (unsurj : UniformisationSurjective₂) (uniff : UniformisationRelIffHom) (ent : Entry) (lv : LevelStructureCalculus)
    (rc : RelCalc) (ob : ModuliObjectBaseChange) : PerEx :=
  perEx ⟨exponentialCalculus_holds, presentationIsomorphism_holds, uniformizationPresentation_holds, periodMap_first_statement_holds, auxiliary_statement_holds₃, one_holds₂, discreteness_holds, span_psi_holds, presentationTransport_holds, continuousFamilyCalculus_holds, torsion_continuity,
    weilPairing_continuity, chart_localisation_holds, shrink_holds, vector_normalisation, matrix_det_normalisation, projective_free_after_localisation, per, uniformisationExists₄, unsurj, uniff, ent, lv, rc, ob⟩
end TwistedShimuraGeometry

end
end HilbertGaloisRepresentation
end
end
