import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing NumberField
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace SpecialisationMapLemmas
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}
  {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {s : 𝓞 k →+* 𝒪} {t : ℕ} {B : DiscreteValuationSubring 𝒪 s}
  {p : InfiniteLevelPoint₂ D (𝒪.subtype.comp s)}

@[reducible] def alg (B : DiscreteValuationSubring 𝒪 s) : Algebra B.O 𝒪 := B.inc.toAlgebra
attribute [local instance] alg

theorem spec_map_subtype_comp (B : DiscreteValuationSubring 𝒪 s) : spm 𝒪.subtype ≫ spm (algebraMap B.O 𝒪) = spm (algebraMap Ω Ω) ≫ spm B.O.subtype := by
  rw [← specMap_comp₂₄, ← specMap_comp₂₄]
  congr 1
  ext x
  exact B.inc_val x

theorem spec_map_residue_comp (B : DiscreteValuationSubring 𝒪 s) : spm (residue 𝒪) ≫ spm (algebraMap B.O 𝒪) =
    spm (algebraMap (ResidueField 𝒪) (ResidueField 𝒪)) ≫ spm ((residue 𝒪).comp B.inc) := by
  rw [← specMap_comp₂₄, ← specMap_comp₂₄]

theorem spec_map_residueField_comp (B : DiscreteValuationSubring 𝒪 s) : 𝟙 _ ≫ spm (algebraMap B.O (ResidueField 𝒪)) =
    spm (algebraMap (ResidueField 𝒪) (ResidueField 𝒪)) ≫ spm ((residue 𝒪).comp B.inc) := by
  rw [Category.id_comp, ← specMap_comp₂₄]
  rfl

variable (M : IntegralPointModel B t p)

def IsGenericFibreOfPoint (a : M.u.X.P 𝒪) (x : p.X.P Ω) : Prop := IsRestrictionOfPoint M.gA (spm 𝒪.subtype) a x
def IsSpecialFibreOfPoint (a : M.u.X.P 𝒪) (x : M.v.X.P (ResidueField 𝒪)) : Prop := IsRestrictionOfPoint M.gv (spm (residue 𝒪)) a x
def SameResiduePoint (a : M.u.X.P (ResidueField 𝒪)) (x : M.v.X.P (ResidueField 𝒪)) : Prop := IsRestrictionOfPoint M.gv (𝟙 _) a x

variable {M}
theorem gen_inj {a b : M.u.X.P 𝒪} (h : spm 𝒪.subtype ≫ a.1 = spm 𝒪.subtype ≫ b.1) : a = b := by
  haveI : IsDominant (spm 𝒪.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical 𝒪.subtype).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective]; exact bot_le)⟩
  haveI : IsProper M.u.X.f := M.u.X.bundle.proper
  exact Subtype.ext (ext_of_isDominant_of_isSeparated M.u.X.f (a.2.trans b.2.symm) (spm 𝒪.subtype) h)

theorem generic_point_lift_unique {a b : M.u.X.P 𝒪} {x : p.X.P Ω} (ha : IsGenericFibreOfPoint M a x) (hb : IsGenericFibreOfPoint M b x) : a = b :=
  gen_inj (ha.trans hb.symm)
theorem generic_point_zero : IsGenericFibreOfPoint M 0 0 := IsRestrictionOfPoint.zero M.bc (spec_map_subtype_comp B)
theorem reduction_point_zero : IsSpecialFibreOfPoint M 0 0 := IsRestrictionOfPoint.zero M.bcv.1 (spec_map_residue_comp B)
theorem rk_zero : SameResiduePoint M 0 0 := IsRestrictionOfPoint.zero M.bcv.1 (spec_map_residueField_comp B)
theorem generic_point_nsmul {a : M.u.X.P 𝒪} {x : p.X.P Ω} (h : IsGenericFibreOfPoint M a x) (n : ℕ) : IsGenericFibreOfPoint M (n • a) (n • x) :=
  IsRestrictionOfPoint.nsmul M.bc (spec_map_subtype_comp B) h n
theorem rk_nsmul {a : M.u.X.P (ResidueField 𝒪)} {x : M.v.X.P (ResidueField 𝒪)} (h : SameResiduePoint M a x) (n : ℕ) :
    SameResiduePoint M (n • a) (n • x) := IsRestrictionOfPoint.nsmul M.bcv.1 (spec_map_residueField_comp B) h n
theorem generic_point_act {a : M.u.X.P 𝒪} {x : p.X.P Ω} (b : D.O) (h : IsGenericFibreOfPoint M a x) :
    IsGenericFibreOfPoint M (orderActionOnPoints M.u.i b a) (orderActionOnPoints p.i b x) := IsRestrictionOfPoint.hom (M.lin b) h
theorem reduction_point_act {a : M.u.X.P 𝒪} {x : M.v.X.P (ResidueField 𝒪)} (b : D.O) (h : IsSpecialFibreOfPoint M a x) :
    IsSpecialFibreOfPoint M (orderActionOnPoints M.u.i b a) (orderActionOnPoints M.v.i b x) := IsRestrictionOfPoint.hom (M.bcv.2.1 b) h
theorem rk_act {a : M.u.X.P (ResidueField 𝒪)} {x : M.v.X.P (ResidueField 𝒪)} (b : D.O) (h : SameResiduePoint M a x) :
    SameResiduePoint M (orderActionOnPoints M.u.i b a) (orderActionOnPoints M.v.i b x) := IsRestrictionOfPoint.hom (M.bcv.2.1 b) h
theorem rk_inj {a b : M.u.X.P (ResidueField 𝒪)} {x : M.v.X.P (ResidueField 𝒪)} (ha : SameResiduePoint M a x) (hb : SameResiduePoint M b x) :
    a = b := by
  have h : 𝟙 _ ≫ a.1 = 𝟙 _ ≫ b.1 := Eq.trans ha hb.symm
  exact Subtype.ext (by simpa using h)

variable (M) in
theorem lift_y (y : D.V) : ∃ a, IsGenericFibreOfPoint M a (p.μ.η y) ∧ IsSpecialFibreOfPoint M a (M.sp y) := by
  obtain ⟨z, h1, h2, h3⟩ := M.specialisation_spec y
  exact ⟨⟨z, h1⟩, h2, h3⟩

variable (M) in
theorem specialization_smul (b : D.O) (y : D.V) : M.sp (b • y) = orderActionOnPoints M.v.i b (M.sp y) := by
  obtain ⟨a, h1, h2⟩ := lift_y M y
  obtain ⟨a', h3, h4⟩ := lift_y M (b • y)
  have h5 : IsGenericFibreOfPoint M (orderActionOnPoints M.u.i b a) (p.μ.η (b • y)) := by rw [p.μ.lin]; exact generic_point_act b h1
  have h6 : a' = orderActionOnPoints M.u.i b a := generic_point_lift_unique h3 h5
  rw [h6] at h4
  exact IsRestrictionOfPoint.uniq M.bcv.1 h4 (reduction_point_act b h2)

variable (M) in
theorem specialization_eq_zero_of_mem_lattice (y : D.V) (hy : y ∈ D.Λ) : M.sp y = 0 := by
  obtain ⟨a, h1, h2⟩ := lift_y M y
  rw [(p.μ.ker y).2 hy] at h1
  have h3 : a = 0 := generic_point_lift_unique h1 generic_point_zero
  rw [h3] at h2
  exact IsRestrictionOfPoint.uniq M.bcv.1 h2 reduction_point_zero

variable (M) in
theorem toK (x : M.v.X.P (ResidueField 𝒪)) : ∃ a, SameResiduePoint M a x := by
  have h : (x.1 ≫ M.gv) ≫ M.u.X.f = spm (algebraMap B.O (ResidueField 𝒪)) := by
    rw [Category.assoc, M.bcv.1.pb.w, ← Category.assoc, x.2]
    simpa using (spec_map_residueField_comp B).symm
  exact ⟨⟨x.1 ≫ M.gv, h⟩, Category.id_comp _⟩

theorem reduction_point_of_map_eq {a : M.u.X.P 𝒪} {x : M.v.X.P (ResidueField 𝒪)} {a₀ : M.u.X.P (ResidueField 𝒪)} (hk : SameResiduePoint M a₀ x)
    (hm : P.map M.u.X (IsScalarTower.toAlgHom B.O 𝒪 (ResidueField 𝒪)) a = a₀) : IsSpecialFibreOfPoint M a x := by
  have h1 : spm (residue 𝒪) ≫ a.1 = a₀.1 := congrArg Subtype.val hm
  have h2 : 𝟙 _ ≫ a₀.1 = x.1 ≫ M.gv := hk
  rw [Category.id_comp] at h2
  exact h1.trans h2

theorem map_eq_zero_of_reduction_point {a : M.u.X.P 𝒪} (hk : IsSpecialFibreOfPoint M a 0) :
    P.map M.u.X (IsScalarTower.toAlgHom B.O 𝒪 (ResidueField 𝒪)) a = 0 := by
  have h0 : SameResiduePoint M 0 0 := rk_zero
  have h1 : spm (residue 𝒪) ≫ a.1 = _ := hk
  have h2 : 𝟙 _ ≫ (0 : M.u.X.P (ResidueField 𝒪)).1 = _ := h0
  rw [Category.id_comp] at h2
  exact Subtype.ext (h1.trans h2.symm)

theorem exists_lift_reduction_point [IsAlgClosed Ω] {S : ∀ (T : Type) [CommRing T] [Algebra B.O T], M.u.X.P T → Prop} {n : ℕ}
    (ho : Ord M.u.X S n) {x : M.v.X.P (ResidueField 𝒪)} {a₀ : M.u.X.P (ResidueField 𝒪)} (hk : SameResiduePoint M a₀ x)
    (hS : S _ a₀) : ∃ a, S 𝒪 a ∧ IsSpecialFibreOfPoint M a x := by
  obtain ⟨a, h1, h2⟩ := lift_ord M.u.X 𝒪 S n ho a₀ hS
  exact ⟨a, h1, reduction_point_of_map_eq hk h2⟩

variable (M) in
theorem ex_y (a : M.u.X.P 𝒪) (n : ℕ) (hn : 0 < n) (h : n • a = 0) :
    ∃ y, IsGenericFibreOfPoint M a (p.μ.η y) ∧ IsSpecialFibreOfPoint M a (M.sp y) := by
  obtain ⟨x, hx⟩ := IsRestrictionOfPoint.ex (t' := spm (algebraMap Ω Ω)) M.bc (spec_map_subtype_comp B) a
  have h1 : IsGenericFibreOfPoint M (n • a) (n • x) := generic_point_nsmul hx n
  rw [h] at h1
  have h2 : n • x = 0 := IsRestrictionOfPoint.uniq M.bc h1 generic_point_zero
  obtain ⟨y, hy⟩ := p.μ.surj x n hn h2
  obtain ⟨a', h3, h4⟩ := lift_y M y
  have h5 : a' = a := generic_point_lift_unique h3 (by rw [hy]; exact hx)
  rw [h5] at h3 h4
  exact ⟨y, h3, h4⟩

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing NumberField
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace SpecialisationMapLemmas
attribute [local instance] alg
variable {c : Ctx} {B : c.B} {p : c.P} (M : c.M B p)

theorem lies_over_base_structure_map (c : Ctx) (B : c.B) : c.l.LiesOverPlace₃ B.s₀ := by
  intro x hx
  have h1 := c.ov x hx
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1 ⊢
  intro hu
  apply h1
  have h2 : B.inc (B.s₀ x) = c.s x := DFunLike.congr_fun B.s_eq x
  rw [← h2]
  exact hu.map B.inc

theorem exists_sp_eq_of_tor_one (oc : OrdCalc) (x : M.v.X.P c.κ) (hx : Loc.Tor c.l M.v.i 1 x) :
    ∃ y, (c.l.b₀ : c.D.O) • y ∈ c.D.Λ ∧ c.l.p • y ∈ c.D.Λ ∧ M.sp y = x := by
  have ho := (oc c.k c.D c.w c.l).2.1 1 B.O M.u.X M.u.i
  obtain ⟨a₀, hk⟩ := toK M x
  have h1 : orderActionOnPoints M.u.i ((c.l.b₀ : c.D.O) ^ 1) a₀ = 0 := by
    have := rk_act ((c.l.b₀ : c.D.O) ^ 1) hk
    rw [hx.1] at this
    exact rk_inj this rk_zero
  have h2 : c.l.p ^ 1 • a₀ = 0 := by
    have := rk_nsmul hk (c.l.p ^ 1)
    rw [hx.2] at this
    exact rk_inj this rk_zero
  obtain ⟨a, ha, hr⟩ := exists_lift_reduction_point ho hk ⟨h1, h2⟩
  obtain ⟨y, hg, hrd⟩ := ex_y M a (c.l.p ^ 1) (pow_pos c.l.prime.pos 1) ha.2
  refine ⟨y, ?_, ?_, IsRestrictionOfPoint.uniq M.bcv.1 hrd hr⟩
  · rw [← p.μ.ker, p.μ.lin]
    have h3 := generic_point_act ((c.l.b₀ : c.D.O) ^ 1) hg
    rw [ha.1, pow_one] at h3
    exact IsRestrictionOfPoint.uniq M.bc h3 generic_point_zero
  · rw [← p.μ.ker, map_nsmul]
    have h3 := generic_point_nsmul hg (c.l.p ^ 1)
    rw [ha.2, pow_one] at h3
    exact IsRestrictionOfPoint.uniq M.bc h3 generic_point_zero

theorem exists_specialization_eq_of_torsion₂ (x : M.v.X.P c.κ) (n : ℕ) (hn : 0 < n) (hx : n • x = 0) : ∃ y, M.sp y = x := by
  have hi : IsIsog (n • Hom.id M.u.X) :=
    (isogOf_holds B.O _ M.u.X M.u.X (n • Hom.id M.u.X) (Hom.id M.u.X) n hn (Hom.comp_nsmul_id _ n |>.trans (by rfl))).1
  obtain ⟨d, ho⟩ := ord_ker _ hi
  obtain ⟨a₀, hk⟩ := toK M x
  have h1 : Hom.app (n • Hom.id M.u.X) _ a₀ = 0 := by
    rw [HeckeRelationCalculus.app_nsmul_hom, HeckeRelationCalculus.hom_app_id]
    have := rk_nsmul hk n
    rw [hx] at this
    exact rk_inj this rk_zero
  obtain ⟨a, ha, hr⟩ := exists_lift_reduction_point ho hk h1
  have h2 : n • a = 0 := by
    have := ha
    rwa [HeckeRelationCalculus.app_nsmul_hom, HeckeRelationCalculus.hom_app_id] at this
  obtain ⟨y, hg, hrd⟩ := ex_y M a n hn h2
  exact ⟨y, IsRestrictionOfPoint.uniq M.bcv.1 hrd hr⟩

theorem exists_mult {k : Type} [Field k] [NumberField k] (D : Dat k) (c : D.Z) (hc : c ≠ 0) :
    ∃ (e : D.Z) (n : ℕ), 0 < n ∧ e * c = n := by
  haveI : Module.Finite ℤ D.Z :=
    Module.Finite.of_injective (Subring.center D.O).subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
  obtain ⟨r, hr, e, he⟩ := ((Algebra.IsIntegral.of_finite ℤ D.Z).isIntegral c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hc)
  have he' : (r : D.Z) = c * e := by simpa using he
  have hn : 0 < r.natAbs := Int.natAbs_pos.2 hr
  rcases Int.natAbs_eq r with h | h
  · refine ⟨e, r.natAbs, hn, ?_⟩
    rw [mul_comm, ← he']
    conv_lhs => rw [h]
    simp
  · refine ⟨-e, r.natAbs, hn, ?_⟩
    rw [neg_mul, mul_comm, ← he']
    conv_lhs => rw [h]
    simp

theorem mem_lattice_of_specialization_eq_zero (c₀ : c.D.Z) (hc : c.l.EtC c₀) (y : c.D.V) (hy : (c₀ : c.D.O) • y ∈ c.D.Λ) (h0 : M.sp y = 0) :
    y ∈ c.D.Λ := by
  obtain ⟨d, Dv, hD, hz, -⟩ := M.kott
  have hb := Dv_bijective_of_etC c.l B.s₀ (lies_over_base_structure_map c B) Dv hz c₀ hc
  have hne : c₀ ≠ 0 := by
    rintro rfl
    exact hc.1 (by simp)
  obtain ⟨e, n, hn, hen⟩ := exists_mult c.D c₀ hne
  let φ : Hom M.u.X M.u.X := End.h (M.u.i c₀)
  have hcomp : Hom.comp (End.h (M.u.i e)) φ = n • Hom.id M.u.X := by
    have h1 : M.u.i (e : c.D.O) * M.u.i (c₀ : c.D.O) = n • (1 : End M.u.X) := by
      rw [← map_mul, ← Subring.coe_mul, hen]
      simp
    exact h1
  have hi : IsIsog φ := (isogOf_holds B.O _ _ _ φ _ n hn hcomp).1
  obtain ⟨a, h1, h2⟩ := lift_y M y
  have h3 : Hom.app φ _ a = 0 := by
    have := generic_point_act (c₀ : c.D.O) h1
    rw [← p.μ.lin, (p.μ.ker _).2 hy] at this
    exact generic_point_lift_unique this generic_point_zero
  rw [h0] at h2
  have h4 := map_eq_zero_of_reduction_point h2
  have h5 : a = 0 := ker_inj d d φ hi (Dv c₀) (hD c₀) hb _ a h3 h4
  rw [h5] at h1
  exact (p.μ.ker y).1 (IsRestrictionOfPoint.uniq M.bc h1 generic_point_zero)

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
