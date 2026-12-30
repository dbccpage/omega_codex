import Gln.AnabelianGeometry.PadicSection.RationalPoint.ConfigurationDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.FiniteLevels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.FixedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.CyclotomicCharacter

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Config
open Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen)
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily Eps NuO Ine FixesMaxProPUnramifiedExtension)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {M Ω L : Type} [Field M] [Algebra (Qb p) M] [Field Ω] [Algebra M Ω]
  [Field L] [Algebra L M] [Algebra L Ω] [IsScalarTower L M Ω] {res : (Ω ≃ₐ[L] Ω) →* padicAbsGaloisGroup p}

theorem continuous_cyclotomic (Γ : Subgroup (padicAbsGaloisGroup p)) : Continuous (cyclotomic Γ) :=
  (cyclotomicCharacter.continuous p ℚ_[p] (Qb p)).comp continuous_subtype_val

theorem profinite_of_isClosed {G : Type} [Group G] [TopologicalSpace G] [Pf G] {H : Subgroup G}
    (h : IsClosed (H : Set G)) : Pf H :=
  have : CompactSpace H := isCompact_iff_compactSpace.1 h.isCompact
  {}

theorem profinite_of_isOpen {Γ : Subgroup (padicAbsGaloisGroup p)} (h : IsOpen (Γ : Set (padicAbsGaloisGroup p))) : Pf Γ :=
  have : Pf (padicAbsGaloisGroup p) := {}
  profinite_of_isClosed (Γ.isClosed_of_isOpen h)

theorem index_ne_zero_of_isOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {H : Subgroup G} (h : IsOpen (H : Set G)) : H.index ≠ 0 :=
  have := H.quotient_finite_of_isOpen h
  H.index_ne_zero_of_finite

theorem IsModel.cyclotomic_eq [IsAlgClosure M Ω] (h : IsModel M res) (γ : Ω ≃ₐ[L] Ω) :
    padicCyclotomicChar (res γ) = cy p L Ω γ :=
  have := IsAlgClosure.isAlgClosed M (K := Ω)
  padicCyclotomicChar_eq_of_compatible p ((algebraMap M Ω).comp (algebraMap (Qb p) M)) γ _ (h.apply_const γ)

theorem IsModel.exists_not_isOfFinOrder (h : IsModel M res) :
    ∃ γ, ¬ IsOfFinOrder (padicCyclotomicChar (res γ)) := by
  obtain ⟨σ, hσ⟩ := AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B.exists_cyclotomic_eq_one_add_p (p := p)
  replace hσ : (padicCyclotomicChar σ.1 : ℤ_[p]) = 1 + p := hσ
  obtain ⟨m, hm, -, γ, hγ⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (index_ne_zero_of_isOpen h.isOpen) σ.1
  refine ⟨γ, fun hfin => ?_⟩
  rw [hγ, map_pow] at hfin
  obtain ⟨n, hn, hpow⟩ := (hfin.of_pow hm.ne').exists_pow_eq_one
  have hval := congrArg Units.val hpow
  rw [Units.val_pow_eq_pow_val, hσ, Units.val_one] at hval
  have hnat : (1 + p) ^ n = 1 := by exact_mod_cast hval
  exact (Nat.one_lt_pow hn.ne' (Nat.lt_add_of_pos_right (Fact.out : p.Prime).pos)).ne' hnat

variable [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] [IsAlgClosure M Ω] [IsGalois L Ω] [Normal L M]

theorem IsModel.exists_stabilizer (h : IsModel M res) (η : Place (Qb p) M) :
    ∃ H : Subgroup (Ω ≃ₐ[L] Ω), IsOpen (H : Set (Ω ≃ₐ[L] Ω)) ∧ ∀ γ, γ ∈ H ↔ FixesPlace γ η := by
  let H : Subgroup (Ω ≃ₐ[L] Ω) :=
    { carrier := {γ | FixesPlace γ η}
      one_mem' := fun z z' e => by rw [(algebraMap M Ω).injective e]
      mul_mem' := fun ha hb => carriesPlace_mul (C := h.fields) hb ha
      inv_mem' := fun ha => carriesPlace_inv (C := h.fields) ha }
  refine ⟨H, H.isOpen_of_mem_nhds (g := 1) ?_, fun _ => .rfl⟩
  have near (z : M) : ∀ᶠ γ : Ω ≃ₐ[L] Ω in nhds 1, γ (algebraMap M Ω z) = algebraMap M Ω z :=
    (AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq _ _).mem_nhds rfl
  obtain ⟨z, hz⟩ : ∃ z, z ∉ η.1 := not_forall.1 fun hz => η.2.2 (eq_top_iff.2 fun z _ => hz z)
  have sep (W : Place (Qb p) M) : ∃ y : M, (y ∈ η.1 ↔ y ∈ W.1) → η = W := by
    by_contra! hW
    exact (hW 0).2 (Subtype.ext (SetLike.ext fun y => (hW y).1))
  choose y hy using sep
  filter_upwards [near z,
    (AbsoluteGrothendieck.ClassGroupPTorsion.C.finite_setOf_poles₃ (k := Qb p) z).eventually_all.2 fun W _ => near (y W)] with γ hγz hγy
  obtain ⟨W, hW⟩ := exists_carriesPlace₂ (C := h.fields) γ η
  obtain rfl := hy W (hW _ _ (hγy W fun hzW => hz ((hW z z hγz).2 hzW)))
  exact hW

theorem IsModel.exists_baseChange (h : IsModel M res) (η : Place (Qb p) M) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra L' M) (_ : Algebra L' Ω) (_ : IsScalarTower L' M Ω)
      (_ : IsGalois L' Ω) (_ : Normal L' M) (ρ : (Ω ≃ₐ[L'] Ω) →* (Ω ≃ₐ[L] Ω)), Continuous ρ ∧
      (∀ γ z, ρ γ z = γ z) ∧ IsModel M (res.comp ρ) ∧ ∀ γ, γ ∈ ρ.range ↔ FixesPlace γ η := by
  obtain ⟨H, hopen, hH⟩ := h.exists_stabilizer η
  have hclosed := H.isClosed_of_isOpen hopen
  obtain ⟨L', hL'⟩ : ∃ L' : IntermediateField L M,
      ∀ z, z ∈ L' ↔ algebraMap M Ω z ∈ IntermediateField.fixedField H :=
    ⟨(IntermediateField.fixedField H).comap (IsScalarTower.toAlgHom L M Ω), fun _ => .rfl⟩
  have : IsGalois L' Ω := .tower_top_of_isGalois L L' Ω
  have : IsGalois M Ω := .tower_top_of_isGalois L M Ω
  let ρ : (Ω ≃ₐ[L'] Ω) →* (Ω ≃ₐ[L] Ω) := .mk' (·.restrictScalars L) fun _ _ => rfl
  have hρ : Continuous ρ := AbsoluteGrothendieck.CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun γ z => (AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq z (γ z)).mem_nhds rfl
  have hrange : ρ.range = H := by
    refine le_antisymm ?_ fun γ hγ =>
      ⟨.ofRingEquiv (f := γ.toRingEquiv) fun z => (hL' z).1 z.2 ⟨γ, hγ⟩, rfl⟩
    rintro _ ⟨γ, rfl⟩
    refine (InfiniteGalois.fixingSubgroup_fixedField ⟨H, hclosed⟩).le
      ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
    obtain ⟨z, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) x).2 fun δ =>
      hx ⟨δ.restrictScalars L, (hH _).2 fun z z' e => by
        rw [(algebraMap M Ω).injective ((δ.commutes z).symm.trans e)]⟩
    exact γ.commutes ⟨z, (hL' z).2 hx⟩
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    .tower_top_of_normal L L' M, ρ, hρ, fun _ _ => rfl,
    ⟨h.continuous.comp hρ, ?_, fun γ => h.apply_const (ρ γ), fun γ => ?_⟩, hrange ▸ hH⟩
  · rw [MonoidHom.range_comp, hrange]
    have : (H.map res).FiniteIndex := ⟨by
      rw [Subgroup.index_map]
      exact mul_ne_zero (index_ne_zero_of_isOpen (Subgroup.isOpen_mono le_sup_left hopen))
        (index_ne_zero_of_isOpen h.isOpen)⟩
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (hclosed.isCompact.image h.continuous).isClosed
  · exact (h.eq_one_iff (ρ γ)).trans
      (exists_congr fun δ => (AlgEquiv.restrictScalars_injective L).eq_iff (a := δ.restrictScalars L'))

end MainClauses.AnabelianReciprocity.PadicSection.Point.Config
