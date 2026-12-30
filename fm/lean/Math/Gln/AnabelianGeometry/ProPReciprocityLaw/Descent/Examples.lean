import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Profinite
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Constants
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Converse
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Examples.Curves
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.LocalCurve
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Mochizuki

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open CategoryTheory AlgebraicGeometry Filter Topology AnabelianReciprocityLaw AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Schemes.Join AnabelianReciprocityLaw.Layers.Constants
open Forms.Rigidity Descent Descent.Models

variable {p g : ℕ} {K : Type} [Field K]

namespace Descent.Examples
variable {k : Type} [Field k] [CharZero k] [Algebra K k] {X : Extension K} (M : ProModel p X k)

include M in
theorem isProPGroup : IsProPGroup p X.Δ := fun U =>
  (isPGroup_quotient_iff _).2 <| M.geometricHom_surjective.forall.2 fun s => by
    have := compactSpace_geometric M.C
    obtain ⟨t, ht⟩ : ∃ t, MapClusterPt t atTop fun n : ℕ => s ^ p ^ n := exists_clusterPt_of_compactSpace _
    have one : M.geometricHom t = 1 := Subtype.ext <| (M.eq_one_iff t).2 fun N _ hN => by
      obtain ⟨n, hn⟩ := (isPGroup_quotient_iff _).1 hN s
      refine N.isClosed.mem_of_mapClusterPt ht (eventually_atTop.2 ⟨n, fun m h => ?_⟩)
      rw [← Nat.add_sub_cancel' h, pow_add, pow_mul]
      exact N.toSubgroup.pow_mem hn _
    have hc : Continuous M.geometricHom := (M.continuous.comp continuous_subtype_val).subtype_mk _
    obtain ⟨n, hn⟩ := (ht.frequently ((hc.tendsto' _ _ one).eventually_mem U.mem_nhds_one)).exists
    exact ⟨n, by rwa [← map_pow]⟩

theorem isProSurfaceGroup [Fact p.Prime] [RiemannExistence] {C : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] [GeometricallyConnected C.hom]
    (G : GenericPoint C M.C) : ∃ g : ℕ, SectionsAndComplements.genus C = g ∧ IsProSurfaceGroup p g X.Δ := by
  obtain ⟨κ, _, _, _, _, _⟩ : ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (_ : Algebra κ M.C.Ω),
      IsScalarTower k κ M.C.Ω ∧ IsAlgClosure k κ :=
    ⟨algebraicClosure k M.C.Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have := Algebra.charZero_of_charZero k κ
  have := compactSpace_Δ X
  let j := IsScalarTower.toAlgHom k κ M.C.Ω
  let Φ := compositum M.C κ
  have : IsFunctionField κ Φ := (isFunctionField_iff _ _).2
    ⟨IntermediateField.essFiniteType_iff.2 (fg_compositum M.C κ), trdeg_compositum M.C κ⟩
  refine ⟨genus κ Φ, genus_eq_compositum κ Φ M.C.constants ⟨toCompositum M.C κ, fun _ => rfl⟩
    (IntermediateField.lift_injective _ ?_) ‹_› ‹_› ‹_› G.η G.comp_hom G.isPreimmersion G.isDominant, ?_⟩
  · rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    exact congrArg (IntermediateField.adjoin κ) (Subtype.range_coe (s := (M.C.F : Set M.C.Ω)))
  obtain ⟨Y, _, h, hj⟩ := M.exists_universalCover (isProPGroup M) j
  have fixed (a : Φ) (s) (hs : s ∈ M.C.geometric) : s a.1 = a := apply_eq_of_mem_compositum M.C κ s
    (fun c => (M.C.mem_geometric s).1 hs _ ((Models.isAlgebraic_iff j).2 ⟨c, rfl⟩)) a.2
  obtain ⟨ψ, hψ⟩ := exists_comp_eq (F := Y.E) (algebraMap Φ M.C.Ω) fun a => h.mem_range _ fun s hs _ => fixed a s hs
  let _ := ψ.toAlgebra
  have : IsScalarTower κ Φ Y.E := .of_algebraMap_eq fun c =>
    (algebraMap Y.E M.C.Ω).injective ((hj c).trans (hψ (algebraMap κ Φ c)).symm)
  have : IsGaloisGroup X.Δ Φ Y.E := by
    refine ⟨inferInstance, ⟨fun γ a y => (smul_mul' γ (ψ a) y).trans (congrArg (· * γ • y) ?_)⟩,
      ⟨fun y hy => ⟨⟨algebraMap Y.E _ y, ?_⟩, (algebraMap Y.E M.C.Ω).injective (hψ _)⟩⟩⟩
    · exact (h.forall_smul_eq_iff (y := ψ a)).2 (hψ a ▸ fixed a) γ
    · refine mem_of_forall_apply_eq Φ.toSubfield (fun a : M.C.F => (toCompositum M.C κ a).2) fun s hs =>
        h.forall_smul_eq_iff.1 hy s ((M.C.mem_geometric s).2 fun x hx => hs x ?_)
      obtain ⟨c, rfl⟩ := (Models.isAlgebraic_iff j).1 hx
      exact Φ.algebraMap_mem c
  exact Y.isProSurfaceGroup_of_isGaloisGroup (isProPGroup M) Φ

variable (p) in
theorem exists_kernel {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ I : Subgroup G)
    [Γ.Normal] [hI : I.Normal] (hΓ : IsClosed (Γ : Set G)) :
    ∃ R ≤ Γ, R.Normal ∧ IsClosed (R : Set G) ∧ ∀ s : Γ, s.1 ∈ R ↔ ∀ N : OpenNormalSubgroup Γ,
      I.subgroupOf Γ ≤ N.toSubgroup → IsPGroup p (Γ ⧸ N.toSubgroup) → s ∈ N := by
  let R := ⨅ N : {N : OpenNormalSubgroup Γ // I.subgroupOf Γ ≤ N.toSubgroup ∧ IsPGroup p (Γ ⧸ N.toSubgroup)},
    N.1.toSubgroup
  refine ⟨R.map Γ.subtype, Subgroup.map_subtype_le R, ⟨?_⟩, hΓ.isClosedMap_subtype_val R ?_, fun s =>
    (Subgroup.mem_map_iff_mem Γ.subtype_injective).trans <|
      Subgroup.mem_iInf.trans ⟨fun h N a b => h ⟨N, a, b⟩, fun h N => h N N.2.1 N.2.2⟩⟩
  · rintro _ ⟨s, hs, rfl⟩ t
    let c : Γ →* Γ := (MulAut.conjNormal t).toMonoidHom
    have hc : Continuous c := ((IsTopologicalGroup.continuous_conj t).comp continuous_subtype_val).subtype_mk _
    exact ⟨c s, Subgroup.mem_iInf.2 fun ⟨N, le, hN⟩ => Subgroup.mem_iInf.1 hs
      ⟨⟨N.toOpenSubgroup.comap c hc, N.isNormal'.comap c⟩, fun x hx => @le (c x) (hI.conj_mem _ hx t),
        isPGroup_quotient_comap c hN⟩, rfl⟩
  · rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun N => N.1.isClosed

variable (p) in
theorem exists_proModel (D : FieldCurve k) (hD : D.cusps = ∅) :
    ∃ (X : Extension k) (M : ProModel p X k), M.C = D := by
  let θ : AlgebraicClosure k →ₐ[k] D.Ω := IsAlgClosed.lift
  obtain ⟨R, le, _, closed, hR⟩ := exists_kernel p D.geometric D.kernel D.isClosed_geometric
  have := Forms.HyperbolicCurveLGroup.totallyDisconnected_quotient R closed
  have ker : (Join.restrict θ).ker = D.geometric := Subgroup.ext fun _ => restrict_eq_one_iff θ
  exact ⟨{
      E := (D.Ω ≃ₐ[D.F] D.Ω) ⧸ R
      proj := QuotientGroup.lift R _ (le.trans ker.ge)
      continuous := (QuotientGroup.isQuotientMap_mk R).continuous_iff.2 (Join.continuous_restrict θ)
      surjective := QuotientGroup.lift_surjective_of_surjective _ _ (restrict_surjective θ) _
      cuspGroups := ∅ },
    { C := D
      cusps := hD
      θ := θ
      θ_algebraMap := θ.commutes
      f := QuotientGroup.mk' R
      continuous := QuotientGroup.continuous_mk
      proj_apply := restrict_apply θ
      map := ((QuotientGroup.ker_lift R _ (le.trans ker.ge)).trans (congrArg _ ker)).symm
      eq_one_iff s := (QuotientGroup.eq_one_iff s.1).trans (hR s) }, rfl⟩

end Descent.Examples

variable (p) in
def IsFundamentalGroup (X : Extension K) {C : Over (Spec (.of K))} (ξ : SectionsAndComplements.GeomPoint C) : Prop :=
  ∃ (f : SectionsAndComplements.EtaleFundamentalGroup ξ →ₜ* X.E) (D : Subgroup (SectionsAndComplements.EtaleFundamentalGroup ξ)),
    (∀ (γ : SectionsAndComplements.EtaleFundamentalGroup ξ) σ, SectionsAndComplements.Above γ σ → ∀ y, X.proj (f γ) y = σ y) ∧
    (∀ γ, γ ∈ D ↔ SectionsAndComplements.Above γ 1) ∧ f '' D = X.Δ ∧
    ∀ γ : D, f γ = 1 ↔ ∀ N : OpenNormalSubgroup D, IsPGroup p (D ⧸ N.toSubgroup) → γ ∈ N

theorem isCurve_iff_isFundamentalGroup {X : Extension K} : IsCurve p X ↔ ∃ C : Over (Spec (.of K)),
    SmoothOfRelativeDimension 1 C.hom ∧ IsProper C.hom ∧ GeometricallyConnected C.hom ∧
      ∃ ξ : SectionsAndComplements.GeomPoint C, IsFundamentalGroup p X ξ := .rfl

theorem Descent.Examples.isFundamentalGroup [CharZero K] {X : Extension K} (M : ProModel p X K)
    {C : Over (Spec (.of K))} {G : GenericPoint C M.C} {ξ : SectionsAndComplements.GeomPoint C} (P : Comparison G ξ) :
    IsFundamentalGroup p X ξ := by
  obtain ⟨e, he⟩ := M.exists_conj P.ι.toRingHom P.ι.commutes
  obtain ⟨f, hf⟩ := exists_descent P (M.conj e).f (M.conj e).continuous (P.ker.le.trans (M.conj e).kernel_le_ker)
  have hmap : M.C.geometric.map (f.toMonoidHom.comp P.φ) = X.Δ := hf ▸ (M.conj e).map
  refine ⟨f, M.C.geometric.map P.φ, P.surjective.forall.2 fun s σ h y => P.ι.injective ?_,
    Set.ext_iff.1 (setOf_above_one P).symm, (Set.image_comp f P.φ _).symm.trans (congrArg SetLike.coe hmap),
    (forall_eq_one_iff P f.toMonoidHom).2 (hf ▸ (M.conj e).eq_one_iff)⟩
  change P.ι (X.proj (f.toMonoidHom.comp P.φ s) y) = P.ι (σ y)
  rw [← (P.above_iff s σ).1 h, hf]
  exact (he _).symm.trans (((M.conj e).proj_apply s y).trans (congrArg s (he y)))

variable [Fact p.Prime] [RiemannExistence]

variable (p) in
theorem exists_extension_of_curve [CharZero K] (C : Over (Spec (.of K))) [SmoothOfRelativeDimension 1 C.hom]
    [IsProper C.hom] [GeometricallyConnected C.hom] : ∃ (X : Extension K) (g : ℕ), SectionsAndComplements.genus C = g ∧
      IsProSurfaceGroup p g X.Δ ∧ IsCurve p X ∧ Nonempty (SectionsAndComplements.GeomPoint C) ∧
        ∀ ξ : SectionsAndComplements.GeomPoint C, IsFundamentalGroup p X ξ := by
  have hC : IsSmoothCurve C := ⟨‹_›, inferInstance, inferInstance, ‹_›⟩
  obtain ⟨D, hD, ⟨G⟩⟩ : ∃ D : FieldCurve K, D.cusps = ∅ ∧ Nonempty (GenericPoint C D) := by
    obtain ⟨D, ⟨G⟩⟩ := fieldOfCurve K C hC
    exact ⟨{ D with cusps := ∅, finite := Set.finite_empty }, rfl,
      nonempty_genericPoint ‹_› rfl G.η G.comp_hom G.isPreimmersion G.isDominant⟩
  obtain ⟨X, M, rfl⟩ := Examples.exists_proModel p D hD
  obtain ⟨g, hg, hΔ⟩ := Examples.isProSurfaceGroup M G
  obtain ⟨point, hP⟩ := comparisonExists K C M.C G hC
  exact ⟨X, g, hg, hΔ, isCurveAlong_of_proModel _ M, point, fun ξ => (hP ξ).elim (Examples.isFundamentalGroup M)⟩

variable (p g K) in
theorem exists_isCurve [CharZero K] : ∃ X : Extension K, IsProSurfaceGroup p g X.Δ ∧ IsCurve p X := by
  obtain ⟨C, _, _, _, hC⟩ := Examples.Hyperelliptic.exists_curve K g
  obtain ⟨X, g', hg, hΔ, hX, -⟩ := exists_extension_of_curve p C
  obtain rfl : g' = g := Nat.cast_injective (hg.symm.trans hC)
  exact ⟨X, hΔ, hX⟩

open Forms.Rigidity.MochizukiProPIsomorphism in
theorem Descent.Examples.not_eventually_inner {P : ProfiniteGrp.{0}} (Y : Curve p (PadicAlgCl p) P) (hg : 2 ≤ g)
    (hP : IsProSurfaceGroup p g P) : ¬ ∀ᶠ σ in localGalois p, ∃ d, ∀ γ, Y.aut σ γ = d * γ * d⁻¹ := fun inner => by
  obtain ⟨_, _, pencil⟩ := Y.exists_isCanonicalPencil hg hP
  obtain ⟨B, _, _, _, _, _, _, _, _, _, _, ⟨T⟩⟩ :=
    exists_equivariantTheory (P := P) (Y.toCover hP.1 pencil) (Genus.isTateField_padicAlgCl p)
  obtain ⟨ω, independent, span⟩ := T.exists_basis (whole P)
  obtain ⟨β, hβ⟩ := span.ge (Submodule.subset_span ⟨⟨0, two_pos.trans_le (hg.trans (Y.le_genus_level hP ⊤))⟩, rfl⟩)
  obtain ⟨e, b, dual⟩ := Y.exists_isDualBasis hP.1 (whole P).toOpenSubgroup
  replace dual := dual.padic ℂ_[p]
  refine independent.ne_zero _ <| HasRatio.unique hβ (T.tate _) <| HasRatio.congr
    ((T.hasRatio_zero_iff (isLocalAction Y) (whole P)).2 ?_) (dual.eq_sum hβ.1)
  refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨dual.2 i, ?_⟩)
  filter_upwards [eventually_map.1 inner] with σ ⟨d, hd⟩ γ _
  have := IsCharacter.map_conj (dual.2 i) d⁻¹ γ
  rw [inv_inv, ← hd] at this
  exact (DeRham.act_algebraMap σ (b i γ)).trans (this.symm.trans (one_mul _).symm)

variable [NumberField K]

theorem not_isGeometric_of_inner {X : Extension K} (hg : 2 ≤ g) (hΔ : IsProSurfaceGroup p g X.Δ)
    (inner : ∀ e : X.E, ∃ d ∈ X.Δ, ∀ x ∈ X.Δ, e * x * e⁻¹ = d * x * d⁻¹) : ¬ IsGeometric p X := fun h => by
  obtain ⟨ι⟩ : Nonempty (AlgebraicClosure K →+* PadicAlgCl p) :=
    let _ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := PadicAlgCl p)).toAlgebra
    ⟨(IsAlgClosed.lift (R := K)).toRingHom⟩
  obtain ⟨Y, hY⟩ := localCurveExists p g K X ι hΔ h
  refine Examples.not_eventually_inner (P := .of X.Δ) Y hg hΔ ((hY _ univ_mem).mono fun σ ⟨e, _, _, he⟩ => ?_)
  obtain ⟨d, hd, h⟩ := inner e
  exact ⟨⟨d, hd⟩, fun γ => Subtype.ext ((he γ).trans (h γ.1 γ.2))⟩

variable (K) in
abbrev directProduct (P : ProfiniteGrp.{0}) : Extension K where
  E := P × GaloisGroup K
  proj := .snd _ _
  continuous := continuous_snd
  surjective := Prod.snd_surjective
  cuspGroups := ∅

variable (K) in
theorem directProduct_not_isGeometric {P : ProfiniteGrp.{0}} (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) :
    IsProSurfaceGroup p g (directProduct K P).Δ ∧ (∀ v, IsUnramifiedAt (directProduct K P) v) ∧
      ¬ IsGeometric p (directProduct K P) := by
  have hΔ : IsProSurfaceGroup p g (directProduct K P).Δ := hP.of_equiv
    { toFun x := ⟨(x, 1), rfl⟩
      invFun x := x.1.1
      right_inv x := Subtype.ext (Prod.ext rfl (Eq.symm x.2))
      map_mul' _ _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have inner (e : (directProduct K P).E) :
      ∃ d ∈ (directProduct K P).Δ, ∀ x ∈ (directProduct K P).Δ, e * x * e⁻¹ = d * x * d⁻¹ :=
    ⟨(e.1, 1), rfl, fun x (hx : x.2 = 1) => Prod.ext rfl (by simp [hx])⟩
  exact ⟨hΔ, fun _ e _ => inner e, not_isGeometric_of_inner hg hΔ inner⟩

variable (p K) in
theorem exists_not_isGeometric (hg : 2 ≤ g) :
    ∃ X : Extension K, IsProSurfaceGroup p g X.Δ ∧ (∀ v, IsUnramifiedAt X v) ∧ ¬ IsGeometric p X :=
  let ⟨X, h, _⟩ := exists_isCurve p g K
  ⟨_, directProduct_not_isGeometric K (P := .of X.Δ) hg h⟩

variable (p K) in
theorem exists_isGeometric (hg : 2 ≤ g) : ∃ X : Extension K, IsProSurfaceGroup p g X.Δ ∧ IsGeometric p X :=
  (exists_isCurve p g K).imp fun X h => ⟨h.1, curvesAreGeometric p g K X Fact.out hg h.1 h.2⟩

end MainClauses.AnabelianReciprocity.ProP
