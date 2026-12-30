import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.TwoLevelNodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.Fibres
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.SO.W
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {k M Ω G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra k Ω] [Algebra M Ω] [IsScalarTower k M Ω] [IsAlgClosure M Ω]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {π : (Ω ≃ₐ[M] Ω) →* G} (hc : Continuous π) (hs : Function.Surjective π)
  {T : BranchedGaloisCover k G} {e : T.KK →ₐ[k] Ω} (h : isFieldOfKernel π T e) {P : Set ℕ} (hP : p ∈ P) {J : Set (Ω ≃ₐ[M] Ω)} (hk : π.ker = primeSetResidualKernel P J) (j1 : ∀ δ ∈ J, ∀ g, g * δ * g⁻¹ ∈ J)
  (j2 : ∀ δ ∈ J, ∃ O : Place k Ω, ∀ z, z ∈ O.1 ↔ δ z ∈ O.1) (hι : Nonempty (k →+* Qb p))
include hc hs h hP hk j1 j2 hι
theorem exists_maximal_proP_quotient_with_genus {V : Subgroup G} (hV : IsOpen (V : Set G)) : ∃ (Y : Type) (_ : Group Y) (_ : TopologicalSpace Y) (_ : IsTopologicalGroup Y) (_ : CompactSpace Y) (_ : T2Space Y) (_ : TotallyDisconnectedSpace Y)
    (q : V →* Y) (m : ℕ) (α β : Fin m → Y) (x : Fin 0 → Y), Continuous q ∧ Function.Surjective q ∧ q.ker = primeSetResidualKernel {p} (Subtype.val ⁻¹' ⋃₀ PlaceStabilizers k T.af) ∧ IsFunctionFieldOfGenus k (fx k T.af V) m ∧ ProP p Y ∧ CurveSurfaceGroup.Pre p α β x := by
  obtain ⟨m, g⟩ := ((inF.ga _ G T).2.1 V hV).1
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨I, hI⟩ : ∃ I : Subgroup V, I = primeSetResidualKernel {p} (Subtype.val ⁻¹' ⋃₀ PlaceStabilizers k T.af) := ⟨_, rfl⟩
  have : I.Normal := hI ▸ ⟨fun x u g => Subgroup.mem_sInf.2 fun U v => v.1.1 _ (Subgroup.mem_sInf.1 u U v) g⟩
  have Ic : IsClosed (I : Set V) := by
    rw [hI, primeSetResidualKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1
  have := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ I Ic
  have qk := (QuotientGroup.ker_mk' I).trans hI
  obtain ⟨a, α, β, x, b⟩ := level_quotient_surface_group_presentation hc hs h hP hk j1 j2 hV (QuotientGroup.mk' I) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective I) qk (e.comp (fx _ T.af V).val) (mem_range_fixedField_iff_fixed_comap hs h V) hι g
  exact ⟨V ⧸ I, _, _, inferInstance, inferInstance, inferInstance, inferInstance, QuotientGroup.mk' I, m, α, β, x, QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective I, qk, g, a, b⟩
theorem two_le_genus_of_nonabelian (h1 : ⋃₀ PlaceStabilizers k T.af ⊆ {1}) (nc : ∃ x y : Ω ≃ₐ[M] Ω, x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} J) {m : ℕ} (g : IsFunctionFieldOfGenus k (fx k T.af ⊤) m) : 2 ≤ m := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsGalois M Ω := {}
  obtain ⟨Y, _, _, _, _, _, _, q, m', α, β, z, -, -, qk, g', a, b⟩ := exists_maximal_proP_quotient_with_genus hc hs h hP hk j1 j2 hι (V := ⊤) isOpen_univ
  obtain rfl := genus_unique₂ g g'
  by_contra n
  obtain ⟨x, y, nc⟩ := nc
  have ab := comm_of_genus_le_one_of_punctures_trivial a b (by omega) (fun c => c.elim0)
  let r : (Ω ≃ₐ[M] Ω) →* (⊤ : Subgroup G) := π.codRestrict ⊤ fun _ => trivial
  have o : r (x * y * x⁻¹ * y⁻¹) ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, map_inv, ab (q (r x)), mul_inv_cancel_right, mul_inv_cancel]
  rw [qk] at o
  have := mem_primeSetResidualKernel_of_surjective (J := insert 1 J) r (hc.subtype_mk _) (fun v => (hs v.1).imp fun _ u => Subtype.ext u) (fun t u => Subgroup.mem_sInf.2 fun U w =>
    Subgroup.mem_sInf.1 (hk.le (show π t = 1 from congrArg Subtype.val u)) U ⟨w.1, w.2.1, fun s c d => (Set.mem_singleton_iff.1 (w.2.2.1 s c d)).symm ▸ hP, (Set.subset_insert _ _).trans w.2.2.2⟩)
    (fun v u => ⟨1, Set.mem_insert _ _, by rw [map_one]; exact (Subtype.ext (Set.mem_singleton_iff.1 (h1 u))).symm⟩) o
  exact nc (Subgroup.mem_sInf.2 fun U w => Subgroup.mem_sInf.1 this U ⟨w.1, w.2.1, w.2.2.1, Set.insert_subset U.one_mem w.2.2.2⟩)
theorem exists_level_of_isOpen (hp : p ≠ 2) (h1 : ⋃₀ PlaceStabilizers k T.af ⊆ {1}) (nc : ∃ x y : Ω ≃ₐ[M] Ω, x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} J) {V : Subgroup G} (hV : IsOpen (V : Set G)) :
    ∃ (Y : ClosedProPSurfaceGroup p) (q : V →* Y.Q), Continuous q ∧ Function.Surjective q ∧ q.ker = primeSetResidualKernel {p} (Subtype.val ⁻¹' ⋃₀ PlaceStabilizers k T.af) := by
  obtain ⟨m₀, g₀⟩ := ((inF.ga _ G T).2.1 ⊤ isOpen_univ).1
  obtain ⟨Y, _, _, _, _, _, _, q, m, α, β, z, qc, qs, qk, g, a, b⟩ := exists_maximal_proP_quotient_with_genus hc hs h hP hk j1 j2 hι hV
  have le : fx k T.af ⊤ ≤ fx k T.af V := fun z u => (tower_mem_fixedField_iff T V z).2 fun d _ => (tower_mem_fixedField_iff T ⊤ z).1 u d trivial
  exact ⟨⟨Y, m, α, β, hp, exists_index_eq_pow_of_proP a, isProPSurfaceGroup_of_presentation_no_punctures ((two_le_genus_of_nonabelian hc hs h hP hk j1 j2 hι h1 nc g₀).trans (genus_le_of_algHom₂ (inclusion le) g g₀)) b⟩, q, qc, qs, qk⟩
end
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_level_of_curve_without_stabilizers {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
    {L : IntermediateField K Ω} {C 𝓘} {h : Ge L →* Q} (hp : p ≠ 2) (hP : p ∈ P) (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) (m : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 L C h) {T e} (hT : Rep L h T e)
    (h1 : ⋃₀ PlaceStabilizers (algebraicClosure K Ω) T.af ⊆ {1}) {V : Subgroup Q} (hV : IsOpen (V : Set Q)) :
    ∃ (Y : ClosedProPSurfaceGroup p) (q : V →* Y.Q), Continuous q ∧ Function.Surjective q ∧ q.ker = primeSetResidualKernel {p} (Subtype.val ⁻¹' ⋃₀ PlaceStabilizers (algebraicClosure K Ω) T.af) := by
  obtain ⟨hC, hc, hs, hk, ⟨x, y, nc⟩, -⟩ := m
  obtain ⟨-, ha, -, hi, ψ, S, c1, c2, hψ, -, -⟩ := geometricGroup_comparison p K Ω L C hC
  have := cof_cl _ Ω ha
  have := hC.2.2.2.1
  rw [klE] at hk nc
  have πc : Continuous (h.comp ψ.toMonoidHom) := hc.comp c1
  have πs : Function.Surjective (h.comp ψ.toMonoidHom) := hs.comp ψ.surjective
  have hR : isFieldOfKernel (h.comp ψ.toMonoidHom) T e := by
    refine ⟨fun x => (hT.1 x).trans ⟨fun H s hs => (hψ s x).symm.trans (H _ hs), fun H s hs => ?_⟩, fun s z => (hT.2 (ψ s) z).trans (hψ s _)⟩
    obtain ⟨γ, rfl⟩ := ψ.surjective s
    exact (hψ γ x).trans (H γ hs)
  have πk : (h.comp ψ.toMonoidHom).ker = primeSetResidualKernel P (ψ ⁻¹' klJ L C) := SetLike.ext fun γ => (SetLike.ext_iff.1 hk (ψ γ)).trans
    ⟨fun u => by simpa using klA (J := ψ ⁻¹' klJ L C) ψ.symm.toMonoidHom c2 (fun s w => by simpa using w) u, klA ψ.toMonoidHom c1 le_rfl⟩
  exact exists_level_of_isOpen πc πs hR hP πk (fun δ u g => klS (ψ g).1 (by simp) u) (fun δ ⟨W, a, _, c⟩ => ⟨⟨W, fun c => a.2 _ (mem_algebraicClosure_iff.1 c.2), a.1⟩,
      fun z => hψ δ z ▸ (hi W a _).2 c z⟩) hι hp h1 ⟨ψ.symm x, ψ.symm y, fun u => nc (by simpa using klA ψ.toMonoidHom c1 le_rfl u)⟩ hV
theorem exists_level_and_finitelyGenerated_of_rf (hp : p ≠ 2) (hP : p ∈ P) {𝓘 : Set (Set Q)} (r : IR.IsHyperbolicCurveGroup p P 𝓘) (h1 : ⋃₀ 𝓘 ⊆ {1}) :
    (∀ V : Subgroup Q, IsOpen (V : Set Q) → ∃ (Y : ClosedProPSurfaceGroup p) (q : V →* Y.Q), Continuous q ∧ Function.Surjective q ∧ q.ker = primeSetResidualKernel {p} (Subtype.val ⁻¹' ⋃₀ 𝓘)) ∧ OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q) := by
  obtain ⟨Ω, _, _, _, M, C, h, m⟩ := r
  have : CharZero (algebraicClosure (PadicAlgCl p) Ω) := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  have : IsAlgClosed (algebraicClosure (PadicAlgCl p) Ω) := IsAlgClosure.isAlgClosed (PadicAlgCl p)
  have i : Nonempty (algebraicClosure (PadicAlgCl p) Ω →+* Qb p) := ⟨(IsAlgClosed.lift (R := PadicAlgCl p) (M := PadicAlgCl p) (S := algebraicClosure (PadicAlgCl p) Ω)).toRingHom⟩
  obtain ⟨-, ⟨T, e, r⟩, -⟩ := ProSigmaSurfaceGroups.res_main (PadicAlgCl p) Ω M C m.1 P Q h m.2.1 m.2.2.1 m.2.2.2.1.ge
  obtain ⟨ty, rfl⟩ := (curveTower_F0 p P (PadicAlgCl p) Ω Q M C h hp hP i m.1 m.2.1 m.2.2.1 m.2.2.2.1.ge T e r).1 𝓘 m
  exact ⟨fun V hV => exists_level_of_curve_without_stabilizers hp hP i m r h1 hV, (tg_top_and_center_trivial_of_ty ty).1⟩
end ProPGrothendieck.SO.W
