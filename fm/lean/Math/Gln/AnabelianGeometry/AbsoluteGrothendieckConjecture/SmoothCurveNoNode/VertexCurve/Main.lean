import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.VertexCurve.SubgroupTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.VertexCurve.VertexPlaces

namespace AbsoluteGrothendieck.SmoothCurveNoNode.VertexCurve
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem map_mem_cusp {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group F']
    [TopologicalSpace F'] [IsTopologicalGroup F'] (φ : F →* F') (hφ : Continuous φ) {n : ℕ} {x : Fin n → F} {d : F}
    (h : d ∈ Cusp x) : φ d ∈ Cusp fun c : Fin n => φ (x c) := by
  obtain ⟨c, t, ht⟩ := h
  have h1 : Cyc (t * x c * t⁻¹) ≤ (Cyc (φ (t * x c * t⁻¹))).comap φ := by
    refine Subgroup.topologicalClosure_minimal _ ?_ ((Subgroup.isClosed_topologicalClosure _).preimage hφ)
    rw [Subgroup.zpowers_le]
    exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  refine ⟨c, φ t, ?_⟩
  have h2 : φ d ∈ Cyc (φ (t * x c * t⁻¹)) := h1 ht
  rwa [map_mul, map_mul, map_inv] at h2

section
variable {M F : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] [Group F] (π : ClassGroupPTorsion.GaM M →* F)

theorem isScalarTower_fx : IsScalarTower (Qb p) (RatFunc (Qb p)) (CrossedProductExtension.Fx π) := IsScalarTower.of_algebraMap_eq fun c => by
  rw [IsScalarTower.algebraMap_apply (Qb p) M (CrossedProductExtension.Fx π), IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M (CrossedProductExtension.Fx π),
    ← IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M]

theorem fx_semilinear_on_constants (Φ : RingAut (CrossedProductExtension.Fx π)) (a : RingAut M)
    (h : ∀ z : M, Φ (algebraMap M (CrossedProductExtension.Fx π) z) = algebraMap M (CrossedProductExtension.Fx π) (a z)) (s s' : Qb p)
    (hs : a (algebraMap (Qb p) M s) = algebraMap (Qb p) M s') :
    Φ (algebraMap (Qb p) (CrossedProductExtension.Fx π) s) = algebraMap (Qb p) (CrossedProductExtension.Fx π) s' := by
  rw [IsScalarTower.algebraMap_apply (Qb p) M (CrossedProductExtension.Fx π), h, hs, ← IsScalarTower.algebraMap_apply]
end

theorem vertexCurve_generators_of_semilinear {X : Ctx p} {A : Arith X} [IsTopologicalGroup (galoisSemidirect A.ρ1)] [CompactSpace (galoisSemidirect A.ρ1)]
    {D J M K : Type} [Group D] [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Field K] [Algebra (RatFunc (Qb p)) K] [Algebra (Qb p) K] [IsScalarTower (Qb p) (RatFunc (Qb p)) K]
    [Algebra M K] [IsScalarTower (RatFunc (Qb p)) M K] {E : Subgroup (galoisSemidirect A.ρ1)} (Φ : E →* RingAut K)
    (ι : D →* E) (y : J → D) (h1 : IsClosed (E : Set (galoisSemidirect A.ρ1)))
    (h2 : IsOpen ((A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp E.subtype)).range : Set (padicAbsGaloisGroup p)))
    (hin : ∀ e : E, galoisSemidirectRight A.ρ1 e = 1 → ∃ d : D, ι d = e) (hin' : ∀ d : D, galoisSemidirectRight A.ρ1 (ι d) = 1)
    (c6 : Function.Injective Φ) (c7 : ∀ z : K, IsOpen {e : E | Φ e z = z})
    (c8 : ∀ (e : E) (s : Qb p), Φ e (algebraMap (Qb p) K s) =
      algebraMap (Qb p) K (((galoisSemidirectRight A.ρ1 e : A.G1) : padicAbsGaloisGroup p) s))
    (q1 : ∀ z : K, (∀ d : D, Φ (ι d) z = z) ↔ ∃ a : M, algebraMap M K a = z)
    (q2 : ∃ S : Finset (Place (Qb p) K), ∀ (O : Place (Qb p) K) (d : D), d ≠ 1 →
      (∀ z, z ∈ O.1 ↔ Φ (ι d) z ∈ O.1) → ∃ O0 ∈ S, ∃ f : D, ∀ z, z ∈ O0.1 ↔ Φ (ι f) z ∈ O.1)
    (q3 : ∀ c : J, ∃ (O : Place (Qb p) K) (t : D), ∀ z, z ∈ O.1 ↔ Φ (ι (t * y c * t⁻¹)) z ∈ O.1) :
    ∃ T : FinitelyRamifiedTower A, ∀ c : J, ∃ (O : Place (Qb p) T.KK) (t : D), ∀ d : X.F,
      ((semidirectKernelEquiv A.ρ1 d : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1) = ι (t * y c * t⁻¹) → T.MapsPlaceTo₃ d O O := by
  obtain ⟨S, q2⟩ := q2
  have H : closedSubgroupActionData M E Φ := by
    refine ⟨h1, h2, c6, c7, c8,
      fun z => Iff.trans ⟨fun a d => a _ (hin' d), fun a e he => ?_⟩ (q1 z), S, fun O e a1 a2 a3 => ?_⟩
    · obtain ⟨d, rfl⟩ := hin e he
      exact a d
    · obtain ⟨d, rfl⟩ := hin e a1
      obtain ⟨O0, a4, f, a5⟩ := q2 O d (fun a => a2 (by rw [a, map_one])) a3
      exact ⟨O0, a4, _, hin' f, a5⟩
  refine ⟨subgroupActionTower H, fun c => ?_⟩
  obtain ⟨O, t, ht⟩ := q3 c
  refine ⟨O, t, fun d hd => subgroupActionTower_mv H d (hd ▸ (ι (t * y c * t⁻¹)).2) O fun z => (ht z).trans ?_⟩
  exact iff_of_eq (congrArg (fun e : E => Φ e z ∈ O.1) (Subtype.ext hd.symm))

theorem vertexCurve_generators_fixedField {X : Ctx p} {A : Arith X} [IsTopologicalGroup (galoisSemidirect A.ρ1)] [CompactSpace (galoisSemidirect A.ρ1)]
    {D J M : Type} [Group D] [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (π : ClassGroupPTorsion.GaM M →* D)
    {E : Subgroup (galoisSemidirect A.ρ1)} (Φ : E →* RingAut (CrossedProductExtension.Fx π))
    (ι : D →* E) (y : J → D) (h1 : IsClosed (E : Set (galoisSemidirect A.ρ1)))
    (h2 : IsOpen ((A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp E.subtype)).range : Set (padicAbsGaloisGroup p)))
    (hin : ∀ e : E, galoisSemidirectRight A.ρ1 e = 1 → ∃ d : D, ι d = e) (hin' : ∀ d : D, galoisSemidirectRight A.ρ1 (ι d) = 1)
    (c6 : Function.Injective Φ) (c7 : ∀ z : CrossedProductExtension.Fx π, IsOpen {e : E | Φ e z = z})
    (c8 : ∀ (e : E) (s : Qb p), Φ e (algebraMap (Qb p) (CrossedProductExtension.Fx π) s) =
      algebraMap (Qb p) (CrossedProductExtension.Fx π) (((galoisSemidirectRight A.ρ1 e : A.G1) : padicAbsGaloisGroup p) s))
    (q1 : ∀ z : CrossedProductExtension.Fx π, (∀ d : D, Φ (ι d) z = z) ↔ ∃ a : M, algebraMap M (CrossedProductExtension.Fx π) a = z)
    (q2 : ∃ S : Finset (Place (Qb p) (CrossedProductExtension.Fx π)), ∀ (O : Place (Qb p) (CrossedProductExtension.Fx π)) (d : D), d ≠ 1 →
      (∀ z, z ∈ O.1 ↔ Φ (ι d) z ∈ O.1) → ∃ O0 ∈ S, ∃ f : D, ∀ z, z ∈ O0.1 ↔ Φ (ι f) z ∈ O.1)
    (q3 : ∀ c : J, ∃ (O : Place (Qb p) (CrossedProductExtension.Fx π)) (t : D), ∀ z, z ∈ O.1 ↔ Φ (ι (t * y c * t⁻¹)) z ∈ O.1) :
    ∃ T : FinitelyRamifiedTower A, ∀ c : J, ∃ (O : Place (Qb p) T.KK) (t : D), ∀ d : X.F,
      ((semidirectKernelEquiv A.ρ1 d : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1) = ι (t * y c * t⁻¹) → T.MapsPlaceTo₃ d O O := by
  have := isScalarTower_fx (p := p) π
  exact vertexCurve_generators_of_semilinear (M := M) Φ ι y h1 h2 hin hin' c6 c7 c8 q1 q2 q3

theorem exists_tower_cusps_fix_places (hP : ProPCurveIsomorphisms.Plc_Cut p) {X : Ctx p} {A : Arith X} [IsTopologicalGroup (galoisSemidirect A.ρ1)]
    [CompactSpace (galoisSemidirect A.ρ1)] {D J : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    [T2Space D] [TotallyDisconnectedSpace D] {E : Subgroup (galoisSemidirect A.ρ1)} (C : MarkedGraphOfGroups.Cv p D E J) {ε : ℕ → Qb p}
    {ι : D →* E} {y : J → D} {u : ℤ_[p]ˣ} {g m : ℕ} (ev : Fin m ≃ J) (hε : CurveSurfaceGroup.Eps p ε)
    (hC : C.IsCurveGaloisGroup ε ι (A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp E.subtype)) y u g) (h1 : IsClosed (E : Set (galoisSemidirect A.ρ1)))
    (h2 : IsOpen ((A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp E.subtype)).range : Set (padicAbsGaloisGroup p)))
    (hin : ∀ e : E, galoisSemidirectRight A.ρ1 e = 1 → ∃ d : D, ι d = e) (hin' : ∀ d : D, galoisSemidirectRight A.ρ1 (ι d) = 1) :
    ∃ T : FinitelyRamifiedTower A, ∀ c : J, ∃ (O : Place (Qb p) T.KK) (t : D), ∀ d : X.F,
      ((semidirectKernelEquiv A.ρ1 d : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1) = ι (t * y c * t⁻¹) → T.MapsPlaceTo₃ d O O := by
  obtain ⟨q1, q2, q3⟩ := vertex_curve_exists_stable_places hP C ev hε hC
  obtain ⟨-, -, -, -, c5, c6, c7, -, c9, -, -⟩ := hC
  exact vertexCurve_generators_fixedField C.π C.Φ ι y h1 h2 hin hin' c6 c7
    (fun e s => fx_semilinear_on_constants (p := p) C.π _ _ (c9 e) _ _ ((c5 e).1 s)) q1 q2 q3

theorem vertex_curve_of_places (hP : ProPCurveIsomorphisms.Plc_Cut p) (hZ : ProPCurveIsomorphisms.Zen_Cut p) : Vtx_Cut p := by
  intro X A _ _ _ _ k G ε C u hk hG h1 h2 hε hC
  let j0 : Fin X.n := ⟨0, X.hyp.2.1.1⟩
  obtain ⟨b1, b2, e1, e2, e3, e4⟩ := exists_cusp_and_noncusp_flags G hk hG j0 fun e =>
    (hZ X).1 j0 ((semidirectKernelEquiv A.ρ1).injective (e.trans (map_one _).symm))
  obtain ⟨v, hv⟩ : ∃ v, G.vx b1 = v := ⟨_, rfl⟩
  have hv2 : G.vx b2 = v := e1.trans hv
  have : CompactSpace A.G1 := isCompact_iff_compactSpace.1 (A.G1.isClosed_of_isOpen A.G1_open).isCompact
  have hker : IsClosed ((galoisSemidirectRight A.ρ1).ker : Set (galoisSemidirect A.ρ1)) := isClosed_singleton.preimage (sr_cont A.ρ1)
  have : CompactSpace (galoisSemidirectRight A.ρ1).ker := isCompact_iff_compactSpace.1 hker.isCompact
  have hD : IsClosed (G.D v : Set (galoisSemidirectRight A.ρ1).ker) := (hG.1.1 v).1
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 hD.isCompact
  have hin : ∀ e : MarkedGraphOfGroups.VertexStabiliser₂ G v, galoisSemidirectRight A.ρ1 e = 1 → ∃ d : G.D v, MarkedGraphOfGroups.inc G v d = e := fun e he => by
    have k1 : (e : galoisSemidirect A.ρ1) ∈ MarkedGraphOfGroups.VertexStabiliser₂ G v ⊓ (galoisSemidirectRight A.ρ1).ker := ⟨e.2, he⟩
    rw [(h2 v).2] at k1
    obtain ⟨d, hd, k2⟩ := k1
    exact ⟨⟨d, hd⟩, Subtype.ext k2⟩
  have hcl : IsClosed (MarkedGraphOfGroups.VertexStabiliser₂ G v : Set (galoisSemidirect A.ρ1)) :=
    ((MarkedGraphOfGroups.E1 G).isClosed_of_isOpen h1).inter (isClosed_normalizer_of_isClosed₂ _ (hD.isCompact.image continuous_subtype_val).isClosed)
  have hop : IsOpen ((A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp (MarkedGraphOfGroups.VertexStabiliser₂ G v).subtype)).range : Set (padicAbsGaloisGroup p)) := by
    have k1 : IsOpenMap (galoisSemidirectRight A.ρ1) :=
      (galoisSemidirectRight A.ρ1).isOpenMap_of_sigmaCompact (fun σ => ⟨semidirectMk A.ρ1 1 σ, rfl⟩) (sr_cont A.ρ1)
    have k2 : IsOpen (((MarkedGraphOfGroups.VertexStabiliser₂ G v).map (galoisSemidirectRight A.ρ1) : Subgroup A.G1) : Set A.G1) := by
      rw [(h2 v).1]
      exact k1 _ h1
    have k3 := A.G1_open.isOpenEmbedding_subtypeVal.isOpenMap _ k2
    convert k3 using 1
    ext σ
    exact ⟨fun ⟨e, he⟩ => ⟨_, ⟨e, e.2, rfl⟩, he⟩, fun ⟨_, ⟨e, he, rfl⟩, hσ⟩ => ⟨⟨e, he⟩, hσ⟩⟩
  obtain ⟨T, hT⟩ := exists_tower_cusps_fix_places hP (C v) (G.ev v) hε (hC v) hcl hop hin fun d => d.1.2
  have key : ∀ b : MarkedGraphOfGroups.FlagAtVertex G v, ∃ (O : Place (Qb p) T.KK) (t : (galoisSemidirectRight A.ρ1).ker),
      T.MapsPlaceTo₃ ((semidirectKernelEquiv A.ρ1).symm (t * G.y b.1 * t⁻¹)) O O := fun b => by
    obtain ⟨O, t, ht⟩ := hT b
    exact ⟨O, t, ht _ (congrArg Subtype.val ((semidirectKernelEquiv A.ρ1).apply_symm_apply (t * G.y b.1 * t⁻¹)))⟩
  refine ⟨T, ?_, ?_⟩
  · obtain ⟨O, t, ht⟩ := key ⟨b1, hv⟩
    have k1 := map_mem_cusp (semidirectKernelEquiv A.ρ1).symm.toMonoidHom (continuous_semidirectKernelEquiv_symm A.ρ1) (conj_mem_cusp t e3)
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at k1
    obtain ⟨c, s, hs⟩ := k1
    refine ⟨O, c, s, _, fun a => e2 ?_, ht, hs⟩
    simpa using a
  · obtain ⟨O, t, ht⟩ := key ⟨b2, hv2⟩
    refine ⟨O, _, ht, fun a => e4 ?_⟩
    have k1 := conj_mem_cusp t⁻¹ (map_mem_cusp (semidirectKernelEquiv A.ρ1).toMonoidHom (continuous_semidirectKernelEquiv A.ρ1) a)
    simpa [mul_assoc] using k1

end
end AbsoluteGrothendieck.SmoothCurveNoNode.VertexCurve
