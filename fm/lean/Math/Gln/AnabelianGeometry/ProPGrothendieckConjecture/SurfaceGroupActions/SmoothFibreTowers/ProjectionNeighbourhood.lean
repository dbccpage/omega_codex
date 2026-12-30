import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.NormalisedFormsDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.OpenSubgroupLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
theorem exists_openSubgroup_action_mul_inv_mem {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (O : Subgroup Y.Q) (hO : IsOpen (O : Set Y.Q)) :
    ∃ N : OpenSubgroup Z.E, ∀ e ∈ N, ∀ u, Z.κ e u * u⁻¹ ∈ O := by
  obtain ⟨W, hW, e⟩ := (Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.isOpen_iff.1 hO
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW (by
    have : (1 : Y.Q) ∈ Z.j ⁻¹' W := e ▸ O.one_mem
    simpa using this)
  refine ⟨N.toOpenSubgroup, fun x hx u => ?_⟩
  have k : Z.κ x u * u⁻¹ ∈ Z.j ⁻¹' W := hN (by
    have := N.toSubgroup.mul_mem hx (N.isNormal'.conj_mem _ (N.toSubgroup.inv_mem hx) (Z.j u))
    rw [map_mul, (Z.inn x u).1, map_inv]
    show _ ∈ N.toSubgroup
    simpa [mul_assoc] using this)
  rwa [e] at k
theorem smul_mem_ot_inter_preimage {k Ω C : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [NormedField C] (ι : k →+* C) {t : Ω} (s : Ω ≃ₐ[k⟮t⟯] Ω) (B : Finset C) (R : Set C)
    (V : ValuationSubring Ω) (h : V ∈ A.PlacesOffFiniteSet ι t B ∩ A.vl ι t ⁻¹' R) : s • V ∈ A.PlacesOffFiniteSet ι t B ∩ A.vl ι t ⁻¹' R := by
  have m : ∀ f, f ∈ s • V ↔ s⁻¹ f ∈ V := fun f => ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem
  have ft := A.algEquiv_apply_eq_of_mem_adjoin s⁻¹ (IntermediateField.mem_adjoin_simple_self k t)
  have a : IsPlaceTrivialOnConstants k (s • V) := A.place_of_ne_top_of_isAlgClosed (fun e => h.1.1.1 (top_unique fun z _ => by
    have := (m (s z)).1 (e ▸ ValuationSubring.mem_top _); simpa using this))
    fun c => by rw [m, A.algEquiv_apply_eq_of_mem_adjoin s⁻¹ (IntermediateField.algebraMap_mem _ c)]; exact A.place_algebraMap_mem h.1.1 c
  have b : A.vl ι t (s • V) = A.vl ι t V := by rw [A.placeValue_smul, ft]
  exact ⟨⟨a, by rw [m, ft]; exact h.1.2.1, by rw [b]; exact h.1.2.2⟩, by rw [Set.mem_preimage, b]; exact h.2⟩
theorem openGroupOverLine_holds : OpenGroupOverLine := by
  intro p _ Y Z W _ G _ _ h r x t c hL _ _ ht _ U T hT
  have al : Algebra.IsAlgebraic (Qb p)⟮t⟯ W.X.Ω := by
    have : ∀ F : IntermediateField (Qb p) W.X.Ω, F = (Qb p)⟮c.τ 0⟯ → Algebra.IsAlgebraic F W.X.Ω := by
      rintro _ rfl
      exact isAlgebraic_adjoin_transcendental c.tr
    exact this _ ht
  have := A.isGalois_adjoin_simple_of_isAlgClosed (k := Qb p) t
  obtain ⟨N, hN⟩ := exists_openSubgroup_action_mul_inv_mem Z r.ker hL.2.1
  obtain ⟨T', f', -, e'⟩ := exists_finite_map_eq_fixing W (U ⊓ N)
  refine ⟨⟨fixingSubgroup _ (T ∪ T'), ?_⟩, fun s hs => ?_⟩
  · convert isOpen_setOf_fixes_of_finite (F := (Qb p)⟮t⟯) (hT.union f') using 1
    exact Set.ext fun s => _root_.mem_fixingSubgroup_iff _
  have hs' : ∀ z ∈ T ∪ T', s z = z := (_root_.mem_fixingSubgroup_iff _).1 hs
  have hc : ∀ a, s (W.X.c a) = W.X.c a := fun a => A.algEquiv_apply_eq_of_mem_adjoin s (IntermediateField.algebraMap_mem _ a)
  let s' : W.X.Au := AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun a => by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) W.X.Ω]
    exact hc _
  have k : s' ∈ W.X.PointwiseFixingSubgroup T' := mem_pointwiseFixer_iff.2 fun z hz => hs' z (Or.inr hz)
  rw [← e'] at k
  obtain ⟨e, he, k⟩ := k
  have hC : W.π e ∈ W.X.PointwiseFixingSubgroup W.X.ConstantField₃ := k ▸ mem_Fx_Cs_iff.2 hc
  refine ⟨e, he.1, fun z => by rw [k]; rfl, ?_, ?_, fun q => ?_, fun V => ?_, smul_mem_ot_inter_preimage _ s⟩
  · rw [Fx_union_eq_inf]
    exact ⟨k ▸ mem_pointwiseFixer_iff.2 fun z hz => hs' z (Or.inl hz), hC⟩
  · rw [W.rng.2.2]
    exact res_eq_one_iff_mem_Fx_Cs.2 hC
  · have := hN e he.2 q
    rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
  · rw [k]
    ext z
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
end ProPGrothendieck.SurfaceActionLimitTower.J
