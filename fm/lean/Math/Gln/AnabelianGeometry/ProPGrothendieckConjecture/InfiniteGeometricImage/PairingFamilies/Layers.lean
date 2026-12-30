import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.PointDuality

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Module Submodule
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {U O : Subgroup Y.Q} {r : ℕ}
theorem isNontrivialOnVertices_comp_inclusion_of_generic (o : IsOpen (U : Set Y.Q)) (bg : ∀ F, IsVertexSubgroup G F → IsLargeOn₂ F U) (h : O ≤ U) (o' : IsOpen (O : Set Y.Q)) {S} {ψ : Pt p U} (s : IsPrimeDivisorOfDisc S ∨ S = Set.univ) (g : IsGenericPointOf S ψ) : isNontrivialOnVertices G (ψ.comp (Subgroup.inclusion h)) := by
  obtain ⟨v, -, c, -⟩ := u_as' layer_fv_and_not_gp_and_exists_uv Y U o
  obtain ⟨d, L⟩ := u_as' (exists_layerProperties_of_isOpen primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds)) Y U o
  have := O.normalCore.quotient_finite_of_isOpen (normalCore_open_finite_isPGroup (C.proP_surfaceGroup Y) o').1
  have n := O.normalCore.index_ne_zero_of_finite
  have m (y : U) : (y ^ O.normalCore.index).1 ∈ O := O.normalCore_le (O.normalCore.pow_index_mem y.1)
  refine ⟨fun e => s.elim (fun s => c S ψ (mem_ch_of_isOpen_le_ker (O := O.subgroupOf U) (o'.preimage continuous_subtype_val) fun y m => (DFunLike.congr_fun e ⟨y, m⟩ :)) s g) fun s => ?_, fun F f l => ?_⟩
  · obtain ⟨y, t⟩ := L.nt _ n
    subst s
    exact g.2.2 (fun ψ => ψ _ ≠ 1) t (DFunLike.congr_fun e ⟨_, m y⟩ :)
  obtain ⟨y, a, b, c⟩ := bg F f
  obtain ⟨i, k⟩ := exists_apply_pow_ne_one_of_det_ne_zero v s g (fun i => (b i).2) c n
  exact k (l (x := ⟨_, m (y i)⟩) (F.pow_mem (b i).1 _))
variable (G U r) in
structure e1L : Prop where
  a : ∀ ψ : Pt p U, Continuous ψ → isNontrivialOnVertices G ψ → FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) ∧ finrank ℂ_[p] (VertexKilledPerp G U ψ) ≤ r + 1 ∧ e1C G ψ ≤ VertexKilledPerp G U ψ ∧ (r ≤ rk G ψ → finrank ℂ_[p] (e1C G ψ) = r + 1 ∧ e1C G ψ ⊓ VertexKilledCocycles G U ψ = TwistedCoboundaries ψ)
  t : HoldsOffThinSet fun ψ : Pt p U => rk G ψ = r
  j : ∀ S, IsPrimeDivisorOfDisc S → (S ∈ RankJumpSets G U ↔ ∀ ψ ∈ S, Continuous ψ → isNontrivialOnVertices G ψ → rk G ψ < r) ∧ ∀ ψ, IsGenericPointOf S ψ → rk G ψ < r → S ∈ RankJumpSets G U
theorem vertexPerpFamily_le_vertexKilledPerp {F} (v : IsVertexSubgroup G F) : VertexPerpFamily F U ≤ VertexKilledPerp G U := annihilatorFamily_anti (i1_sat fun _ _ _ m => (mem_vertexKilledCocycles_iff.1 m).2 F v)
theorem layer_of_finrank_eq_of_inf_eq_boundaries (k0 : K0) (v4 : ∃ T : Finset (Subgroup Y.Q), ∀ F, IsVertexSubgroup G F → ∃ q, F.map (MulAut.conj q).toMonoidHom ∈ T) (o : IsOpen (U : Set Y.Q)) (bg : ∀ F, IsVertexSubgroup G F → IsLargeOn₂ F U)
    (pe : HoldsOffThinSet fun ψ => finrank ℂ_[p] (VertexKilledPerp G U ψ) = r + 1) (xz : HoldsOffThinSet fun ψ => VertexKilledPerp G U ψ ⊓ pp (VertexKilledPerp G U) ψ = TwistedCoboundaries ψ) : e1L G U r := by
  obtain ⟨d, L⟩ := u_as' (exists_layerProperties_of_isOpen primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds)) Y U o
  obtain ⟨h, x, ω, u⟩ := u_as' universalStatement_holds Y U o
  have ub := ub_of_uv (C.proP_surfaceGroup Y) u
  have v := fv_holds₂ ub
  have := L.dom
  have := (boundedRingNoetherianFactorial_holds p U v).1
  have z2 := fun Ψ : ContinuousCharacterPoint p U => (u_as' sectionsFoxVectorsFibres_holds Y U h x ω U u v (uc p U) ⟨id, 1, continuous_id, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩).2.2 Ψ Ψ.1 rfl
  have : Module.Finite (Br p U) (CocycleSectionsAlongFamily (uc p U)) := finite_of_comp_eq_zero_imp x fun s m o => funext fun y => boundedFunctionRing_ext fun Ψ =>
    (congrFun (cocycle_eq_zero_of_comp_eq_zero ub _ ((z2 Ψ).1 s m) (funext fun i => (congrArg (vl Ψ) (congrFun o i)).trans (map_zero _))) y).trans (map_zero _).symm
  have fd (ψ : Pt p U) : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) := let ⟨_, _, _, _, x, _, _, _, d⟩ := v; i1_fd x d ψ
  obtain ⟨s1, s2, s3, -⟩ := L.st _ (sat_sat₂ (M := VertexKilledCocycles G U) fun _ => e1_by)
  change pp (VertexKilledPerp G U) = _ at s1
  change sat (VertexKilledPerp G U) = VertexKilledPerp G U at s2
  obtain ⟨-, -, -, r', -, s4, -, s5⟩ := L.st _ s2
  obtain ⟨_, -, -, a, b⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain pe s4)
  obtain rfl : r' = r := by omega
  have bz := fun (ψ : Pt p U) c => coboundaries_le_and_le_cocycles_of_sat_eq (ψ := ψ) s2 c
  have cz (ψ : Pt p U) : e1C G ψ ≤ ContinuousTwistedCocycles ψ := fun c m => ((mem_pq_iff (inverseChar_mul_self ψ)).1 m).1
  have ci {ψ : Pt p U} (c : Continuous ψ) := continuous_of_mul_eq_one (inverseChar_mul_self ψ) c
  have iv (ψ : Pt p U) : ψ * inverseCharacterHom ψ = 1 := (mul_comm _ _).trans (inverseChar_mul_self ψ)
  have la (ψ : Pt p U) (c : Continuous ψ) (g : isNontrivialOnVertices G ψ) : e1C G ψ ≤ VertexKilledPerp G U ψ ∧ rk G ψ ≤ r' ∧ (r' ≤ rk G ψ → finrank ℂ_[p] (e1C G ψ) = r' + 1 ∧ e1C G ψ ⊓ VertexKilledCocycles G U ψ = TwistedCoboundaries ψ) := by
    have l : e1C G ψ ≤ VertexKilledPerp G U ψ := (perp_le_perp_of_mul_eq_one (inverseChar_mul_self ψ) fun w m => mem_vertexKilledCocycles_iff.2 ⟨((mem_pq_iff (iv ψ)).1 m).1, fun F f => (finrank_perp_add_finrank_and_perp_perp o L (inverseChar_mul_self ψ) (ci c) (e1_gi g).1 (coboundaries_le_restrictionKernel (ci c)) fun _ m => (e1_kf.1 m).1).2.le
      (perp_le_perp_of_mul_eq_one (iv ψ) (((k0 p Y F U o).2 ψ _ c (inverseChar_mul_self ψ) (g.2 F f)).2.trans (vertexPerpFamily_le_vertexKilledPerp f ψ)) m)⟩).trans (finrank_perp_add_finrank_and_perp_perp o L (iv ψ) c g.1 (bz ψ c).1 (bz ψ c).2).2.le
    have := finiteDimensional_of_le (bz ψ c).2
    have := finiteDimensional_of_le (cz ψ)
    have := finiteDimensional_of_le (inf_le_left.trans (cz ψ) : e1C G ψ ⊓ VertexKilledCocycles G U ψ ≤ _)
    have b : TwistedCoboundaries ψ ≤ e1C G ψ ⊓ VertexKilledCocycles G U ψ := le_inf (bc_le_pq (inverseChar_mul_self ψ) c inf_le_left) (e1_by c)
    have e1 := e1_r (G := G) (ψ := ψ) (e1C G ψ)
    have e2 := (finrank_mono l).trans (s5 ψ c g.1).1
    have e3 := (finrank_coboundaries_eq_one₂ g.1).ge.trans (finrank_mono b)
    rw [← e1_rk] at e1
    exact ⟨l, by omega, fun q => ⟨by omega, (eq_of_le_of_finrank_le b (by rw [finrank_coboundaries_eq_one₂ g.1]; omega)).symm⟩⟩
  have dz (ψ : Pt p U) (c : Continuous ψ) (g : isNontrivialOnVertices G ψ) : e1R G (inverseCharacterHom ψ) (ContinuousTwistedCocycles (inverseCharacterHom ψ)) + 1 = finrank ℂ_[p] (e1C G ψ) := by
    have e1 := e1_r (G := G) (ψ := inverseCharacterHom ψ) (ContinuousTwistedCocycles (inverseCharacterHom ψ))
    have e2 := (finrank_perp_add_finrank_and_perp_perp o L (inverseChar_mul_self ψ) (ci c) (e1_gi g).1 (e1_by (G := G) (ci c)) inf_le_left).1
    rw [inf_eq_right.2 (show VertexKilledCocycles G U _ ≤ _ from inf_le_left), L.dz _ (ci c) (e1_gi g).1] at e1
    change finrank ℂ_[p] (e1C G ψ) + _ = _ at e2
    omega
  have lb (ψ : Pt p U) (c : Continuous ψ) (g : isNontrivialOnVertices G ψ) (q : r' ≤ rk G ψ) : e1N ψ fun χ => isNontrivialOnVertices G χ ∧ r' ≤ rk G χ := by
    have ce (χ : Pt p U) (c : Continuous χ) (g : isNontrivialOnVertices G χ) (q : r' + 1 ≤ finrank ℂ_[p] (e1C G χ)) : rk G χ = e1R G χ (VertexKilledPerp G U χ) := by
      have := finiteDimensional_of_le (bz χ c).2
      rw [e1_rk, eq_of_le_of_finrank_le (la χ c g).1 ((s5 χ c g.1).1.trans q)]
    refine point_duality_condition_mono (e1_and (e1_go v4 o c g) (e1_and (e1_sc (sc (VertexKilledPerp G U)) (A := VertexKilledPerp G U) (fun Ψ _ => ⟨(congrFun s2 _).symm.trans (sat_eq_vs_sc (fun ψ c => (bz ψ c).1) Ψ), (bz _ Ψ.2).2⟩) c g)
      (point_duality_condition_inverseCharacter L.bf (e1_sc (CocycleSectionsAlongFamily (uc p U)) (A := ContinuousTwistedCocycles) (fun Ψ n => ⟨((z2 Ψ).2.1 n).1, le_rfl⟩) (ci c) (e1_gi g))))) fun χ c' ⟨a, b, e⟩ => ⟨a, ?_⟩
    have e1 := ((la ψ c g).2.2 q).1
    have e2 := dz ψ c g
    have e3 := dz χ c' a
    have e4 := e (e1_gi a)
    rw [ce χ c' a (by omega)]
    exact (q.trans_eq (ce ψ c g e1.ge)).trans (b a)
  have gd := fun {S ψ} s g => isNontrivialOnVertices_comp_inclusion_of_generic o bg le_rfl o (S := S) (ψ := ψ) s g
  obtain ⟨Γ, g⟩ := exists_generic_point_of_divisor_or_univ v (.inr rfl)
  have tg : HoldsOffThinSet (isNontrivialOnVertices G (U := U)) := point_duality_condition_of_mem_of_continuous (e1_go v4 o g.2.1 (gd (.inr rfl) g)) trivial g.2.1
  have ys : HoldsOffThinSet fun ψ => VertexKilledCocycles G U ψ ≤ sat (VertexKilledCocycles G U) ψ := by
    obtain ⟨e, e0, k⟩ := valueSpan_inf_ker_off_hypersurface (C := ℂ_[p]) (CocycleSectionsAlongFamily (uc p U)) (e1T G (uc p U))
    refine holdsOffThinSubset_mono (Th_and_of_isDomain tg (th_vl_ne_zero e0)) fun ψ _ c ⟨a, b⟩ => vertexKilledCocycles_le_cocycles_inf_ker.trans ?_
    rw [((z2 ⟨ψ, c⟩).2.1 a.1).1, sat_eq_vs_sc (fun _ => e1_by) ⟨ψ, c⟩]
    exact (k _ (b c) _ fun s _ => point_duality_operator_value_comp ⟨ψ, c⟩ s).ge.trans (vs_mono₂ _ fun s m => mem_sc_iff.2 ⟨m.1, holdsOffThinSubset_mono tg fun χ _ _ a c => (cocycles_inf_ker_eq_vertexKilledCocycles a).le ⟨(z2 ⟨χ, c⟩).1 s m.1, (point_duality_operator_value_comp ⟨χ, c⟩ s).trans (by rw [show e1T G _ s = 0 from m.2]; ext; simp)⟩⟩)
  have t : HoldsOffThinSet fun ψ : Pt p U => rk G ψ = r' := by
    have a := gd (.inr rfl) g
    refine holdsOffThinSubset_mono (point_duality_condition_of_mem_of_continuous (lb Γ g.2.1 a ?_) trivial g.2.1) fun ψ _ c b => (la ψ c b.1).2.1.antisymm b.2
    have l := (la Γ g.2.1 a).1
    have := finiteDimensional_of_le (cz Γ)
    have e1 := e1_r (G := G) (ψ := Γ) (e1C G Γ)
    have e2 := (g.2.2 _ pe).ge.trans (finrank_mono ((g.2.2 _ s3 _ (inverseChar_mul_self Γ)).trans_le (perp_le_perp_of_mul_eq_one (inverseChar_mul_self Γ) (g.2.2 _ (th_inverseChar L.bf ys)))))
    have : FiniteDimensional ℂ_[p] (TwistedCoboundaries Γ) := finiteDimensional_of_le (bc_le_zc g.2.1)
    have e3 := (finrank_mono ((inf_le_inf l ((g.2.2 _ ys).trans (congrFun s1 Γ).ge)).trans (g.2.2 _ xz).le)).trans_eq (finrank_coboundaries_eq_one₂ a.1)
    rw [← e1_rk] at e1
    change _ ≤ finrank ℂ_[p] (e1C G Γ) at e2
    omega
  refine ⟨fun ψ c a => ⟨fd ψ, (s5 ψ c a.1).1, (la ψ c a).1, (la ψ c a).2.2⟩, t, fun S s => ?_⟩
  have j1 (Φ) (f : IsGenericPointOf S Φ) (q : rk G Φ < r') ψ (m : ψ ∈ S) c a : rk G ψ < r' := not_le.1 fun b => q.not_ge (f.2.2 _ (point_duality_condition_of_mem_of_continuous (lb ψ c a b) m c)).2
  obtain ⟨Φ, f⟩ := exists_generic_point_of_divisor_or_univ v (.inl s)
  have j2 (k : ∀ ψ ∈ S, Continuous ψ → isNontrivialOnVertices G ψ → rk G ψ < r') : S ∈ RankJumpSets G U := ⟨s, holdsOffThinSubset_mono (point_duality_condition_of_mem_of_continuous (e1_go v4 o f.2.1 (gd (.inl s) f)) f.1 f.2.1) fun ψ m c a => holdsOffThinSubset_mono t fun _ _ _ e => (k ψ m c a).trans_eq e.symm⟩
  exact ⟨⟨fun m => j1 Φ f ((g.2.2 _ (f.2.2 _ m.2)).trans_eq (g.2.2 _ t)), j2⟩, fun ψ f q => j2 (j1 ψ f q)⟩
theorem layer_subspace_le_at_point (ψ : Pt p U) : e1C G ψ ≤ ContinuousTwistedCocycles ψ := fun _ m => ((mem_pq_iff (inverseChar_mul_self ψ)).1 m).1
section
variable (cp : IsCompactOverInner G) (h : IsOpenAbelianQuotient O U) (o : IsOpen (U : Set Y.Q)) {ψ : Pt p U} (c : Continuous ψ) (g : isNontrivialOnVertices G (ψ.comp (jj h)))
theorem e1_up [Fintype (charactersTrivialOnSubgroup p h.2.1)] {M : Fa p U} {w} (m : w ∈ up h.2.1 M ψ) : ∃ f : charactersTrivialOnSubgroup p h.2.1 → U → ℂ_[p], (∀ ζ, f ζ ∈ M (ψ * ζ.1)) ∧ w = ∑ ζ, restrictionToLayer h (f ζ) := by
  have l : up h.2.1 M ψ ≤ (pi Set.univ fun ζ : charactersTrivialOnSubgroup p h.2.1 => M (ψ * ζ.1)).map (∑ ζ, restrictionToLayer h ∘ₗ LinearMap.proj ζ) := iSup₂_le fun ζ e => by
    rintro _ ⟨w, m, rfl⟩
    refine ⟨Pi.single ⟨ζ, e⟩ w, fun ξ _ => ?_, (LinearMap.sum_apply ..).trans ((Finset.sum_eq_single ⟨ζ, e⟩ (fun _ _ e => by rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne e, map_zero]) fun n => absurd (Finset.mem_univ _) n).trans
      (by rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]))⟩
    obtain rfl | e := eq_or_ne ξ ⟨ζ, e⟩
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne e]; exact zero_mem _
  obtain ⟨f, a, rfl⟩ := l m
  exact ⟨f, fun ζ => a ζ trivial, LinearMap.sum_apply ..⟩
include cp c g
include o in
theorem e1_s2 : TwistedCoboundaries (ψ.comp (jj h)) ⊔ up h.2.1 (e1C G) ψ ≤ e1C G (ψ.comp (jj h)) := by
  obtain ⟨d, L⟩ := u_as' (exists_layerProperties_of_isOpen primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds)) Y U o
  have cz {θ ζ : Pt p U} (c : Continuous θ) (e : ζ.comp (jj h) = 1) : Continuous (θ * ζ) := c.mul (mem_ch_of_comp_jj_eq_one h e).continuous
  have c' : Continuous (ψ.comp (jj h)) := c.comp (continuous_jj₃ h)
  have ci := continuous_of_mul_eq_one (inverseChar_mul_self ψ) c
  refine sup_le (bc_le_pq (inverseChar_mul_self _) c' inf_le_left) (iSup₂_le fun ζ e => le_orthogonal_symm ((mul_comm _ _).trans (inverseChar_mul_self _)) (map_le_iff_le_comap.2 fun w m => by have := restrict_mem_cocycles h (layer_subspace_le_at_point _ m); rwa [mul_comp_inclusion_eq_of_comp_eq_one h e] at this) ?_)
  refine ((finrank_induced_eq_mul_relIndex_add_one h ci (e1_gi g).1).1 _ ⟨e1_by (ci.comp (continuous_jj₃ h)), inf_le_left, fun k m v i => ?_⟩).trans (iSup₂_le fun ξ f => ?_)
  · obtain ⟨u, rfl, -⟩ := exists_eq_conj_and_continuous_of_mem h (θ := ψ.comp (jj h)) m
    exact e1_st h cp u i
  rintro _ ⟨v, ⟨v1, v2⟩, rfl⟩
  have v3 := restrict_mem_cocycles h v1
  rw [mul_comp_inclusion_eq_of_comp_eq_one h f] at v3
  refine (mem_pq_iff ((mul_comm _ _).trans (inverseChar_mul_self _))).2 ⟨v3, ?_⟩
  rintro _ ⟨w, m, rfl⟩
  obtain ⟨b, q⟩ : ∃ b, IsCupProductPrimitive₂ (ψ * ζ) (inverseCharacterHom ψ * ξ) w v b := (em (ψ * ζ * (inverseCharacterHom ψ * ξ) = 1)).elim (fun q => by
    have v4 := e1_dn (G := G) h v1 (by rw [mul_comp_inclusion_eq_of_comp_eq_one h f]; exact e1_gi g) (by rw [mul_comp_inclusion_eq_of_comp_eq_one h f]; exact v2)
    rw [eq_inverseChar_of_mul_eq_one ((mul_comm _ _).trans q)] at v1 v4 ⊢
    exact (((mem_pq_iff (inverseChar_mul_self _)).1 m).2 v v4).elim fun _ q => ⟨_, pr_swap₂ v1 (layer_subspace_le_at_point _ m) q⟩) fun q => L.h2 _ _ (cz c e) (cz ci f) q w (layer_subspace_le_at_point _ m) v v1
  have := pr_comp₂ (continuous_jj₃ h) q
  rw [mul_comp_inclusion_eq_of_comp_eq_one h e, mul_comp_inclusion_eq_of_comp_eq_one h f] at this
  exact ⟨_, this⟩
theorem e1_s3 (la : ∀ ζ : Pt p U, ζ.comp (jj h) = 1 → e1C G (ψ * ζ) ⊓ VertexKilledCocycles G U (ψ * ζ) = TwistedCoboundaries (ψ * ζ)) : (TwistedCoboundaries (ψ.comp (jj h)) ⊔ up h.2.1 (e1C G) ψ) ⊓ VertexKilledCocycles G O (ψ.comp (jj h)) ≤ TwistedCoboundaries (ψ.comp (jj h)) := fun w ⟨w1, w2⟩ => by
  have := finite_characters_trivial_on_subgroup (p := p) h
  have := Fintype.ofFinite (charactersTrivialOnSubgroup p h.2.1)
  have c' : Continuous (ψ.comp (jj h)) := c.comp (continuous_jj₃ h)
  obtain ⟨b, b1, u, u1, rfl⟩ := mem_sup.1 w1
  obtain ⟨f, f1, rfl⟩ := e1_up h u1
  refine add_mem b1 (sum_mem fun ζ _ => ?_)
  have := e1_dec h (W := VertexKilledCocycles G O (ψ.comp (jj h))) (c := f) (e1_by c') (fun u v => e1_st h cp u) (fun ζ => layer_subspace_le_at_point _ (f1 ζ)) (by simpa only [add_sub_cancel_left] using sub_mem w2 (e1_by c' b1)) ζ
  obtain ⟨t, e⟩ := mem_bc_iff_smul.1 ((la _ ζ.2).le ⟨f1 ζ, e1_dn h (layer_subspace_le_at_point _ (f1 ζ)) (by rwa [mul_comp_inclusion_eq_of_comp_eq_one h ζ.2]) (by rwa [mul_comp_inclusion_eq_of_comp_eq_one h ζ.2])⟩)
  exact mem_bc_iff_smul.2 ⟨t, funext fun y => (congrArg (fun s => t * (s - 1)) (DFunLike.congr_fun (mul_comp_inclusion_eq_of_comp_eq_one h ζ.2) y).symm).trans (congrFun e (jj h y))⟩
include o in
theorem e1_sh (l : e1L G U r) (fd : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles (ψ.comp (jj h)))) (k : ∀ ζ : Pt p U, ζ.comp (jj h) = 1 → isNontrivialOnVertices G (ψ * ζ) ∧ r ≤ rk G (ψ * ζ)) : r * O.relIndex U ≤ rk G (ψ.comp (jj h)) := by
  have : (jj h).range.FiniteIndex := ⟨by rw [Subgroup.inclusion_range]; exact relIndex_ne_zero_of_isOpen₃ h.1⟩
  have cz {θ ζ : Pt p U} (c : Continuous θ) (e : ζ.comp (jj h) = 1) : Continuous (θ * ζ) := c.mul (mem_ch_of_comp_jj_eq_one h e).continuous
  have c' : Continuous (ψ.comp (jj h)) := c.comp (continuous_jj₃ h)
  have la := fun ζ e => (l.a _ (cz c e) (k ζ e).1).2.2.2 (k ζ e).2
  have r1 := p2_rk (jj h) (by rw [Subgroup.inclusion_range]; exact commutator_le_of_isOpenAbelianQuotient h) ψ g.1 (e1C G) r fun ζ e => ⟨bc_le_pq (inverseChar_mul_self _) (cz c e) inf_le_left, layer_subspace_le_at_point _, (la ζ e).1⟩
  rw [Subgroup.inclusion_range, ← up, ← Subgroup.relIndex] at r1
  have r2 := e1_s2 cp h o c g
  have r3 := e1_s3 cp h c g fun ζ e => (la ζ e).2
  generalize TwistedCoboundaries (ψ.comp (jj h)) ⊔ up h.2.1 (e1C G) ψ = A at r1 r2 r3
  have := finiteDimensional_of_le (layer_subspace_le_at_point (G := G) (ψ.comp (jj h)))
  have := finiteDimensional_of_le r2
  have : FiniteDimensional ℂ_[p] (TwistedCoboundaries (ψ.comp (jj h))) := finiteDimensional_of_le (bc_le_zc c')
  rw [e1_rk]
  exact Nat.le_of_add_le_add_right (((e1_r A).trans r1).ge.trans (add_le_add (finrank_mono (map_mono r2)) ((finrank_mono r3).trans_eq (finrank_coboundaries_eq_one₂ g.1))))
end
theorem e1_main (k0 : K0) (v3 : V3) (v4 : V4) : E1 := by
  intro p _ Y G cp ri fo ar U₀ ⟨_, ⟨m, pm⟩, lo⟩ xz U le op
  have lay := fun O l o => layer_of_finrank_eq_of_inf_eq_boundaries k0 (v4 p Y G cp ri fo ar).1 o (fun F f => (lo O l o F f).1) (pm.2 O l o) (xz O l o)
  have gd := fun {O} h o {S ψ} s g => isNontrivialOnVertices_comp_inclusion_of_generic op (fun F f => (lo U le op F f).1) (O := O) h o (S := S) (ψ := ψ) s g
  have l := lay U le op
  have v := (u_as' kf_holds Y U U op op).1
  refine ⟨?_, fun S ⟨F, f, s, t⟩ => ?_, fun O h S' s' S s i _ => by_contra fun n => ?_⟩
  · obtain ⟨-, ⟨_, _⟩, -, -, pd, -⟩ := boundedRingNoetherianFactorial_holds p U v
    obtain ⟨a, a0, h⟩ := Th_iff_exists_ne_zero_function.1 l.t
    obtain ⟨F, f1, f2⟩ := UniqueFactorizationMonoid.exists_prime_factors a a0
    refine (F.finite_toSet.image fun q => Subtype.val '' {Ψ | vl Ψ q = 0}).subset fun S s => ?_
    obtain ⟨f, q, rfl⟩ := (pd S).1 s.1
    obtain ⟨Φ, e⟩ := (boundedRingNoetherianFactorial_holds p U v).2.2.1 _ ((Ideal.span_singleton_prime q.ne_zero).2 q)
    have m : Φ.1 ∈ Subtype.val '' {Ψ | vl Ψ f = 0} := ⟨Φ, e.ge (Ideal.mem_span_singleton_self f), rfl⟩
    have g : IsGenericPointOf _ Φ.1 := ⟨m, Φ.2, fun R t => let ⟨g, ⟨Ψ, o, n⟩, h⟩ := Ti_iff_exists_nonvanishing_function.1 t; h Φ m fun z => n (Ideal.mem_of_dvd (RingHom.ker (vl Ψ)) (Ideal.mem_span_singleton.1 (e.le z)) (Subtype.val_injective.mem_set_image.1 o :))⟩
    obtain ⟨b, b1, b2⟩ := q.exists_mem_multiset_dvd ((Ideal.mem_span_singleton.1 (e.le (by_contra fun z => ((l.j _ s.1).1.1 s _ m Φ.2 (gd le_rfl op (.inl s.1) g)).ne (h Φ z)))).trans f2.symm.dvd)
    exact ⟨b, b1, congrArg _ (Set.ext fun Ψ => ⟨Ideal.mem_of_dvd (RingHom.ker (vl Ψ)) (q.associated_of_dvd (f1 b b1) b2).symm.dvd, Ideal.mem_of_dvd (RingHom.ker (vl Ψ)) b2⟩)⟩
  · obtain ⟨Φ, g⟩ := exists_generic_point_of_divisor_or_univ v (.inl s)
    have a : isNontrivialOnVertices G Φ := gd le_rfl op (.inl s) g
    obtain ⟨d, L⟩ := u_as' (exists_layerProperties_of_isOpen primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds)) Y U op
    have s1 := (L.st _ (u_as' (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) Y U (uc p U) (Kf F U) op (fun _ _ => rfl) fun _ => coboundaries_le_restrictionKernel).1).1
    change pp (VertexPerpFamily F U) = _ at s1
    obtain ⟨x, ⟨x1, x2⟩, x3⟩ := SetLike.not_le_iff_exists.1 fun z : VertexPerpFamily F U Φ ⊓ pp (VertexPerpFamily F U) Φ ≤ TwistedCoboundaries Φ => g.2.2 _ t (z.antisymm (le_inf le_sup_left le_sup_left))
    have k F f := ((k0 p Y F U op).2 Φ _ g.2.1 (inverseChar_mul_self Φ) (a.2 F f)).1
    have x4 := k F f (s1 ▸ x2)
    have x5 : x ∈ VertexKilledCocycles G U Φ := mem_vertexKilledCocycles_iff.2 ⟨(e1_kf.1 x4).1, fun F' f' => (em (∃ q ∈ U, F' = F.map (MulAut.conj q).toMonoidHom)).elim (fun ⟨q, m, e⟩ => e ▸ mem_restrictionKernel_map_conj m x4) fun n =>
      k F' f' (((v3 p Y G cp ri fo ar F F' U f f' op).2 fun q m e => n ⟨q, m, e⟩).2 Φ x1)⟩
    obtain ⟨_, a1, a2, -⟩ := l.a Φ g.2.1 a
    have z := coboundaries_le_and_le_cocycles_of_sat_eq (pm.1.2 U le op).1.1 g.2.1
    have := finiteDimensional_of_le z.2
    have := finiteDimensional_of_le (inf_le_left : VertexKilledPerp G U Φ ⊓ VertexKilledCocycles G U Φ ≤ _)
    have e1 := e1_r (G := G) (ψ := Φ) (VertexKilledPerp G U Φ)
    have e2 := (finrank_coboundaries_eq_one₂ a.1).ge.trans_lt (finrank_lt_finrank_of_lt ((le_inf z.1 (e1_by (G := G) g.2.1)).lt_of_ne fun e => x3 (e.ge ⟨vertexPerpFamily_le_vertexKilledPerp f Φ x1, x5⟩)))
    have e3 : e1R G Φ _ ≤ e1R G Φ _ := finrank_mono (map_mono a2)
    exact (l.j S s).2 Φ g (by rw [e1_rk]; omega)
  obtain ⟨Φ, g⟩ := exists_generic_point_of_divisor_or_univ v (.inl s)
  have l' := lay O (h.2.1.trans le) h.1
  have a := gd h.2.1 h.1 (.inl s) g
  have c := g.2.1.comp (continuous_jj₃ h)
  refine ((l'.j S' s'.1).1.1 s' _ (i Φ g.1) c a).not_ge (.trans (by rw [mul_assoc, mul_comm (U.relIndex U₀), Subgroup.relIndex_mul_relIndex _ _ _ h.2.1 le]) (e1_sh cp h op g.2.1 a l (l'.a _ c a).1 fun ζ e => ?_))
  obtain ⟨t1, t2, t3, t4⟩ := mul_finiteOrderCharacter_translation_inverse v (mem_ch_of_comp_jj_eq_one h e)
  obtain ⟨u1, u2⟩ := pd_image_and_gp_image t1 t2 t3 t4 s
  exact ⟨gd le_rfl op (.inl u1) (u2 Φ g), not_lt.1 fun q => n ⟨ζ, e, (l.j _ u1).2 _ (u2 Φ g) q⟩⟩
theorem e1_of (_ : VirtuallySolubleAction.SectionsFoxVectorsFibres ∧ VirtuallySolubleAction.PrimitivesFromValuesAndPairing ∧ VirtuallySolubleAction.SaturatedFamilies₂ ∧ VirtuallySolubleAction.BoundedFunctionRingProperties ∧ VirtuallySolubleAction.RisingFamiliesPersist ∧ DualsAreNorms) (k0 : K0) (_ : V1) (_ : V2) (v3 : V3) (v4 : V4) : E1 := e1_main k0 v3 v4
end ProPGrothendieck.SO.U
