import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.TowerAssembly

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Classical Topology
open scoped Pointwise Matrix IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : HigherBaseExtension Z)
theorem charZero_ambient_field : CharZero W.Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) W.Ω).injective
theorem uncountable_algebraic_closure : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le
  ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)))
theorem m_t (s : W.Ω ≃ₐ[W.F] W.Ω) (i) : s (W.t i) = W.t i := by
  obtain ⟨a, ha⟩ : W.t i ∈ (algebraMap W.F W.Ω).fieldRange := W.gen ▸ Subfield.subset_closure (.inl (.inl ⟨i, rfl⟩))
  rw [← ha]; exact s.commutes a
theorem m_lift (s : W.Ω ≃ₐ[Qb p] W.Ω) (h1 : ∀ z ∈ W.S, s z = z) (h2 : ∀ i, s (W.t i) = W.t i) : ∃ e, ⇑(W.π e) = s ∧ Z.pr e = 1 := by
  have k : (algebraMap W.F W.Ω).fieldRange ≤ RingHom.eqLocusField (s : W.Ω →+* W.Ω) (RingHom.id _) := W.gen ▸ Subfield.closure_le.2 (by
    rintro _ ((⟨i, rfl⟩ | h) | ⟨c, rfl⟩)
    exacts [h2 i, h1 _ h, s.commutes _])
  obtain ⟨e, he⟩ := W.con.2.1 { s.toRingEquiv with commutes' := fun a => k ⟨a, rfl⟩ }
  refine ⟨e, by rw [he]; rfl, AlgEquiv.ext fun c => (algebraMap (Qb p) W.Ω).injective ?_⟩
  rw [← W.pr, he]; exact s.commutes c
open Cardinal in
theorem m_emb : Nonempty (W.Ω →+* PadicAlgCl p) := by
  have := charZero_ambient_field W
  have h1 : ℵ₀ < #(Qb p) := aleph0_lt_mk_iff.2 uncountable_algebraic_closure
  have h2 : #(Qb p) ≤ #W.Ω := mk_le_of_injective (algebraMap (Qb p) W.Ω).injective
  have h3 := IsAlgClosed.cardinal_le_max_transcendence_basis' _ W.tb
  have h4 : #W.Ω ≤ #(Qb p) := h3.trans (max_le (max_le le_rfl ((lt_aleph0_of_finite _).le.trans h1.le)) h1.le)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := W.Ω) (L := Qb p) (h1.trans_le h2) (Cardinal.eq.1 (le_antisymm h4 h2))
  exact ⟨e⟩
theorem m_near (U : Set Z.E) (o : IsOpen U) (m : 1 ∈ U) : ∃ S : Finset W.Ω, ∀ s : W.Ω ≃ₐ[Qb p] W.Ω, (∀ z ∈ S, s z = z) → (∀ i, s (W.t i) = W.t i) → ∃ e ∈ U, ⇑(W.π e) = s ∧ Z.pr e = 1 := by
  obtain ⟨L, fL, hL⟩ := (krullTopology_mem_nhds_one_iff W.F W.Ω _).1 ((SurfaceGroupOuterActions.C.isOpenMap_of_surjective_continuous W.con.2.1 W.con.1 U o).mem_nhds ⟨1, m, map_one _⟩)
  let b := Module.finBasis W.F L
  refine ⟨W.S ∪ Finset.univ.image fun i => (b i : W.Ω), fun s h1 h2 => ?_⟩
  obtain ⟨e, e1, e2⟩ := m_lift W s (fun z hz => h1 z (Finset.mem_union_left _ hz)) h2
  have k : (W.π e).toLinearMap ∘ₗ L.val.toLinearMap = L.val.toLinearMap := b.ext fun i =>
    (congrFun e1 _).trans (h1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  obtain ⟨e', m', e3⟩ := hL ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => LinearMap.congr_fun k ⟨x, hx⟩)
  refine ⟨e', m', e3 ▸ e1, AlgEquiv.ext fun c => (algebraMap (Qb p) W.Ω).injective ?_⟩
  rw [← W.pr, e3, W.pr, e2]
theorem weights_and_normality_map_conj {A : Subgroup Z.E} (lo : Z.Lo A) {e : Z.E} (he : Z.pr e = 1) (h : Z.HasWeightsZeroOne₂ A ∧ Z.HoldsNearOne A Z.H2) :
    Z.HasWeightsZeroOne₂ (A.map (MulAut.conj e).toMonoidHom) ∧ Z.HoldsNearOne (A.map (MulAut.conj e).toMonoidHom) Z.H2 := by
  refine ⟨fun O l hl => ?_, ?_⟩
  · let O' : OpenSubgroup Y.Q := O.comap (Z.κ e).toMonoidHom (continuous_kappa₂ e)
    have eO : O'.toSubgroup.map (Z.κ e).toMonoidHom = O.toSubgroup := Subgroup.map_comap_eq_self_of_surjective (Z.κ e).surjective _
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h.1 O' (l ∘ Z.κ e) ⟨continuousOn_const, hl.2.1.comp (continuous_kappa₂ e).continuousOn fun _ m => m, rfl,
      fun x hx y hy => ⟨(mul_one _).symm, (congrArg l (map_mul (Z.κ e) x y)).trans (hl.2.2.2 _ hx _ hy).2⟩⟩)
    have k := ((weightCriterion_wk_holds p Y Z A lo).2 O').2.2.2 e
    rw [eO] at k
    refine Submodule.mem_sup.2 ⟨_, k 0 a ha, _, k 1 b hb, funext fun u => ?_⟩
    have := congrFun hab (Z.κ e⁻¹ u)
    simp only [Pi.add_apply, he]
    erw [one_smul, one_smul]
    simpa using this
  · obtain ⟨η, -, hη⟩ := exists_hom_h2_iff_eq_one Z
    obtain ⟨U, hU⟩ := h.2
    refine ⟨U.comap (MulAut.conj e⁻¹).toMonoidHom (by simp only [MulEquiv.coe_toMonoidHom]; exact (continuous_const.mul continuous_id).mul continuous_const), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ m
    have m' : a ∈ U := by simpa [mul_assoc] using m
    have := (hη a).1 (hU a ha m')
    refine (hη _).2 ?_
    show η (e * a * e⁻¹) = 1
    rw [map_mul, map_mul, this, mul_one, ← map_mul, mul_inv_cancel, map_one]
end
theorem m_wd : RationalPointProperties → DecompositionGroupConj → PointConnectedness → RestrictionToLine₂ → WeightsSpreadOverPoints := by
  intro _ lod spr res p _ Y Z W
  have := uncountable_algebraic_closure (p := p)
  refine spr (Qb p) W.d W.Ω W.t W.tb _ W.S (fun s h1 h2 x y m h => ?_) fun P i hP x hx y hy h => ?_
  · obtain ⟨e, e1, e2⟩ := m_lift W s h1 h2
    rw [(lod p Y Z W x).2 e y (by rw [e1, e2]; exact m)]
    exact weights_and_normality_map_conj (lod p Y Z W x).1 e2 h
  · obtain ⟨Z', W', l, ξ, -, -, -, -, e, k⟩ := res p Y Z W P i hP
    rw [← e] at hx hy
    obtain ⟨V, hV, rfl⟩ := hx
    obtain ⟨V', hV', rfl⟩ := hy
    exact ⟨we_of_germActsThrough (k V' hV').2.1 (weightCriterion_we_holds p Y Z' W' V hV V' hV' (we_of_germActsThrough (k V hV).2.2 h.1)), near_second_homology_of_germActsThrough (k V' hV').2.1 (surfaceGroupAction_ho p Y Z' W' V hV V' hV' (near_second_homology_of_germActsThrough (k V hV).2.2 h.2))⟩
theorem du_dw_dl_of_decompositionGroupConj_wd_kd_nd : DecompositionGroupConj → WeightsSpreadOverPoints → M.HigherBaseCore → M.HigherBaseNormalForm → SurfaceActionLimitTower.OneFibreAnyDimensionCriterion ∧ SurfaceActionLimitTower.WeightsZeroOneNoFiniteOrbitCriterion ∧ (M.OpenImageGivesWeights → SurfaceActionLimitTower.DL) := by
  intro lod wd kd nd
  refine ⟨?_, ?_, fun hd => ?_⟩ <;> intro p _ K Ω Q E _ _ _ _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 <;>
    obtain ⟨_, Y, Z, W, k1, k2, k3, k4, k5, k6, k7⟩ := nd p K Ω Q E F A R g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  · intro o
    obtain ⟨x, hx⟩ := k1 o
    have H := weightCriterion_cw_holds p Y Z _ (lod p Y Z W x).1 hx
    exact k7 (kd p Y Z W (fun y => wd p Y Z W x y ⟨H.1, nr_of_forall_mem H.2.2⟩) (k3.1 (k4 (ns_top_of_ns H.2.1))))
  · intro h w n
    obtain ⟨x, hx⟩ := k2 w
    exact k7 (kd p Y Z W (fun y => wd p Y Z W x y ⟨hx, ⊤, fun e _ _ => k5 h e⟩) (k3.1 n))
  · intro h s
    obtain ⟨n, x, hx⟩ := hd p Y Z W (k5 h) (k6 s)
    exact k7 (kd p Y Z W (fun y => wd p Y Z W x y ⟨hx, ⊤, fun e _ _ => k5 h e⟩) n)
end ProPGrothendieck.SurfaceActionLimitTower.M
