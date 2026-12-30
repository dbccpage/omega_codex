import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.K
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData totallyDisconnectedSpace_of_exact exists_continuous_conj_action_on_normal)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
theorem weightsOverCurve_WG_holds : K.PuncturedWeightsAtPoint := by
  obtain ⟨-, -, -, -, c5, ld, gd, kf, ni, lf, gv, g0, go, -, zs, iz, i0, i1, iw, ww, -⟩ := onePuncture_OfV1_holds
  have ld := ld unipotent_an_holds unipotent_rp_holds onePuncture_loopLeadingTerm_holds
  have gd := gd unipotent_rp_holds onePunctureFamily_C4 (c5 onePuncture_loopLeadingTerm_holds onePuncture_weightFiltration_holds) ld.1 ld.2
  have i0 := i0 unipotent_an_holds unipotent_op_holds unipotent_ha_holds unipotent_sf_holds
  exact weightLifting_of_CP_WT onePunctureCurves_CP_holds (onePunctureWeights_of_HA_PT_WW unipotent_ha_holds genusZero_PT_holds (ww unipotent_op_holds unipotent_jd_holds (ni unipotent_rp_holds unipotent_op_holds (kf unipotent_an_holds unipotent_rp_holds unipotent_k0_holds unipotent_op_holds unipotent_kb_holds unipotent_kx_holds) gd unipotent_yf_holds unipotent_mi_holds) unipotent_mb_holds
    (go unipotent_rp_holds gd (GK_of_AN_LI_RP_K0_DC unipotent_an_holds unipotent_li_holds unipotent_rp_holds unipotent_k0_holds unipotent_dc_holds) (lf unipotent_rp_holds).1 (gv genusZero_GW_holds) (g0 unipotent_an_holds)) unipotent_uu_holds
    (iw unipotent_an_holds unipotent_op_holds unipotent_ha_holds unipotent_av_holds onePunctureAssembly_CS_holds i0 (i1 unipotent_an_holds unipotent_op_holds unipotent_ha_holds unipotent_sf_holds (lf unipotent_rp_holds).2 (iz unipotent_an_holds unipotent_op_holds unipotent_cm_holds (zs unipotent_an_holds unipotent_li_holds unipotent_dc_holds unipotent_op_holds)) i0)) unipotentFunctionsStatement_holds unipotent_jj_holds))
theorem weightsOverCurve_NC_holds : K.CappedClassesNoFiniteOrbit := onePunctureCurves_NC_of_CP_NB_FL_GR onePunctureCurves_CP_holds (onePunctureCurves_NB_of_FA genusZero_FA_holds) open_image_criteria_and_frattiniTrivialActionExists.1.2 CurveFamilyReduction.gr_holds₂
theorem no_finite_orbit_off_single_mark : A4 fun _ _ _ E _ _ _ _ _ g n _ _ x _ _ κ => 2 ≤ g → n = 1 → (∀ c, ∀ y ∉ Kx (x c), ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, κ e y ∉ Cyc (q * y * q⁻¹)) →
    ∀ y, MaxCyc y → y ∉ Cusp x → ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, κ e y ∉ Cyc (q * y * q⁻¹) := by
  rintro p _ Q E _ _ _ _ _ _ _ _ _ _ _ g n α β x j r κ hp a1 a2 a3 a4 a5 a6 a7 a8 a9 a0 hg rfl hN y₀ my cy U₀
  classical
  obtain ⟨k, E', _, _, _, _, _, _, π, φ, m, fd, c1, c2, c3, ms, mr, mj, H⟩ := onePunctureCurves_LQ_holds p Q E g 1 α β x j r κ hp a1 a2 a3 a4 a5 a6 a7 a8 a9 a0
  have : CompactSpace π.ker := ⟨φ.surjective.range_eq ▸ isCompact_range c1⟩
  have hk : ∀ e q, (φ (κ e q) : E') = m e * φ q * (m e)⁻¹ := fun e q => by rw [mj, mj, (a7 e q).1, map_mul, map_mul, map_inv]
  obtain ⟨l, G, gd, -, no, -⟩ := MarkedGraphOfGroups.markedTreeAction_holds p hp _ E' π g 1 _ _ _ H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  have ns : ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (φ ∘ x) := fun c hc hx hS => by
    obtain ⟨i, -⟩ := (no c hc hx).1 hS
    obtain ⟨e, N, n1, n2⟩ := onePunctureCurves_ND_holds p _ g l _ G hp h4 hg i.pos gd
    obtain ⟨S, hS⟩ := (no _ (gd.2.1.1 e).1 (gd.2.1.1 e).2).2 ⟨e, conjCyc_refl _⟩
    obtain ⟨U, hU⟩ := exists_openSubgroup_mem_cyclic_conj (MulAut.conjNormal.comp m) (fun e => continuous_induced_rng.2 (show Continuous fun y : π.ker => m e * y * (m e)⁻¹ by fun_prop)) (G.c e)
      (continuous_induced_rng.2 (show Continuous fun a : E => m a * G.c e * (m a)⁻¹ by fun_prop)) (gd.2.1.1 e).1 S fun γ => hS (m γ) _ rfl
    obtain ⟨y, hy⟩ := φ.surjective (G.c e)
    obtain ⟨a, ha, hq⟩ := hN 0 y (fun h => n2 (hy ▸ Subgroup.topologicalClosure_minimal (t := N.toSubgroup.comap φ.toMonoidHom) _
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 n1)) (N.isClosed.preimage c1) h)) U
    obtain ⟨q, hq'⟩ := hU a ha
    have := map_mem_cyc_map₄ φ.symm c2 hq'
    rw [← hy, show (MulAut.conjNormal.comp m) a (φ y) = φ (κ a y) from Subtype.ext (hk a y).symm] at this
    exact hq (φ.symm q) (by simpa using this)
  have ck : ∀ e, Continuous (κ e) := fun e => (a3.isClosedEmbedding a4).isInducing.continuous_iff.2 (by
    simp only [Function.comp_def, (a7 e _).1]; fun_prop)
  by_contra! hU
  have kk : ∀ e ∈ U₀, ConjCyc y₀ (κ e y₀) := fun e he => (hU e he).imp fun q hq =>
    le_antisymm (cyc_le_cyc_of_mem₄ hq) ((maxCyc_map_mulEquiv (κ e) (ck e) (by simpa using ck e⁻¹) my).2 _ (cyc_le_cyc_of_mem₄ hq))
  have : Finite (E ⧸ U₀.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U₀.isOpen
  have := Fintype.ofFinite (E ⧸ U₀.toSubgroup)
  refine ns (φ y₀) (maxCyc_map_mulEquiv φ c1 c2 my) (fun ⟨c, t, h⟩ => cy ⟨c, φ.symm t, by simpa using map_mem_cyc_map₄ φ.symm c2 h⟩)
    ⟨Finset.univ.image fun w : E ⧸ U₀.toSubgroup => φ (κ w.out y₀), fun γ c' hc => ?_⟩
  obtain ⟨γ, rfl⟩ := ms γ
  obtain rfl : c' = φ (κ γ y₀) := Subtype.ext (hc.trans (hk _ _).symm)
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U₀.toSubgroup γ
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (γ : E ⧸ U₀.toSubgroup)), conjCyc_map_mulEquiv φ c1 ?_⟩
  rw [hu, map_mul]
  exact conjCyc_of_conjCyc_of_conjCyc (conjCyc_map_mulEquiv (κ γ) (ck γ) (kk u u.2)) (conjCyc_refl _)
theorem weights_at_point_over_curve (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g : ℕ) (a b : Fin g → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (u : Multiplicative ℤ_[p] →* Q) (κ : E →* MulAut Q) (i1 : ∀ e q, j (κ e q) = e * j q * e⁻¹)
    (hp : p ≠ 2) (cv : ProPGrothendieck.Cv F D) (f1 : SurfaceActionLimitTower.F1 p a b) (ix : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (cj : Continuous j) (ij : Function.Injective j) (cπ : Continuous π)
    (sπ : Function.Surjective π) (kπ : π.ker = j.range)
    (li : ∀ U, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D U → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) (cu : Continuous u) (u1 : u (.ofAdd 1) = rel a b)
    (hu : ∀ e, ∃ q, e * j (rel a b) * e⁻¹ = j (q * u (.ofAdd (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * q⁻¹)) (op : SurfaceActionLimitTower.HasOpenSymplecticImage p j π a b) :
    MarkSys p a b (fun _ : Fin (0 + 1) => (rel a b)⁻¹) ∧ NoFiniteOrbitOffMarks (fun _ : Fin (0 + 1) => (rel a b)⁻¹) j ∧ ∃ (V : _) (c : Qb p →+* Ω) (r : E → padicAbsGaloisGroup p), SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V ∧
      (∀ z : ℚ_[p], algebraMap K Ω (algebraMap _ _ z) = c (algebraMap _ _ z)) ∧ (∀ e z, π e (c z) = c (r e z)) ∧ HasWeightsZeroOneAlong p (κ ·) r {e | ∀ y, π e y ∈ V ↔ y ∈ V} := by
  obtain ⟨_, -, -, V, B, -, -, -, -, -, v, hB, -⟩ := C.fp_of wh_holds₂ p K Ω F D hp cv
  obtain ⟨r, ι, h1, h2, P⟩ := genusZero_FA_holds p K Ω F D hp cv
  replace P := P V B v hB
  have : T2Space Q := .of_injective_continuous ij cj
  have := totallyDisconnectedSpace_of_exact cj ij cπ kπ
  have hP : ProP p Q := fun U o _ => ix ⟨U, o⟩
  have : CharZero Ω := (((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).charZero_iff (RingHom.injective _)).1 inferInstance
  have pe : ∀ (s : Ω ≃ₐ[F] Ω) z, (algebraMap _ Ω).comp ι.symm.toRingHom (r s z) = s ((algebraMap _ Ω).comp ι.symm.toRingHom z) := fun s => ι.surjective.forall.2 fun c => by
    have := h2 s c ⟨s c, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom (s.restrictScalars K).toAlgHom)⟩ rfl
    simpa using congrArg Subtype.val (ι.symm_apply_eq.2 this.symm)
  have χ : ∀ s : Ω ≃ₐ[F] Ω, cyclotomicCharacter Ω p s.toRingEquiv = padicCyclotomicChar (r s) := fun s =>
    CurvesBelowTowersStatements.chi_eq p ((algebraMap _ Ω).comp ι.symm.toRingHom) (r s).toRingEquiv _ (pe s)
  have hk : ∀ e, ∃ q, κ e (rel a b) = q * u (.ofAdd (padicCyclotomicChar (r (π e)) : ℤ_[p]ˣ)) * q⁻¹ := fun e => (hu e).imp fun q k => ij (by rw [i1, k, χ])
  have ine : ∀ e, (∃ W, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D W ∧ ∀ y ∈ W, W.valuation (π e y - y) < 1) → ∃ q, κ e = MulAut.conj q := by
    rintro e ⟨W, w, z⟩
    obtain ⟨e', x, y⟩ := li W w _ z
    obtain ⟨q, z⟩ := kπ.le (show e * e'⁻¹ ∈ π.ker by simp [x])
    exact ⟨q, MulEquiv.ext fun x => ij (by simp [i1, z, mul_assoc, ← mul_assoc (j x), ← y])⟩
  obtain ⟨ms, -⟩ := onePunctureCurves_CP_holds p Q g a b u hp hP f1 cu u1
  obtain ⟨N, hN⟩ := id op
  have W := weightsOverCurve_WG_holds p Q g a b u hp hP f1 cu u1 _ E r B _ j π κ N P cj ij cπ sπ kπ i1 ine hk fun x y z w => by
    obtain ⟨e, c, e1, e2, e3⟩ := hN x y z w
    obtain rfl : c = κ e := funext fun q => ij (by rw [e2, i1])
    exact ⟨e, AlgEquiv.ext <| ι.surjective.forall.2 fun c => (h2 _ c c ((mem_fixingSubgroup_iff _).1 e1 _ (mem_algebraicClosure_iff.1 c.2)).symm).symm, e3⟩
  have : CompactSpace (B.comap π) := isCompact_iff_compactSpace.1 (P.cl.preimage cπ).isCompact
  have j1 : ∀ q, π (j q) = 1 := fun q => kπ.ge ⟨q, rfl⟩
  have ns := no_finite_orbit_off_single_mark p Q (B.comap π) g 1 a b _ (j.codRestrict _ fun q => show π _ ∈ B from j1 q ▸ one_mem B) (r.comp (π.comp (Subgroup.subtype _))) (κ.comp (Subgroup.subtype _)) hp hP ms
    (cj.subtype_mk _) (fun _ _ e => ij (congrArg Subtype.val e)) (P.cr.comp (cπ.comp continuous_subtype_val)) (Subgroup.isOpen_of_mem_nhds (g := 1) _ (by
      filter_upwards [P.nb _ univ_mem]
      rintro _ ⟨s, -, m, rfl⟩
      obtain ⟨e, rfl⟩ := sπ s
      exact ⟨⟨e, m⟩, rfl⟩)) (fun e q => ⟨Subtype.ext (i1 e q), show r (π (j q)) = 1 by rw [j1, map_one]⟩) (fun e m => ine e (P.bi _ e.2 m))
    (fun _ => ⟨u.comp invMonoidHom, cu.comp continuous_inv, by simp [u1], fun e => (hk e).imp fun q k => by simp [k, mul_assoc]⟩)
    (fun O f cf => Submodule.span_mono (by exact fun ψ ⟨x, y, m, z, w⟩ => ⟨x, y, m, z, ((continuous_subtype_val.tendsto' (1 : B.comap π) 1 rfl).eventually w).mono fun e k _ => k e.2⟩) (W O f cf))
    f1.1 rfl fun _ y n U => by
      obtain ⟨S, s1, s2⟩ := isOpen_induced_iff.1 U.isOpen
      obtain ⟨U', k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s1 (s2.ge U.one_mem)
      obtain ⟨e, m, l, t⟩ := weightsOverCurve_NC_holds p K Ω Q E F D j π V hp cv ix cj ij cπ sπ kπ li v g a b u f1 cu u1 hu op y (fun o => n (Subgroup.topologicalClosure_mono (Subgroup.normalClosure_le_normal
        (Set.singleton_subset_iff.2 (inv_mem_iff.1 (Subgroup.subset_normalClosure (s := {(rel a b)⁻¹}) rfl)))) o)) U'.toOpenSubgroup
      exact ⟨⟨e, (hB _).2 l⟩, s2.le (k m), fun q o => t q ⟨_, o, i1 _ _⟩⟩
  refine ⟨ms, fun y my cy U => ?_, V, (algebraMap _ Ω).comp ι.symm.toRingHom, r ∘ π, v, fun z => ?_, fun e z => (pe _ z).symm, ?_⟩
  · obtain ⟨e, m, l⟩ := ns y my cy (U.comap (Subgroup.subtype _) continuous_subtype_val)
    refine ⟨e, m, fun q o => l q ?_⟩
    rwa [← i1, Subgroup.mem_map_iff_mem ij] at o
  · rw [← h1]; simp
  · rwa [show (π ⁻¹' B : Set E) = _ from Set.ext fun e => hB (π e)] at W
end ProPGrothendieck.MarkedSurfaceGroups
