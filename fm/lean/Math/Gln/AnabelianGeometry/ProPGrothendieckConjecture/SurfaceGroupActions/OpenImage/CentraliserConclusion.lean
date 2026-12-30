import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Filter MvPolynomial Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Classical
open scoped Pointwise Matrix IntermediateField
theorem not_Nf_of_countable_cover_Gq : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω], C.ForAllGaloisExtensionsBy p Ω Y.Q (tp Y.a) (tp Y.b) fun _ E _ _ _ _ j π κ => ∀ (X : Type) (G : ℕ → Type) [∀ l, Group (G l)] [∀ l, Fintype (G l)]
  (r : ∀ l, Y.Q →* G l) (κ' : ∀ l, E → MulAut (G l)) (h R : ℕ → ℕ) (ρ : X → ∀ l, G l →* Matrix (Fin (h l)) (Fin (h l)) (Qb p)) (F : X → ∀ l, MvPolynomial (Fin (h l) ⊕ Fin (h l)) (Qb p)), C.KernelsFormBasis r →
  (∀ l e q, r l (κ e q) = κ' l e (r l q)) → (∀ l, 2 ≤ h l ∧ ∀ x, C.IsFormWithoutRadical (R l) (F x l)) → (∀ x, HasCyclicFixedElements r (ρ x) (F x)) →
  (∀ (I : Type) [Countable I] (N : I → Set X), ⋃ i, N i = Set.univ → ∃ (i : I) (x : ℕ → N i), FormLimitDefinedEquivariant (π ·) κ' R (fun n => ρ (x n)) fun n => F (x n)) → ¬ HasNoFiniteCyclicOrbit j := by
  intro p _ Y k _ _ _ F0 E _ _ _ _ _ _ _ _ j π κ h1 h2 h3 h4 h5 h6 h7 h8 h9 X G _ _ r κ' h R ρ F e4 e5 e6 hs hc
  obtain ⟨⟨n, i0, l0, d⟩, V, K, _, _, _, μ, U, ξ, ρ', F', -, -, -, hF, hτ⟩ := hc (Σ n : ℕ, Fin n × ℕ × ℕ)
    (fun c => {W | ∃ x : Fin c.1 → Y.Q, r c.2.2.1 (x c.2.1) ≠ 1 ∧ ∀ l ≥ c.2.2.2, (∀ i, r l (x i) ∈ ProjectiveFixedPointElements (ρ W l) (F W l)) ∧
      ∀ q, r (l + 1) q ∈ ProjectiveFixedPointElements (ρ W (l + 1)) (F W (l + 1)) → ∃ i, isPowerOfConjModKer (r l) (x i) q}) (Set.eq_univ_of_forall fun W => Set.mem_iUnion.2 (by
    obtain ⟨n, x, ⟨i, hi⟩, hx⟩ := hs W
    obtain ⟨l, hl⟩ := exists_apply_ne_one_of_cf e4 hi
    obtain ⟨d, hd⟩ := eventually_atTop.1 hx
    exact ⟨⟨n, i, l, d⟩, x, hl, hd⟩))
  choose x hx0 hx using fun i => (V i).2
  dsimp only at x hx0 hx
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (U.map x) (by simp)
  have hz : Tendsto x U (𝓝 z) := hz
  have hl : ∀ l, ∀ᶠ w in U, ∀ i, r l (x w i) = r l (z i) := fun l => eventually_all.2 fun i =>
    (((continuous_apply i).tendsto z).comp hz).eventually (eventually_nhds_map_eq_of_isOpen_ker (e4.1 l).2 (z i))
  refine allTowerNodes_holds₂ p k Y.Q _ _ F0 E j π κ h1 h2 h3 h4 h5 h6 h7 h8 h9 G r n z (fun l => ProjectiveFixedPointElements (ρ' l) (F' l)) e4
    (fun l e q hq => by rw [e5, hq, map_one]) ⟨i0, fun h0 => ?_⟩ ?_ fun l => ?_
  · obtain ⟨w, hw⟩ := (hl l0).exists
    exact hx0 w (by rw [hw, h0, map_one])
  · filter_upwards [eventually_ge_atTop d] with l hd
    refine ⟨fun i => ((hF l).2.2.1 _).2 ?_, fun e q hq => ?_⟩
    · filter_upwards [hl l] with w hw
      exact hw i ▸ (hx w l hd).1 i
    · obtain ⟨τ, -, hE⟩ := hτ e
      rw [e5]
      have := mem_fx_of_eqv (hE l) (mem_fx_map_ringEquiv τ hq)
      exact this
  · obtain ⟨d', hd'⟩ := eventually_atTop.1 ((eventually_ker_le_ker_of_cf e4 l).and (eventually_ge_atTop d))
    refine eventually_atTop.2 ⟨d' + 1, fun l' hl' q hq => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, l' = m + 1 := ⟨l' - 1, by omega⟩
    obtain ⟨k1, k2⟩ := hd' m (by omega)
    obtain ⟨w, hw, hw'⟩ := ((((hF (m + 1)).2.2.1 _).1 hq).and (hl l)).exists
    obtain ⟨i, hi⟩ := (hx w m k2).2 q hw
    obtain ⟨u, hu⟩ := isPowerOfConjModKer_mono k1 hi
    exact ⟨i, u, by simpa only [map_mul, hw' i] using hu⟩
theorem sx_holds₂ : SmoothFibreExists := by
  intro p _ Y Z W hw nf
  by_contra no
  have sml := sml_holds₂
  have pts := pts_holds₂
  have lod := decompositionGroupConj_holds
  have res := restrictionToLine_holds
  have rc := m_rc
  have eq := m_eq
  have rtd := algebraicOfAlgebraicOnLines_holds₂
  have gdd := genericPointStatement_holds
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  have := charZero_ambient_field W
  have := uncountable_algebraic_closure (p := p)
  have sg : IsOddProPSurfaceGroup p (tp Y.a) (tp Y.b) := ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩
  obtain ⟨lev, -, fix, -⟩ := frattiniTowerStatements_holds p Y
  obtain ⟨G, _, _, r, h, x, fs, dec⟩ := lev sg
  obtain ⟨X, c, -⟩ := me_holds₃ p
  have kk : ∀ (Z : Ac Y) l e q, r l (Z.κ e q) = 1 ↔ r l q = 1 := fun Z l e => (fs.2 l).2.1 _ (continuous_surface_action Z e)
  choose κ' hκ using fun l e => exists_mulAut_induced_of_surjective (r l) (fs.2 l).1.1 (Z.κ e) (kk Z l e)
  choose S hS _ using fun y => weightCriterion_fi_holds p Y Z _ (lod p Y Z W y).1 (hw y).1 (hw y).2 X _ c.tr
  choose ω ρ Φ hz using fun y l => (chx_holds p Y.Q (G l) Y.g (h l) (r l) (x l) Y.pro (fs.2 l).1 (S y)).1
  have h2 : ∀ l, 2 ≤ h l := fun l => by obtain ⟨_, -, k⟩ := (fs.2 l).1.2.2.1; exact k.1
  have fo : ∀ l y, C.IsFormWithoutRadical (4 * h l - 4) (Φ y l) := fun l y => (chx_holds p Y.Q (G l) Y.g (h l) (r l) (x l) Y.pro (fs.2 l).1 (S y)).2 _ _ _ (hz y l)
  have ee := fun l n e y z (m : MovesPointTo₃ (W.π e) (Z.pr e) y z) => eq p Y Z _ (lod p Y Z W y).1 (G l) (h l) (r l) (x l) X _ e _ (κ' l e) _ _ _ _ _ _ _ _ n (fs.2 l).1 ((lod p Y Z W y).2 e z m)
    (lod p Y Z W z).1 (hw z).1 (hw z).2 (hκ l e) (hS y) (hS z) (hz y l) (hz z l)
  have gd := gdd p W.Ω Z.E W.d W.t (fun e => (W.π e).toRingEquiv) (fun e => (Z.pr e).toRingEquiv) G κ' h (fun l => 4 * h l - 4) ρ Φ W.tb (fun e => ⟨m_t W _, W.pr e⟩)
    fun l => ⟨h2 l, fo l, fun n => ⟨?_, ee l n⟩⟩
  · refine not_Nf_of_countable_cover_Gq p Y W.Ω W.F Z.E Z.j W.π Z.κ sg Y.sf (m_emb W) Z.con.1 Z.con.2.1 W.con.1 W.con.2.1 W.con.2.2 (fun e q => (Z.inn e q).1) _ G r κ' h _ ρ Φ fs.1 hκ
      (fun l => ⟨h2 l, fo l⟩) (fun y => ?_) (fun I _ N hN => ?_) nf
    · exact fix sg G r h x _ _ _ fs (fun l => ⟨dec l, _, hz y l⟩) fun z => no ⟨y, X, _, S y, hS y, z⟩
    · obtain ⟨s1, -, s3, -⟩ := sml (Qb p) W.d
      by_contra hc
      have := s3 I (fun i => tx '' N i) fun i => by_contra fun k => hc ⟨i, gd _ k⟩
      rw [← Set.image_iUnion, hN, Set.image_univ, Set.range_eq_univ.2 (pts (Qb p) W.d W.Ω W.t W.tb).1] at this
      exact s1 this
  choose q hq using (fs.2 l).1.1
  have kc (q) : Continuous fun e => Z.κ e q := by
    rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isEmbedding.continuous_iff]
    have : (Z.j ∘ fun e => Z.κ e q) = fun e => e * Z.j q * e⁻¹ := funext fun e => (Z.inn e q).1
    rw [this]; fun_prop
  obtain ⟨T, hT⟩ := m_near W (⋂ γ, {e | (q γ)⁻¹ * Z.κ e (q γ) ∈ (r l).ker}) (isOpen_iInter_of_finite fun γ => (fs.2 l).1.2.1.preimage (continuous_const.mul (kc _))) (by simp)
  refine rtd (Qb p) W.d W.Ω W.t W.tb _ _ T (fun s s1 s2 y z m => ?_) fun P i hP => ?_
  · obtain ⟨e, e0, e1, e2⟩ := hT s s1 s2
    have k : ∀ γ, κ' l e γ = γ := fun γ => by
      have := Set.mem_iInter.1 e0 γ
      rw [Set.mem_ofPred_eq, MonoidHom.mem_ker, map_mul, map_inv, hκ, hq, inv_mul_eq_one] at this
      exact this.symm
    have := ee l n e y z (by rw [e1, e2]; exact m)
    simp only [k, e2] at this
    rw [← this]
    congr 1
    exact (MvPolynomial.map_id _).symm
  · obtain ⟨Z', W', φ, ξ, u1, u2, u3, u4, u5, u6⟩ := res p Y Z W P i hP
    obtain ⟨m, v, v1, v2⟩ := rc p Y Z' W' (G l) (h l) (r l) (x l) X _ (fun V => ρ (ξ V) l) (fun V => Φ (ξ V) l) n _ u1 u2 (fs.2 l).1 (kk Z' l) fun V hV =>
      ⟨we_of_germActsThrough (u6 V hV).2.2 (hw _).1, near_second_homology_of_germActsThrough (u6 V hV).2.2 (hw _).2, _, _, fi_of_germActsThrough (u6 V hV).2.1 (hS _), hz _ l⟩
    choose w hw' using fun b j => (u4 (v b j)).2 (u3 ▸ v1 b j)
    refine ⟨m, w, v2.mono fun a ha y hy e => ?_⟩
    rw [← u5] at hy
    obtain ⟨V, hV, rfl⟩ := hy
    have hV' := u3 ▸ hV
    rw [ha V ⟨hV'.1, hV'.2.1, ((u6 V hV).1 _).symm.trans e⟩, sp]
    congr 2; funext b j
    rw [(u6 V hV).1, ← hw' b j]; rfl
theorem zc_of_tz_ri : CentraliserAuxiliaryStatement → SmoothFibreRigidity → DiscreteCentraliserOfOpenImage := by
  intro tz ri p _ Y Z W h2 oq
  obtain ⟨nf, x, hx⟩ := higherDimensionalBase_hd_holds p Y Z W h2 oq
  have hw := fun y => weightsSpreadOverPoints_holds p Y Z W x y ⟨hx, ⊤, fun e _ _ => h2 e⟩
  obtain ⟨y, X, t, S, fi, k0⟩ := sx_holds₂ p Y Z W hw nf
  have lo := (decompositionGroupConj_holds p Y Z W y).1
  obtain ⟨N, hN⟩ := ri p Y Z _ lo X t S (hw y).1 (hw y).2 fi k0
  refine ⟨higherDimensionalBase_kd_holds p Y Z W hw nf, N, fun U c cc co => hN c cc fun O hO => ?_⟩
  obtain ⟨V, hV⟩ := tz p Y Z U c h2 (Subgroup.isOpen_mono (Subgroup.map_le_range _ _) lo.2.2.1) oq cc co O hO
  exact ⟨V, fun e _ => hV e trivial⟩
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
