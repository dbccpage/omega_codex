import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.EdgeGroupDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.FiniteOrbitsDouble
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.ImageOfPlace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
variable {p : ℕ} [Fact p.Prime]
section
variable {Q E E' : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] {κ : E →* MulAut Q} {r : E → padicAbsGaloisGroup p} {S : Set E} {S' : Set E'}
  (ι : E' →* E) (c : Continuous ι) (s : ∀ e ∈ S', ι e ∈ S)
include c s
theorem sr_ev {R : E → Prop} (h : ∀ᶠ e in 𝓝 1, e ∈ S → R e) : ∀ᶠ e in 𝓝 1, e ∈ S' → R (ι e) :=
  ((c.tendsto' 1 1 (map_one ι)).eventually h).mono fun e k m => k (s e m)
theorem weights_comp_hom (h : HasWeightsZeroOneAlong p (κ ·) r S) : HasWeightsZeroOneAlong p (κ.comp ι ·) (r ∘ ι) S' := fun O f k =>
  Submodule.span_mono (by rintro _ ⟨a, b, m, d, e⟩; exact ⟨a, b, m, d, sr_ev ι c s e⟩) (h O f k)
theorem sr_w1 (h : W1 p κ r S) : W1 p (κ.comp ι) (r ∘ ι) S' := h.imp fun _ k => ⟨k.1, k.2.1, sr_ev ι c s k.2.2⟩
omit c s [TopologicalSpace E] in
theorem procyclic_action_eq_of_maxCyc [IsTopologicalGroup Q] (hκ : ∀ e, Continuous (κ e)) {e y z q} (m : MaxCyc y) (h : κ e y ∈ Cyc (q * z * q⁻¹)) : Cyc (κ e y) = Cyc (q * z * q⁻¹) :=
  le_antisymm (cyc_le_cyc_of_mem₄ h) ((maxCyc_map_mulEquiv (κ e) (hκ e) (by simpa using hκ e⁻¹) m).2 _ (cyc_le_cyc_of_mem₄ h))
end
section
variable {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {W : HigherBaseExtension Z} {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {π : E →* (W.Ω ≃ₐ[W.F] W.Ω)}
  {ρ : (W.Ω ≃ₐ[W.F] W.Ω) →* padicAbsGaloisGroup p} {j : Q →* E} {κ : E →* MulAut Q} (u : IsUnramifiedOverBaseCovering W π ρ j κ) (x : RationalPoints₂ (Qb p) W.t)
include u
theorem sr_img {O : Set E} (o : IsOpen O) : IsOpen (ρ.comp π '' (DecompositionPreimage W π x ∩ O)) :=
  isOpen_image_inter_of_isOpen_map (f := ρ.comp π) ((continuous_constants_restriction u).comp u.2.2.2.1) (isClosed_decompositionSubgroup₃ u x) (by simpa only [MonoidHom.range_comp, Subgroup.range_subtype] using isOpen_range_decompositionSubgroup u x) o
omit [IsTopologicalGroup E] [CompactSpace E] in
theorem exists_eq_conj_mul_of_eq_image {e e' : E} (m : e ∈ BxS W π x) (m' : e' ∈ BxS W π x) (h : ρ (π e') = ρ (π e)) : ∃ q, κ e = MulAut.conj q * κ e' :=
  (exists_action_eq_conj_of_restrict_eq_one u x (e * e'⁻¹) (mul_mem m (inv_mem m')) (by simp [h])).imp fun q k => by rw [← k]; simp
theorem sr_cut [IsTopologicalGroup Q] (T : OpenSubgroup E) (w : HasWeightsZeroOneAlong p (κ ·) (ρ ∘ π) (DecompositionPreimage W π x)) : ∃ (U : OpenSubgroup (padicAbsGaloisGroup p)) (A : Subgroup E), A = DecompositionPreimage W π x ∩ (ρ ∘ π) ⁻¹' U ∧ HasWeightsZeroOneAlong p (κ ·) (ρ ∘ π) A ∧
    (∀ e ∈ A, ∃ e' ∈ BxS W π x, e' ∈ T ∧ ρ (π e') = ρ (π e) ∧ ∃ q, κ e = MulAut.conj q * κ e') ∧ ∀ z, HasFiniteOrbitUnder κ A z → HasFiniteOrbitUnder κ (DecompositionPreimage W π x) z := by
  let U : OpenSubgroup (padicAbsGaloisGroup p) := ⟨(BxS W π x ⊓ T).map (ρ.comp π), sr_img u x T.isOpen⟩
  exact ⟨U, BxS W π x ⊓ U.toSubgroup.comap (ρ.comp π), rfl, weights_comp_hom (κ := κ) (r := ρ ∘ π) (S := DecompositionPreimage W π x) (.id E) continuous_id (fun _ m => m.1) w, fun e ⟨m, e', k, h⟩ => ⟨e', k.1, k.2, h, exists_eq_conj_mul_of_eq_image u x m k.1 h⟩,
    fun z ⟨V, h⟩ => ⟨V ⊓ U.comap (ρ.comp π) ((continuous_constants_restriction u).comp u.2.2.2.1), fun e m k => h e m.1 ⟨k, m.2⟩⟩⟩
end
theorem sr_pt {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : HigherBaseExtension Z) {R : RationalPoints₂ (Qb p) W.t → Prop} (h : HoldsOffSmallSet R) : ∃ x, R x :=
  have := uncountable_padic_algebraic_closure p
  not_forall_not.1 fun o => (sml_holds₂ (Qb p) W.d).1 ((sml_holds₂ (Qb p) W.d).2.1 _ _ (fun y _ => ((pts_holds₂ (Qb p) W.d W.Ω W.t W.tb).1 y).imp fun x e => ⟨o x, e⟩) h)
theorem sr_h2 {F : Type} [Group F] [TopologicalSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {φ : MulAut F} {v : ℤ_[p]} (q : F) (h : NodalSurfaceGroup.ActsOnSecondHomologyBy p a b φ v) : NodalSurfaceGroup.ActsOnSecondHomologyBy p a b (MulAut.conj q * φ) v := by
  have k : ∀ l : F → ℤ_[p], SecondMomentDistributions.IsHom p ⊤ l → ∀ z, l (q * z * q⁻¹) = l z := fun l m z => by
    have := m.2 (q * z * q⁻¹) trivial q trivial
    rw [inv_mul_cancel_right, m.2 q trivial z trivial, add_comm] at this
    exact (add_right_cancel this).symm
  intro l l' m m'
  simpa only [MulAut.mul_apply, MulAut.conj_apply, k l m, k l' m'] using h l l' m m'
theorem sr_of (ei : ProPGrothendieck.MarkedSurfaceGroups.ExponentCyclotomicOnInertia) (wu : ProPGrothendieck.MarkedSurfaceGroups.WeightsOfDoubleAnyExponent) (h1 : ProPGrothendieck.MarkedSurfaceGroups.H1) (s0 : ProPGrothendieck.MarkedSurfaceGroups.S0) : ProPGrothendieck.MarkedSurfaceGroups.SR := by
  rintro p _ Y₀ Z₀ W Q E _ _ _ _ _ _ _ _ _ _ _ j π κ ρ u g n a b y ⟨pp, ty⟩ kp ⟨x₀, w₀, v₀⟩
  have := localConverse_totallyDisconnectedSpace u
  have hr : ∀ e, ρ (W.π e) = Z₀.pr e := DFunLike.congr_fun u.1
  have cr := continuous_constants_restriction u
  have un := exists_action_eq_conj_of_restrict_eq_one u
  obtain ⟨-, hj, hi, hπ, πo, hk, hκ, -⟩ := id u
  rcases ty with ⟨rfl, sf⟩ | ms
  · let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := Y₀.odd, pro := TowerLevels₃.exists_index_eq_pow_of_proP pp, sf := sf }
    let Z : Ac Y := { E := E, j := j, κ := κ, pr := ρ.comp π, con := ⟨hj, hi, cr.comp hπ⟩, inn := fun e q => ⟨hκ e q, (congrArg ρ (proj_comp_incl_eq_one u q)).trans (map_one ρ)⟩ }
    obtain ⟨lo, H⟩ := sa_core s0 W Z π ρ hr (fun _ => rfl) hπ πo hk un
    have we := (weights_iff_closed_weights Z (BxS W π x₀)).1 w₀
    obtain ⟨c, d⟩ := H x₀ we ((h1 p Y Z _ (lo x₀) we).1.1 v₀)
    obtain ⟨x, h⟩ := sr_pt W d
    obtain ⟨T, t⟩ := (c x).2
    obtain ⟨U, A, a1, a2, a3, a4⟩ := sr_cut u x T ((weights_iff_closed_weights Z (BxS W π x)).2 (c x).1)
    refine ⟨x, U, A, a1, a2, fun _ c => c.elim0, fun _ e m => ?_, fun z hz f => ?_⟩
    · obtain ⟨e', i, k, l, q, o⟩ := a3 e m
      rw [o, Function.comp_apply, ← l]
      exact sr_h2 q (t e' i k)
    obtain ⟨V, f⟩ := a4 z f
    obtain ⟨T, k⟩ := h z hz ⟨V, fun e s t => f e t s⟩
    exact ⟨T, fun e s _ => k e trivial s⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := ms.1; omega⟩
  obtain ⟨Y, i, i', r, τ, o, hd, k1⟩ := doubleExists_holds p Q g n a b y Y₀.odd pp ms
  choose w v cv v1 _ using fun c => MarkedGraphOfGroups.exists_padicPower pp (y c) 1
  let M : MarkedGroupWithDouble p :=
    { Q := Q, g := g, n := n, a := a, b := b, x := y, u := v, Y := Y, i := i, i' := i', r := r, t := τ, o := o, pro := pp, mk' := ms
      lop := fun c => ⟨cv c, v1 c⟩, dbl := hd, one := k1 }
  have ob := wd_orb j κ hj hi hκ
  have kc : ∀ e, Continuous (κ e) := fun e => ob.comp (.prodMk_right _)
  choose η by' using fun e => exists_actsOnSecondHomologyBy_of_preserves_marks M (κ e) (kc e) fun c => (kp e c).imp fun q h z => by
    have k := procyclic_action_eq_of_maxCyc kc (CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p Y₀.odd pp ms c) h
    refine ⟨fun m => ?_, fun m => ?_⟩
    · simpa [mul_assoc] using map_mem_cyc_map₄ (MulAut.conj q⁻¹) (continuous_mulAut_conj₅ _) (k.le (map_mem_cyc_map₄ (κ e) (kc e) m))
    · simpa [mul_assoc] using map_mem_cyc_map₄ (κ e⁻¹) (kc _) (k.ge (map_mem_cyc_map₄ (MulAut.conj q) (continuous_mulAut_conj₅ _) m))
  have := compactSpace_decompositionSubgroup u x₀
  have ev := (eventually_nhds_one_subgroup_iff (BxS W π x₀) fun e => ρ (π e) ∈ padicInertiaSubgroup p → η e = padicCyclotomicChar (ρ (π e))).1 ((ei p M _ (κ.comp (BxS W π x₀).subtype) ((ρ.comp π).comp (BxS W π x₀).subtype) (η ·)
    (ob.comp (continuous_subtype_val.prodMap continuous_id)) ((cr.comp hπ).comp continuous_subtype_val) (isOpen_range_decompositionSubgroup u x₀) (fun e => by' e) ((Wg_subtype_iff κ (ρ ∘ π) (BxS W π x₀)).2 w₀) ((weightOne_comp_subtype_iff κ (ρ ∘ π) (BxS W π x₀)).2 v₀)).mono fun _ h _ => h)
  obtain ⟨E', _, _, _, _, _, _, j', κ', π', m, ov, c1, c2, c3, c4, rfl, c6⟩ := doubleOfExtension_of_proTwoSections proTwoSectionsEllipticCurve_holds₄ p M E _ j κ π _ hj hi hπ hk hκ by'
  have hq : ∀ q, π' (j' q) = 1 := fun q => c4.ge ⟨q, rfl⟩
  let Z : Ac Y := { E := E', j := j', κ := κ', pr := ρ.comp π', con := ⟨c1, c2, cr.comp c3⟩, inn := fun e q => ⟨c6 e q, (congrArg ρ (hq q)).trans (map_one ρ)⟩ }
  obtain ⟨lo, H⟩ := sa_core s0 W Z π' ρ hr (fun _ => rfl) c3 (Subgroup.isOpen_mono (by rintro _ ⟨e, rfl⟩; exact ⟨m e, rfl⟩) πo) c4 fun x z he h0 => by
    obtain ⟨d, e, rfl⟩ := ov.2.2.2.2.2.2.1 z
    have e1 : π' (j' d * m e) = π' (m e) := by rw [map_mul, hq, one_mul]
    obtain ⟨q, h2⟩ := un x e (show π' (m e) ∈ (W.De x).map W.π from e1 ▸ he) ((congrArg ρ e1).symm.trans h0)
    have h5 := double_automorphism_unique (h2 ▸ ov.2.2.2.2.2.1 e) (double_automorphism_conj (M := M) q)
    exact ⟨d * i q, (map_mul κ' _ _).trans ((congrArg₂ (· * ·) (action_inclusion_eq_conj₃ Z d) h5).trans (map_mul _ _ _).symm)⟩
  have wx := fun x => wu p M Z E j κ m η _ ov (lo x)
  obtain ⟨n0, we⟩ := (wx x₀).2.2 ev
  obtain ⟨c, d⟩ := H x₀ (we w₀) ((h1 p Y Z _ (lo x₀) (we w₀)).2 n0)
  obtain ⟨x, h⟩ := sr_pt W d
  obtain ⟨T, t⟩ := (c x).2
  obtain ⟨U, A, a1, a2, a3, a4⟩ := sr_cut u x (T.comap m ov.2.2.1) ((wx x).2.1 (c x).1)
  refine ⟨x, U, A, a1, a2, fun e c => ?_, fun h => by omega, fun z hz f => (finiteOrbit_iff_finiteOrbit_double (M := M) (Z := Z) ov ⊤ le_top z).2
    (h _ ((CuspedSurfaceGroupWeights.CuspGroups₂.grp_main p _ _ _ _ _ _ pp ms _ _ _ _ _ _ _ _ _ hd).1 z hz) ((finiteOrbit_iff_finiteOrbit_double (M := M) (Z := Z) ov _ (lo x).2.1 z).1 (a4 z f)))⟩
  obtain ⟨e', i, k, l, q, o⟩ := a3 e e.2
  obtain ⟨s, -, f⟩ := by' e'
  refine ⟨q * s c, v c (.ofAdd (η e')), ⟨v c, cv c, v1 c, ?_⟩, (DFunLike.congr_fun o (y c)).trans ((congrArg (q * · * q⁻¹) (f c)).trans (by simp [mul_assoc, M]))⟩
  rw [((wx x).1 e').1 (t _ i k)]
  exact congrArg (fun s => v c (.ofAdd (padicCyclotomicChar s : ℤ_[p]ˣ))) l.symm
end ProPGrothendieck.MarkedSurfaceGroups
