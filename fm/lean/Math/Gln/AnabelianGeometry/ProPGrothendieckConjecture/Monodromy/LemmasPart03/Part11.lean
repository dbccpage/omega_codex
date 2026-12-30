import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.StatementPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part10

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E.B
open Filter Topology Function Module Polynomial Multiplicative ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
section
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
theorem hasEigenvalue_of_trace_eq_trace_mul [CharZero k] [IsAlgClosed k] {Γ : Type} [Group Γ] (θ : Γ →* End k V) {ρ : Γ → End k W} {B} (h : (∀ l, ρ 1 l = l) ∧ ∀ e' e l, ρ (e' * e) l = ρ e' (ρ e l)) (t : ∀ e, (θ e).trace k V = (B * ρ e).trace k W) (e α)
    (o : (θ e).HasEigenvalue α) : (ρ e).HasEigenvalue α := by
  have u (P : k[X]) : (aeval (θ e) P).trace k V = (B * aeval (ρ e) P).trace k W := by
    simp only [aeval_eq_sum_range, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, ← map_pow θ, t, show ∀ n, ρ (e ^ n) = ρ e ^ n from map_pow (⟨⟨ρ, LinearMap.ext h.1⟩, fun _ _ => LinearMap.ext (h.2 _ _)⟩ : Γ →* End k W) e]
  have cp := charpoly_eq_of_trace_pow_eq (aeval (θ e) (ρ e).charpoly) 0 fun n => n.rec rfl fun n _ => by rw [← map_pow, u]; simp [LinearMap.aeval_self_charpoly]
  obtain ⟨v, o⟩ := o.exists_hasEigenvector
  have := (End.hasEigenvalue_iff_isRoot_charpoly ..).1 (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (End.aeval_apply_of_hasEigenvector (p := (ρ e).charpoly) o), o.2⟩)
  rw [cp, ← End.hasEigenvalue_iff_isRoot_charpoly] at this
  obtain ⟨w, q⟩ := this.exists_hasEigenvector
  exact (End.hasEigenvalue_iff_isRoot_charpoly ..).2 ((smul_eq_zero.1 q.apply_eq_smul.symm).resolve_right q.2)
theorem ab_1 (S : W →ₗ[k] V) (s : Surjective S) : ∃ B : End k W, ∀ (η : End k V) (ρ : End k W), (∀ v, η (S v) = S (ρ v)) → η.trace k V = (B * ρ).trace k W :=
  (S.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)).elim fun t h => ⟨t ∘ₗ S, fun η ρ e => .trans (congrArg _ (LinearMap.ext fun v => (congrArg η (LinearMap.congr_fun h v).symm).trans (e _))) (LinearMap.trace_comp_comm' t (S ∘ₗ ρ))⟩
end
theorem ab_holds : LayerActionAuxiliaryStatement := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x fg h O
  obtain ⟨Δ, F, _, _, _, _, _, _, f, r, C, σ, a, ρ, S, cf, of, rS, m1, m2⟩ := h O
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  have := fd_fin fg O
  have := finite_curve_classes (p := p) fun i => (m1 i).1
  refine (ab_1 (S.codRestrict (additiveMapsSubmodule p (∅ : Set O)) fun v => rS.le ⟨v, rfl⟩) fun l => (rS.ge l.2).imp fun _ => Subtype.ext).elim fun B b =>
    ⟨Δ, F, _, _, ‹_›, _, _, ‹_›, f, r, C, σ, a, ρ, B, cf, of, m1, fun e => ⟨(m2 e).1, fun y => ((m2 e).2 y).imp fun _ o => o.1, fun H η ⟨u, v⟩ => ?_⟩⟩
  obtain rfl : H = additiveMapsSubmodule p ∅ := SetLike.coe_injective u
  refine b η _ fun l => Subtype.ext (funext fun y => ?_)
  obtain ⟨z, w, -⟩ := (m2 e⁻¹).2 y
  obtain ⟨y', w', q⟩ := (m2 e).2 z
  obtain rfl : y' = y := Subtype.ext (x.2.1 (by rw [w', w, map_inv]; group))
  exact (v _ z _ w').trans (q l).symm
set_option maxHeartbeats 800000 in
theorem layerRootLemma1_holds : LayerRootLemma1 := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x fg h O
  obtain ⟨Δ, F, _, _, _, _, _, _, f, r, C, σ, a, ρ, B, cf, of, m1, m2⟩ := h O
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  obtain ⟨N, D, _, H, ϖ, η, h1, -, h3, -, h5⟩ := k_dat (p := p) x O
  obtain rfl : H = additiveMapsSubmodule p ∅ := SetLike.coe_injective (h3.trans (m_hc O))
  obtain ⟨θ, ac⟩ : ∃ θ : Δ →* End ℂ_[p] (additiveMapsSubmodule p (∅ : Set O)), ∀ e, IsLayerAction j (f e) (θ e) := ⟨η.comp ((QuotientGroup.mk' D).comp (f.codRestrict N fun e => (h1 _).2 (m2 e).2.1)), fun e => ⟨rfl, h5 ⟨_, (h1 _).2 (m2 e).2.1⟩⟩⟩
  have := fd_fin fg O
  have := finite_curve_classes (p := p) fun i => (m1 i).1
  have cp := hasEigenvalue_of_trace_eq_trace_mul (W := AbsoluteGenusZero.CurveHomProduct p C) θ (ρ := ρ) (curve_class_action_one_mul (fun i z m => ((m1 i).2 z m).2) fun e => (m2 e).1) fun e => (m2 e).2.2 _ _ (ac e)
  have bk e (y : O) : ∃ z : O, j y = f e * j z * (f e)⁻¹ := ((m2 e⁻¹).2.1 y).imp fun z w => by rw [w, map_inv]; group
  refine ⟨Δ, F, _, _, ‹_›, _, _, ‹_›, f, r, C, σ, a, ρ, cf, of, m1, fun e => ⟨(m2 e).1, (m2 e).2.1, fun α ⟨l, m, n, w⟩ => ?_⟩⟩
  exact cp e α <| End.hasEigenvalue_of_hasEigenvector (x := ⟨l, m⟩) ⟨End.mem_eigenspace_iff.2 (Subtype.ext (funext fun y => (bk e y).elim fun z o => ((ac e).2 _ z y o).trans (w z y o))), mt Subtype.ext_iff.1 n⟩
theorem layerRootLemma2_of (p2 : P2) (ua : CurveUnramifiedAlmostEverywhere) : LayerRootLemma2 := by
  intro q _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π q2 x fg m
  classical
  have := IsAlgClosure.isAlgClosed K (K := κ)
  refine forall_and.1 fun O => ?_
  obtain ⟨Δ, F, _, _, _, _, _, _, f, r, C, σ, α, ρ, cf, of, h1, h2⟩ := m O
  refine ⟨fun T U u => ?_, ?_⟩
  · obtain _ | r := r
    · obtain ⟨l, n⟩ := @exists_ne _ (fd_ne fg O) 0
      exact ((h2 1).2.2 1 ⟨l, l.2, fun o => n (Subtype.ext o), fun y z w => (congrArg l.1 (Subtype.ext (x.2.1 (by simpa using w.symm)))).trans (one_mul _).symm⟩ (eq_bot_iff.2 fun _ _ => Subsingleton.elim _ _)).elim
    exact (p2 q K κ F Δ r C (π.comp f) σ α ρ (x.2.2.1.comp cf) (m_op x of) h1 (fun e => (h2 e).1) T _ (cf.tendsto' 1 1 f.map_one u)).imp fun c H A v m => (H A v m).imp fun g => .imp fun n H =>
      ⟨H.1, H.2.1, H.2.2.1, fun τ m => (H.2.2.2 τ m).elim fun e o => ⟨f e, o.1, o.2.1, fun β w => o.2.2 β ((h2 e).2.2 β w)⟩⟩
  choose t c hu using fun i => ua q K κ F (C i) q2 (h1 i).1
  have o : ∀ i, ∀ z ∈ C i, ∀ᶠ e in 𝓝 1, σ e i = i ∧ α e i z = z := fun i z m => ((h1 i).2 z m).1.mem_nhds ⟨by simp, by simpa [eq_comm] using ((h1 i).2 z m).2 1 1⟩
  have ev : ∀ᶠ e in 𝓝 (1 : Δ), ∀ i, σ e i = i ∧ ∀ z ∈ t i, α e i z = z :=
    eventually_all.2 fun i => ((o i 0 (zero_mem _)).and ((t i).eventually_all.2 fun z _ => o i z z.2)).mono fun e h => ⟨h.1.1, fun z m => (h.2 z m).2⟩
  refine ⟨Finset.univ.biUnion c, mem_of_superset (f.map_one ▸ (isOpenMap_of_isOpen_range₄ cf of).image_mem_nhds ev) ?_⟩
  rintro _ ⟨n, hn, rfl⟩ A hc hi β w
  have r1 : ∀ v, ρ n v = v := fun v => funext fun i => Subtype.ext (funext fun w => by
    have sy := (h2 n).1 i
    rw [(hn i).1] at sy
    let u : Ge (C i) := ⟨.ofRingEquiv (f := ((α n i).trans w.1.toRingEquiv).trans (α n i).symm) fun z => (α n i).symm_apply_eq.2 (w.1.commutes ⟨_, (sy.2.1 _).2 z.2⟩), algEquiv_mem_geometric_group _⟩
    have f' : ∀ z, w.1 (α n i z) = α n i (u.1 z) := fun z => ((α n i).apply_symm_apply _).symm
    exact (sy.2.2 v u w f').trans (hu i A (α n i) _ (fun _ h => hc (by simpa using ⟨i, h⟩)) hi sy.1 (fun z h => (hn i).2 z h) _ (mem_hasTopPowerWeightCofinally_of_mem_span (v i).2) u w f').symm)
  exact eigenvalue_eq_one_of_forall_fixed r1 ((h2 n).2.2 β w)
end ProPGrothendieck.MonodromyTensorLemmas.E.B
