import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part11
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart03.StatementPart02
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part10


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.E.B
open Filter Topology Function Module Polynomial Multiplicative ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MotivicMarkedExtensions.T1.K.M

set_option maxHeartbeats 800000 in
theorem layerRootLemma1_holds_atEveryPrime : LayerRootLemma1AtEveryPrime := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x fg h O
  obtain ⟨Δ, F, _, _, _, _, _, _, f, r, C, σ, a, ρ, B, cf, of, m1, m2⟩ := h O
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  obtain ⟨N, D, _, H, ϖ, η, h1, -, h3, -, h5⟩ := k_dat (p := p) x O
  obtain rfl : H = additiveMapsSubmodule p ∅ := SetLike.coe_injective (h3.trans (m_hc O))
  obtain ⟨θ, ac⟩ : ∃ θ : Δ →* End ℂ_[p] (additiveMapsSubmodule p (∅ : Set O)), ∀ e, IsLayerAction j (f e) (θ e) := ⟨η.comp ((QuotientGroup.mk' D).comp (f.codRestrict N fun e => (h1 _).2 (m2 e).2.1)), fun e => ⟨rfl, h5 ⟨_, (h1 _).2 (m2 e).2.1⟩⟩⟩
  have := fd_fin fg O
  have := finite_curve_classes_atEveryPrime (p := p) fun i => (m1 i).1
  have cp := hasEigenvalue_of_trace_eq_trace_mul (W := AbsoluteGenusZero.CurveHomProduct p C) θ (ρ := ρ) (curve_class_action_one_mul_atEveryPrime (fun i z m => ((m1 i).2 z m).2) fun e => (m2 e).1) fun e => (m2 e).2.2 _ _ (ac e)
  have bk e (y : O) : ∃ z : O, j y = f e * j z * (f e)⁻¹ := ((m2 e⁻¹).2.1 y).imp fun z w => by rw [w, map_inv]; group
  refine ⟨Δ, F, _, _, ‹_›, _, _, ‹_›, f, r, C, σ, a, ρ, cf, of, m1, fun e => ⟨(m2 e).1, (m2 e).2.1, fun α ⟨l, m, n, w⟩ => ?_⟩⟩
  exact cp e α <| End.hasEigenvalue_of_hasEigenvector (x := ⟨l, m⟩) ⟨End.mem_eigenspace_iff.2 (Subtype.ext (funext fun y => (bk e y).elim fun z o => ((ac e).2 _ z y o).trans (w z y o))), mt Subtype.ext_iff.1 n⟩

theorem layerRootLemma2_of_atEveryPrime (p2 : P2) (ua : CurveUnramifiedAlmostEverywhereAtEveryPrime) : LayerRootLemma2AtEveryPrime := by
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
