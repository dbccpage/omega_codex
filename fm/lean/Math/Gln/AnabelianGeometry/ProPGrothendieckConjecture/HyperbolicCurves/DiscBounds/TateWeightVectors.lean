import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.RowIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.TateVanishing

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem eq_zero_of_cyclotomicScalar_mul_smul_eq_tate (hp : p ≠ 2) (U : OpenSubgroup (padicAbsGaloisGroup p)) (c : ℂ_[p]) (h : ∀ σ ∈ U, σ ∈ padicInertiaSubgroup p → cyclotomicScalar σ * σ • c = c) : c = 0 := by
  by_contra n
  obtain ⟨G, o, -, k⟩ := CharacterOnH2FromWeights.inertiaStableLineFixed_holds p hp (U.toSubgroup.comap (padicInertiaSubgroup p).subtype) (fun σ => (padicCyclotomicChar σ.1 : ℤ_[p]ˣ)) c⁻¹ (U.isOpen.preimage continuous_subtype_val) (inv_ne_zero n) fun σ m =>
    show σ.1 • c⁻¹ = cyclotomicScalar σ.1 * c⁻¹ from (map_inv₀ (galoisExtendCompletion σ.1) c).trans (by
      rw [eq_mul_inv_iff_mul_eq₀ n, inv_mul_eq_iff_eq_mul₀ ((map_ne_zero (galoisExtendCompletion σ.1)).2 n), mul_comm]; exact (h σ m σ.2).symm)
  obtain ⟨t, ot, e⟩ := isOpen_induced_iff.1 o
  have h1 : t ∈ nhds (1 : padicAbsGaloisGroup p) := ot.mem_nhds (show (1 : padicInertiaSubgroup p) ∈ Subtype.val ⁻¹' t from e ▸ G.one_mem)
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h1
  obtain ⟨c, hc⟩ := (openSubgroupsFiniteConstants_holds p).2 E.fixingSubgroup E.fixingSubgroup_isOpen
  obtain ⟨σ, m, f, ne⟩ := (ine_holds_inertia (p := p)).2 c
  have h2 : (⟨σ, m⟩ : padicInertiaSubgroup p) ∈ (G : Set (padicInertiaSubgroup p)) := e ▸ hE (hc σ f)
  exact ne (Units.ext (k _ h2))
variable {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} {s t : X.Au} {κ μ : MulAut Q}
theorem galois_action_graph_mul (a : A.IsCompatibleAutomorphismPair s κ) (b : A.IsCompatibleAutomorphismPair t μ) : A.IsCompatibleAutomorphismPair (s * t) (κ * μ) := ⟨a.1.comp b.1, fun g m => by
  rw [show s * t * g * (s * t)⁻¹ = s * (t * g * t⁻¹) * s⁻¹ by group, show (s * t)⁻¹ * g * (s * t) = t⁻¹ * (s⁻¹ * g * s) * t by group]
  exact ⟨(a.2 _ (b.2 g m).1).1, (b.2 _ (a.2 g m).2.1).2.1, by rw [(a.2 _ (b.2 g m).1).2.2, (b.2 g m).2.2]; rfl⟩⟩
theorem galois_action_graph_inv [CompactSpace Q] [T2Space Q] (a : A.IsCompatibleAutomorphismPair s κ) : A.IsCompatibleAutomorphismPair s⁻¹ κ⁻¹ := ⟨Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) a.1, fun g m => by
  rw [inv_inv]
  refine ⟨(a.2 g m).2.1, (a.2 g m).1, κ.eq_symm_apply.2 ?_⟩
  rw [← (a.2 _ (a.2 g m).2.1).2.2]; congr 1; group⟩
theorem eventually_near_one_conj {R : X.Au → Prop} (h : HoldsNearIdentity₃ X R) (s : X.Au) : HoldsNearIdentity₃ X fun t => R (s * t * s⁻¹) := by
  obtain ⟨S, f, h⟩ := h
  refine ⟨⇑s⁻¹ '' S, f.image _, fun t o => h _ (mem_Fx_iff_forall_apply_eq.2 fun z m => ?_)⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 o _ ⟨z, m, rfl⟩]
  exact s.apply_symm_apply z
theorem wv_inv_smul_comp [CompactSpace Q] [T2Space Q] {O : Subgroup Q} {l : Q → ℂ_[p]} (a : A.IsCompatibleAutomorphismPair s κ) (o : ∀ u ∈ O, κ u ∈ O) (h : A.HasWeight₂ O 1 l) : A.HasWeight₂ O 1 fun u => (X.res s)⁻¹ • l (κ u) := by
  refine ⟨⟨continuousOn_const, (galoisExtendCompletion_continuous _).comp_continuousOn (h.1.2.1.comp a.1.continuousOn o), rfl, fun u m v n => ⟨by simp, ?_⟩⟩,
    k2_nr.2 ((k2_nr.1 (eventually_near_one_conj h.2 s)).mono fun t e μ b u m => ?_)⟩
  · simp only [map_mul, (h.1.2.2.2 _ (o u m) _ (o v n)).2, Pi.one_apply, one_mul]
    exact map_add (galoisExtendCompletion _) _ _
  · have q := e _ (galois_action_graph_mul (galois_action_graph_mul a b) (galois_action_graph_inv a)) _ (o u m)
    rw [show (κ * μ * κ⁻¹) (κ u) = κ (μ u) by simp, show X.χ (s * t * s⁻¹) = X.χ t by simp] at q
    simp only [q, pow_one, k2_m, galois_smul_zC, ← galois_mul_smul_complex, map_mul, map_inv, ← mul_assoc, inv_mul_cancel, one_mul]
theorem vanishingOfVanishingNearOne_of_formRules (hR : RestrictionCompositionFormRules ∧ OrderOfZeroOfForms ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ GeneratorsAndCharacterOnLine) : VanishingOfVanishingNearOne := by
  intro p _ X hp Q _ _ _ _ _ _ A O tg Γ gs n c V S fS _ rt ⟨h, hO, bq⟩
  obtain ⟨⟨S0, f0, e0⟩, -, -, -, gs⟩ := gs
  refine ⟨h, hO, fun s hs κ g l ga hg wv => ?_⟩
  obtain ⟨-, κ', ga', kO⟩ := gs s hs
  obtain rfl := (hR.2.2.1 p X hp Q A tg).2.1 s κ κ' ga ga'
  have nS : HoldsNearIdentity₃ X (· ∈ X.PointwiseFixingSubgroup S) := ⟨S, fS, fun _ => id⟩
  obtain ⟨T, fT, hT⟩ := k2_nr.2 ((((k2_nr.1 wv.2).and (k2_nr.1 nS)).and (k2_nr.1 (eventually_near_one_conj nS s⁻¹))).and (k2_nr.1 (show HoldsNearIdentity₃ X (· ∈ X.PointwiseFixingSubgroup S0) from ⟨S0, f0, fun _ => id⟩)))
  obtain ⟨W, hW⟩ := (((ev_holds₂ p X hp).2 A.t A.mp.rc.1).2.1 0).1
  obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 W hW.1).2.2.2 T fT
  refine sub_eq_zero.1 (eq_zero_of_cyclotomicScalar_mul_smul_eq_tate hp U _ fun σ m m' => ?_)
  obtain ⟨t, tT, -, rfl⟩ := hU σ m
  obtain ⟨⟨⟨w, t1⟩, t2⟩, t3⟩ := hT t tT
  have tΓ : t ∈ Γ := e0 ▸ ⟨t3, m'⟩
  have uΓ : s⁻¹ * t * s⁻¹⁻¹ ∈ Γ := mul_mem (mul_mem (inv_mem hs) tΓ) (inv_mem (inv_mem hs))
  rw [inv_inv] at uΓ t2
  obtain ⟨-, μ, gb, mO⟩ := gs t tΓ
  choose g' a' b' using fun i => rt i t tΓ
  choose g'' a'' b'' using fun i => rt i _ uΓ
  have e1 := bq t ⟨tΓ, t1⟩ μ g' l gb (fun i => ⟨a' i, b' i⟩) wv
  have e2 := congrArg (galoisExtendCompletion (X.res s)) (bq _ ⟨uΓ, t2⟩ _ g'' _ (galois_action_graph_mul (galois_action_graph_mul (galois_action_graph_inv ga) gb) ga) (fun i => ⟨a'' i, b'' i⟩) (wv_inv_smul_comp ga (fun u o => (kO u o).1) wv))
  rw [show κ ((κ⁻¹ * μ * κ) h) = μ (κ h) by simp] at e2
  simp only [map_sum, map_mul, map_sub, map_intCast] at e2
  simp only [← padicAbsGalois_smul_def, ← galois_mul_smul_complex, mul_inv_cancel, k2_1] at e2
  have w' : ∀ u ∈ O.toSubgroup, l (μ u) = cyclotomicScalar (X.res t) * galoisExtendCompletion (X.res t) (l u) := fun u o => by rw [w μ gb u o, pow_one]; rfl
  have e3 : ∀ i, cyclotomicScalar (X.res t) * galoisExtendCompletion (X.res t) (l (A.π (g i))) = l (κ (A.π (g'' i))) + l (A.π (g i)) - l (A.π (g' i)) := fun i => by
    have x := gb.2 _ (hg i).1.1
    have y := ga.2 _ (a'' i).1
    have z := congrArg l (k2_pi A (V := V i) (mul_mem x.1 (a' i).1) (mul_mem y.1 (hg i).1.1) (by
      rw [mul_smul, ← b' i, ← mul_smul, inv_mul_cancel_right, mul_smul, ← (hg i).2, mul_smul, ← (hg i).2, ← mul_smul _ s, ← mul_smul _ s, inv_mul_cancel_right, mul_smul s, ← b'' i, ← mul_smul]
      congr 1; group))
    rw [A.mp.mul _ x.1 _ (a' i).1, A.mp.mul _ y.1 _ (hg i).1.1, x.2.2, y.2.2, (wv.1.2.2.2 _ (mO _ (hg i).1.2).1 _ (a' i).2).2, (wv.1.2.2.2 _ (kO _ (a'' i).2).1 _ (hg i).1.2).2,
      w' _ (hg i).1.2, Pi.one_apply, Pi.one_apply] at z
    linear_combination z
  rw [padicAbsGalois_smul_def, map_sub, map_sub, map_sum, mul_sub, mul_sub, ← w' h hO, ← w' _ (kO h hO).1, Finset.mul_sum]
  simp only [map_mul, map_intCast, mul_left_comm (cyclotomicScalar (X.res t)), e3, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination e2 - e1
end ProPGrothendieck.HyperbolicCurves
