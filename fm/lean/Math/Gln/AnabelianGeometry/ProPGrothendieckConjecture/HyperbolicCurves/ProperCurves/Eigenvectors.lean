import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.StableLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EqualKernels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.TateWeightVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ZerosLemma.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem p3_op' {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) {S : Set X.Ω} (f : S.Finite) : ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ, σ ∈ U ↔ ∃ s ∈ X.PointwiseFixingSubgroup S, X.res s = σ := by
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 0).1
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer v.1 f
  exact ⟨⟨(X.PointwiseFixingSubgroup S).map X.res, Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun σ o => (hU σ o).imp fun _ a => ⟨a.1, a.2.2⟩) U.isOpen⟩, fun _ => Iff.rfl⟩
theorem p3_of (hB : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂) (rj : KoszulCocycleRows) (l1 : L1) (p1 : P1) (p2 : P2) : P3 := by
  classical
  obtain ⟨qe, wa, -, -, tt, -, ga, we⟩ := hB
  intro p _ Y St' O h x fr ch X A tg nc ky bad
  have hp := Y.odd
  obtain ⟨-, uq, gN, -⟩ := ga p X hp Y.Q A tg
  obtain ⟨S₀, f₀, sm, sc⟩ := p2 p Y St' O h x fr ch X A tg nc bad
  let 𝒦 : Set (MulAut Y.Q) := {κ | ∃ s ∈ X.PointwiseFixingSubgroup S₀, A.IsCompatibleAutomorphismPair s κ}
  have sK : ∀ κ ∈ 𝒦, ActsTriviallyOnFrattiniQuotient p O κ := fun κ ⟨s, m, g⟩ => let ⟨_, a, b⟩ := sm s m; uq _ _ _ a g ▸ b
  have cK := fun κ m => quotientsConvergeUniformly_of_trivialOnFrattini qe p1 St' fr ch (sK κ m)
  have op := condition_of_mem_span_operators (O := O) (S := lg (p := p) '' 𝒦) (by rintro _ ⟨κ, m, rfl⟩; exact p3_op hp ch (cK κ m))
  have cj := fun s (m : s ∈ X.PointwiseFixingSubgroup S₀) κ (g : A.IsCompatibleAutomorphismPair s κ) => exists_mem_span_log_conj_equivariant (κ := κ) (K := 𝒦) ch (fun μ n => ⟨cK μ n, let ⟨_, a, b⟩ := n
    ⟨_, mul_mem (mul_mem m a) (inv_mem m), galois_action_graph_mul (galois_action_graph_mul g b) (galois_action_graph_inv g)⟩⟩) (X.res s)
  replace sc : ∀ T ∈ Submodule.span ℂ_[p] (lg '' 𝒦), (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ u ∈ O, T l u = 0) → ∀ ψ : CharacterSpace₂ p O, ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (T c - a • c) := fun T m => by
    obtain ⟨θ, n, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 m
    rw [show Finsupp.linearCombination ℂ_[p] lg θ = lw θ from funext fun f => by simp [Finsupp.linearCombination_apply, lw, Finsupp.sum]]
    exact sc θ n
  refine ⟨S₀, f₀, fun s₀ m₀ κ₀ g₀ ζ c₀ ⟨⟨μ, tr⟩, u₀, mu, nu⟩ z₀ b₀ => ?_⟩
  have T₀ : lg (p := p) κ₀ ∈ Submodule.span ℂ_[p] (lg '' 𝒦) := Submodule.subset_span ⟨_, ⟨_, m₀, g₀⟩, rfl⟩
  generalize lg (p := p) κ₀ = T₁ at T₀ ⊢
  have zT : ∀ T ∈ Submodule.span ℂ_[p] (lg '' 𝒦), ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (T c) := fun T m c z => cocycle_map_of_map_character_sub_one_eq_zero (op T m) z fun u n => by
    rw [(op T m).ex 0 ζ 0 _ ⟨d1_zero O, by simp⟩ ⟨μ, tr⟩ (by simpa using k2_p0 (p := p)) (by simp) u n, mul_zero, zero_mul]
  have z1 : ∀ T ∈ Submodule.span ℂ_[p] (lg '' 𝒦), ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O 1 c → NodalCurveWithGroup.IsCharacterCocyclePair O 1 (T c) := fun T m c z => cocycle_map_of_map_character_sub_one_eq_zero (op T m) z fun u n => by rw [sub_self, p3_z0 (op T m) n]
  refine ⟨zT _ T₀ z₀, ?_⟩
  obtain ⟨i₀, x0⟩ : ∃ i, ζ.1 (x i) ≠ 1 := Function.ne_iff.1 fun e => nu ((((systemsCocyclesSecondHomology_holds p Y O).2 h x fr).2.2.1 _ _ _ _ ζ.2.1 (d1_zero O) e).1 mu)
  obtain ⟨r, η, en⟩ := exists_enumeratesComplementOfPair i₀
  obtain ⟨a₀⟩ : Nonempty (Fin r) := by
    have : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.2 fr.2.choose_spec.2.1
    obtain ⟨k, n⟩ := exists_ne (i₀.elim id id)
    exact ⟨((en.2 (.inl k)).2 (by rcases i₀ with i | i <;> simpa using n)).choose⟩
  have sy : ∀ {κ : MulAut Y.Q}, Continuous κ → Continuous κ.symm := fun {κ} h => h.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv)
  obtain ⟨N, NO, ζN⟩ := q2_N fr.1 ζ tr
  obtain ⟨K, le, chK⟩ := (gN N).2.1
  have hK : ∀ u ∈ K, u ∈ O ∧ ζ.1 u = 1 := fun u h => ⟨NO (le h), ζN u (le h)⟩
  have zK : ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c := fun z => d1_mono (fun u h => (hK u h).1) z fun u h => (hK u h).2.symm
  obtain ⟨I, _, k, E, hk, E1, E2, E3, E4, -⟩ := exists_weight_basis co_holds we hp A tg ⟨⟨O, fr.1⟩, normal_of_ch ch⟩
  obtain ⟨J, _, k', F, hk', -, F2, -, F4, F5⟩ := exists_weight_basis co_holds we hp A tg ⟨K, normal_of_ch chK⟩
  replace F5 := fun c a => F5 ζ.1 c a fun u h => (hK u h).2
  obtain ⟨S, fS, hS⟩ := nearOne_and (nearOne_and (nearOne_and E4 F4) (gN N).1) (nearOne_and (k2_root X μ) ⟨S₀, f₀, fun _ m => m⟩)
  obtain ⟨U, hU⟩ := p3_op' hp A.mp.rc.1 fS
  have z0 : ∀ σ : padicAbsGaloisGroup p, σ • (0 : ℂ_[p]) = 0 := fun σ => map_zero (galoisExtendCompletion σ)
  have ex : ∀ T ∈ Submodule.span ℂ_[p] (lg '' 𝒦), ∀ l a, (∀ u ∈ O, E a u = l u) → ∀ u ∈ O, T l u = ∑ i, a i * T (E (Pi.single i 1)) u := fun T m l a e u n => by
    rw [← (p3_sum (op T m) _ a (d1_zero O) fun i => E1 _).2 u n, ← (op T m).cg O ch _ _ e n]
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']
  obtain ⟨a, ha⟩ := F2 _ (zK z₀)
  refine (weightedGaloisAction_eigenvector_induction tt hp U k' (W := fun a => (∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ ∀ u ∈ K, F a u = c u) ∧ ∀ j, k' j ≠ 0 → a j = 0)
    (Φ := fun a => ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ (∀ u ∈ K, F a u = c u) ∧ ∀ b, (∀ u ∈ K, F b u = T₁ c u) → ∀ j, k' j ≠ 0 → b j = 0)
    (fun t v v' ⟨⟨c, z, e⟩, o⟩ ⟨⟨c', z', e'⟩, o'⟩ => ⟨⟨_, d1_lin t z z', fun u m => by simp [e u m, e' u m]⟩, fun j n => by simp [o j n, o' j n]⟩) ?_
    ⟨0, ζ.2.1, by simp, fun b e => (F5 _ b e).1 ((F5 _ 0 fun u m => by simp [p3_z0 (op _ T₀) (hK u m).1]).2 fun _ _ => rfl)⟩ ?_ ?_ a ⟨⟨_, z₀, ha⟩, (F5 _ _ ha).1 b₀⟩).elim fun c ⟨z, e, b⟩ => ?_
  rotate_right
  · obtain ⟨d, hd⟩ := F2 _ (zK (zT _ T₀ z₀))
    exact (F5 _ _ hd).2 (b d fun u m => (hd u m).trans ((op _ T₀).cg _ chK _ _ (fun u m => (ha u m).symm.trans (e u m)) m))
  · rintro σ m' v ⟨⟨c, z, e⟩, o⟩
    obtain ⟨s, m, rfl⟩ := (hU σ).1 m'
    obtain ⟨⟨⟨-, a⟩, κ, g, b⟩, d, -⟩ := hS s m
    refine ⟨⟨_, d1_mono le_rfl (cocycle_comp_mulAut (cocycle_galoisExtendCompletion z (X.res s)) _ (sy g.1) (ch _ (sy g.1))) fun u n => ?_, fun u n => ?_⟩, fun j n => by rw [weightedGaloisAction, o j n, z0, mul_zero]⟩
    · have n' := (ch _ (sy g.1) u).2 n
      have := (ζ.2.1.2.2.2 _ n' _ (NO (b (κ.symm u)))).1
      rw [ζN _ (b _), mul_inv_cancel_left, κ.apply_symm_apply, mul_one] at this
      exact this.trans (d _ (tr _ n')).symm
    · have n' := (chK _ (sy g.1) u).2 n
      have := a κ g v _ n'
      rwa [κ.apply_symm_apply, e _ n'] at this
  · rintro t v v' ⟨c, z, e, o⟩ ⟨c', z', e', o'⟩
    refine ⟨_, d1_lin t z z', fun u m => by simp [e u m, e' u m], fun b q => (F5 _ b q).1 ?_⟩
    obtain ⟨d, hd⟩ := F2 _ (zK (zT _ T₀ z))
    obtain ⟨d', hd'⟩ := F2 _ (zK (zT _ T₀ z'))
    exact (F5 _ (t • d + d') fun u m => by simp [hd u m, hd' u m, (op _ T₀).lin _ _ _ t z z' u (hK u m).1]).2 fun j n => by simp [o d hd j n, o' d' hd' j n]
  rintro a j ⟨⟨c, z, e⟩, o⟩ a1 ei -
  rw [show k' j = 0 from by_contra fun n => one_ne_zero (a1.symm.trans (o j n))] at ei
  refine ⟨c, z, e, fun b hb => ?_⟩
  let w : (I × I) ⊕ J → ℤ := Sum.elim (fun i => k i.2 - k i.1) k'
  let Rp := fun (v : (I × I) ⊕ J → ℂ_[p]) (T : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]) => (∀ i, ∀ u ∈ O, E (fun i' => v (.inl (i, i'))) u = T (E (Pi.single i 1)) u) ∧ ∀ u ∈ K, F (fun j => v (.inr j)) u = T c u
  have st : ∀ s ∈ X.PointwiseFixingSubgroup S, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ v T, ∀ T' ∈ Submodule.span ℂ_[p] (lg '' 𝒦), Rp v T →
      (∀ ψ c c' : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → (∀ u ∈ O, c' (κ u) = X.res s • c u) → ∀ u ∈ O, T' c' (κ u) = X.res s • T c u) → Rp (weightedGaloisAction w (X.res s) v) T' := fun s m κ g v T T' n q H => by
    obtain ⟨⟨⟨a1, a2⟩, -⟩, -⟩ := hS s m
    refine ⟨fun i u o => ?_, fun u o => ?_⟩
    · have o' := (ch _ (sy g.1) u).2 o
      have := H _ _ _ (E1 (Pi.single i 1)) (a1 κ g _) _ o'
      rw [← q.1 i _ o', ← a1 κ g _ _ o', κ.apply_symm_apply, ex _ n _ _ (fun _ _ => rfl) u o, Finset.sum_eq_single i (fun j _ y => by rw [weightedGaloisAction, Pi.single_eq_of_ne y, z0, mul_zero, zero_mul]) (by simp),
        weightedGaloisAction, Pi.single_eq_same, show X.res s • (1 : ℂ_[p]) = 1 from map_one (galoisExtendCompletion _), mul_one] at this
      refine mul_left_cancel₀ (zpow_ne_zero (k i) (cyclotomicScalar_ne_zero (X.res s))) (Eq.trans ?_ this.symm)
      refine (congrFun (E.map_smul _ _) u).symm.trans (congrFun (congrArg E (funext fun j => ?_)) u)
      simp only [weightedGaloisAction, w, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, ← mul_assoc, ← zpow_add₀ (cyclotomicScalar_ne_zero (X.res s)), add_sub_cancel]
    · have o' := (chK _ (sy g.1) u).2 o
      have := H _ _ (fun u => X.res s • c (κ.symm u)) z (fun u _ => by rw [κ.symm_apply_apply]) _ (hK _ o').1
      rw [← q.2 _ o', ← a2 κ g _ _ o', κ.apply_symm_apply] at this
      refine this.symm.trans ((op _ n).cg _ chK _ _ (fun u o => ?_) o)
      have o' := (chK _ (sy g.1) u).2 o
      rw [← e _ o', ← a2 κ g _ _ o', κ.apply_symm_apply, ei _ ((hU _).2 ⟨s, m, rfl⟩), zpow_zero, one_smul, e u o]
  have ln : ∀ (t : ℂ_[p]) v v' T T', Rp v T → Rp v' T' → Rp (t • v + v') (t • T + T') := fun t v v' T T' q q' =>
    ⟨fun i u m => (congrFun ((E.map_add (t • _) _).trans (congrArg (· + _) (E.map_smul _ _))) u).trans (congrArg₂ (t * · + ·) (q.1 i u m) (q'.1 i u m)),
      fun u m => (congrFun ((F.map_add (t • _) _).trans (congrArg (· + _) (F.map_smul _ _))) u).trans (congrArg₂ (t * · + ·) (q.2 u m) (q'.2 u m))⟩
  choose M hM using fun i => E2 _ (z1 _ T₀ (E1 (Pi.single i 1)))
  refine weightedGaloisAction_eigenvector_induction tt hp U w (W := fun v => ∃ T ∈ Submodule.span ℂ_[p] (lg '' 𝒦), Rp v T) (Φ := fun v => ∀ j, k' j ≠ 0 → v (.inr j) = 0)
    (fun t v v' ⟨T, m, q⟩ ⟨T', m', q'⟩ => ⟨_, add_mem (Submodule.smul_mem _ t m) m', ln t _ _ _ _ q q'⟩) ?_ (fun _ _ => rfl) (fun t v v' o o' j n => by simp [o j n, o' j n]) ?_
    (Sum.elim (fun i => M i.1 i.2) b) ⟨_, T₀, hM, hb⟩
  · rintro σ m' v ⟨T, n, q⟩
    obtain ⟨s, m, rfl⟩ := (hU σ).1 m'
    obtain ⟨⟨-, κ, g, -⟩, -, d⟩ := hS s m
    obtain ⟨T', n', H⟩ := cj s d κ g T n
    exact ⟨T', n', st s m κ g v T T' n' q H⟩
  rintro v j ⟨T, n, q⟩ - ev wt
  by_cases j1 : w j = -1
  swap
  · exact fun i y => wt _ fun y' => j1 (y'.symm.trans ((hk' i).resolve_left y))
  rw [j1] at ev wt
  refine (F5 _ _ q.2).1 ((zeros_lemma_holds p X hp A.t A.B A.mp.rc.1 A.mp.rc.2.1).1 _ ((rj p Y St' O h x fr ch X A i₀ i₀).2.2.1 ζ _ ⟨μ, tr⟩ (zT _ n z)) fun fi => ?_)
  obtain ⟨l, m, V, lf, hV⟩ := ky _ (preimage_mem_comap fi.compl_mem_cofinite)
  refine (p3_leaf qe wa ga rj l1 St' fr ch A tg en a₀ ζ tr x0 lf (op T n) (fun j u o => exists_isGermAt_of_mem_span lf.hb.1 ζ (fun ψ => kc O x i₀ ψ.1 j) u (by
    rintro _ ⟨κ, y, rfl⟩
    exact (p1 p Y St' O h x fr ch κ (sK κ y)).1 l i₀ j lf.hb.1 u o ζ ⟨μ, tr⟩) T n) (fun u o => ?_) ⟨S, fS, fun s m κ g ψ' ψ c c' z z' y => ?_⟩ z ((F5 _ _ e).2 o)).elim fun i hi => hV i ⟨_, hi, rfl⟩
  · obtain ⟨d, hd⟩ := E2 _ lf.hb.1.1
    obtain ⟨S', fS', hS'⟩ := nearOne_and (nearOne_and E4 (gN N).1) lf.hb.2.1.2
    obtain ⟨U', hU'⟩ := p3_op' hp A.mp.rc.1 fS'
    rw [ex T n l d hd u o]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero.2 ((hk i).imp (fun y => (tt p U' _ hp).1 (-1) (fun σ m' => ?_) (by simp)) fun y => ?_)
    · obtain ⟨s, m, rfl⟩ := (hU' σ).1 m'
      obtain ⟨⟨a1, κ, g, -⟩, a2⟩ := hS' s m
      have := congrFun (E3 (cyclotomicScalar (X.res s) • weightedGaloisAction k (X.res s) d - d) fun u o => by
        have o' := (ch _ (sy g.1) u).2 o
        have b1 := a1 κ g d _ o'
        have b2 := a2 κ g _ o'
        rw [κ.apply_symm_apply] at b1 b2
        rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, b1, hd _ o, hd _ o', b2, pow_one]
        exact sub_self _) i
      rw [Pi.sub_apply, Pi.smul_apply, weightedGaloisAction, y, zpow_zero, one_mul, Pi.zero_apply, sub_eq_zero] at this
      rw [zpow_neg_one, eq_inv_mul_iff_mul_eq₀ (cyclotomicScalar_ne_zero _)]
      exact this
    · rw [← q.1 i u o, show (fun i' => v (.inl (i, i'))) = 0 from funext fun i' => wt _ (by rcases hk i' with t | t <;> simp [w, t, y]), map_zero]
      rfl
  · obtain ⟨T', n', H⟩ := cj s (hS s m).2.2 κ g T n
    have q' := ln (-(cyclotomicScalar (X.res s))⁻¹) _ _ _ _ q (st s m κ g v T T' n' q H)
    have n'' := add_mem (Submodule.smul_mem _ (-(cyclotomicScalar (X.res s))⁻¹) n) n'
    rw [ev _ ((hU _).2 ⟨s, m, rfl⟩), zpow_neg_one, neg_smul _ v, neg_add_cancel] at q'
    obtain ⟨α, hα⟩ := sc _ n'' (fun l y u o => by
      obtain ⟨d, hd⟩ := E2 _ y
      rw [ex _ n'' l d hd u o]
      exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((q'.1 i u o).symm.trans (congrFun E.map_zero u))) ψ'
    obtain ⟨β, hβ⟩ := hα c' z'
    refine ⟨α, β, fun u o => ?_⟩
    have := hβ _ ((ch κ g.1 u).2 o)
    rw [← H ψ c c' z y u o]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply] at this ⊢
    linear_combination -this
end ProPGrothendieck.HyperbolicCurves
