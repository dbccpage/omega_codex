import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.RationalRelations

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime]
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {d : ℕ} {y : Fin d → Q} {l : Fin d → Q → ℂ_[p]}
variable (O y l) in
def P2c : Prop := (∀ i, y i ∈ O ∧ NodalCurveWithGroup.IsCharacterCocyclePair O 1 (l i) ∧ (∀ u ∈ O, ‖l i u‖ ≤ 1) ∧ ∀ j, l i (y j) = (1 : Matrix _ _ ℂ_[p]) i j) ∧
  ∀ u ∈ O, ∃ n : Fin d → ℤ_[p], ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair O 1 m → m u = ∑ i, zC p (n i) * m (y i)
variable (h : P2c O y l)
include h
theorem p2_co {u : Q} {n : Fin d → ℤ_[p]} (e : ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair O 1 m → m u = ∑ i, zC p (n i) * m (y i)) (i : Fin d) : zC p (n i) = l i u := by
  simp [e _ (h.1 i).2.1, (h.1 i).2.2.2, Matrix.one_apply]
theorem p2_rep {m : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 m) : ∀ u ∈ O, m u = ∑ i, l i u * m (y i) := fun u hu => by
  obtain ⟨n, e⟩ := h.2 u hu
  simp only [← p2_co h e, ← e m z]
theorem p2_rho (ch : SubgroupLayerCondition O) : ∃ ρ : MulAut Q → Matrix (Fin d) (Fin d) ℤ_[p], ∀ κ : MulAut Q, Continuous κ → (∀ i j, zC p (ρ κ i j) = l i (κ (y j))) ∧ (ρ κ = 1 → IsTrivialOnHoms p O κ) ∧
      ∀ κ' : MulAut Q, Continuous κ' → ρ (κ * κ') = ρ κ * ρ κ' := by
  choose! n hn using h.2
  have K : ∀ κ : MulAut Q, Continuous κ → E1k O (1 : Q → ℂ_[p]) κ := fun κ c => ⟨c, fun u hu => ⟨(ch κ c u).2 hu, rfl⟩⟩
  have m := fun κ c j => ((K κ c).2 _ (h.1 j).1).1
  have a : ∀ κ : MulAut Q, Continuous κ → ∀ i j, zC p (n (κ (y j)) i) = l i (κ (y j)) := fun κ c i j => p2_co h (hn _ (m κ c j)) i
  refine ⟨fun κ => .of fun i j => n (κ (y j)) i, fun κ c => ⟨a κ c, fun o => ⟨c, fun l z u hu => (hn u hu _ (e1_comp z (K κ c))).trans (.trans (Finset.sum_congr rfl fun j _ => ?_) (hn u hu _ z).symm)⟩, fun κ' c' => ?_⟩⟩
  · have : ∀ i, n (κ (y j)) i = (1 : Matrix _ _ ℤ_[p]) i j := fun i => congrFun (congrFun o i) j
    simp [hn _ (m κ c j) _ z, this, Matrix.one_apply]
  · ext i j
    refine e1_iso.injective ((a (κ * κ') (c.comp c') i j).trans ((hn _ (m κ' c' j) _ (e1_comp (h.1 i).2.1 (K κ c))).trans ?_))
    simp [Matrix.mul_apply, a κ c, mul_comm]
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem exists_openSubgroup_trivialOnFrattini (o : IsOpen (O : Set Q)) (ch : SubgroupLayerCondition O) : ∃ N : OpenSubgroup Q, ∀ κ : MulAut Q, Continuous κ → (∀ u, u⁻¹ * κ u ∈ N) → ActsTriviallyOnFrattiniQuotient p O κ := by
  let e : Q → Fin d → ℂ_[p] := fun u i => l i u
  have ce : ContinuousOn e O := continuousOn_pi.2 fun i => (h.1 i).2.1.2.1
  have e0 : e 1 = 0 := funext fun i => e1_one (h.1 i).2.1
  have su : ∀ n : Fin d → ℤ_[p], zC p ∘ n ∈ e '' O := fun n => by
    let T : AddSubmonoid (Fin d → ℂ_[p]) := ⟨⟨e '' O, by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨_, mul_mem ha hb, funext fun i => by simpa using ((h.1 i).2.1.2.2.2 a ha b hb).2⟩⟩, 1, one_mem O, e0⟩
    refine (DenseRange.piMap fun _ : Fin d => PadicInt.denseRange_natCast (p := p)).induction_on n
      (((O.isClosed_of_isOpen o).isCompact.image_of_continuousOn ce).isClosed.preimage (continuous_pi fun i => e1_iso.continuous.comp (continuous_apply i))) fun m => ?_
    have : zC p ∘ Pi.map (fun _ => Nat.cast) m = ∑ j, m j • e (y j) := funext fun i => by simp [e, (h.1 i).2.2.2, Matrix.one_apply]
    rw [this]
    exact T.sum_mem fun j _ => T.nsmul_mem ⟨_, (h.1 j).1, rfl⟩ _
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (ce.isOpen_inter_preimage o (Metric.isOpen_ball (x := 0) (ε := 1))) ⟨one_mem O, by simp [e0]⟩
  refine ⟨N.toOpenSubgroup, fun κ c k => ⟨c, ch κ c, fun u hu => ?_⟩⟩
  obtain ⟨m, b⟩ := hN (k u)
  obtain ⟨n, hn⟩ := h.2 _ m
  choose n' e' using fun i => (PadicInt.norm_lt_one_iff_dvd (n i)).1 (by
    rw [← norm_padicInt_cast_padicComplex, p2_co h hn]; exact (norm_le_pi_norm (e _) i).trans_lt (mem_ball_zero_iff.1 b))
  obtain ⟨v, hv, q⟩ := su n'
  refine ⟨v, hv, fun f z => ?_⟩
  have := (z.2.2.2 u hu _ m).2
  rw [mul_inv_cancel_left, hn f z] at this
  simp only [this, p2_rep h z v hv, Finset.mul_sum, e', map_mul, map_natCast, Pi.one_apply, one_mul, mul_assoc, show ∀ i, l i v = zC p (n' i) from congrFun q]
end
theorem exists_dualBasis_and_character_sub_one_bound (qe : CharacterDiscOfFreeGroup) (Y : ClosedProPSurfaceGroup p) (st : NodalCurveWithGroup p Y.Q Y.g) {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (s : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) :
    (∃ (d : ℕ) (y : Fin d → Y.Q) (l : Fin d → Y.Q → ℂ_[p]), P2c O y l) ∧ ∀ ψ : CharacterSpace₂ p O, ∃ δ < (1 : ℝ), 0 ≤ δ ∧ ∀ u ∈ O, ‖ψ.1 u - 1‖ ≤ δ := by
  classical
  obtain ⟨q1, -, q3⟩ := qe p Y st O h x s ch
  obtain ⟨-, -, s1, s2⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 h x s
  refine ⟨?_, fun ψ => ⟨‖ψ.1 ∘ x - 1‖, (pi_norm_lt_iff one_pos).2 ((q1 _).2 ⟨ψ, rfl⟩), norm_nonneg _, fun u hu => ?_⟩⟩
  · have σ := (Fintype.equivFin (Ix h)).symm
    choose l l1 l2 l3 using fun i => (q3 1 (Pi.single (σ i) 1) (d1_zero O)).2 (by simp [sy])
    refine ⟨_, x ∘ σ, l, fun i => ⟨let ⟨z, e, _⟩ := s.2; show x _ ∈ O from e _ ▸ (z _).2, l1 i, fun u hu => (l3 i u hu).trans (by simp [Pi.norm_single]), fun j => (congrFun (l2 i) (σ j)).trans ?_⟩, fun u hu => ?_⟩
    · simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    · obtain ⟨n, e⟩ := s2 u hu
      exact ⟨n ∘ σ, fun m z => (e m z).trans (σ.sum_comp fun i => zC p (n i) * m (x i)).symm⟩
  · obtain ⟨c, a, b, e⟩ := (q3 ψ.1 (ψ.1 ∘ x - 1) ψ.2.1).2 (by simp [sy, mul_comm])
    exact (congrArg norm ((s1 _ _ _ _ a (e1_bd ψ.2.1) rfl).2 b hu)).ge.trans (e u hu)
theorem p2_E (hp : p ≠ 2) (X : ClosedCurveField p) {t : X.Ω} (ht : Transcendental (Qb p) t) (S : Set X.Ω) : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (ι : E →* X.Au),
    Tendsto ι (𝓝 1) (nearOneFilter₂ X) ∧ ∀ s, s ∈ X.PointwiseFixingSubgroup (insert t S) ↔ ∃ e, ι e = s := by
  let F := IntermediateField.adjoin ℚ_[p] (insert t S)
  have al := ((ev_holds₂ p X hp).2 t ht).1
  have : Algebra.IsAlgebraic F X.Ω := ⟨fun z => (al.1 z).tower_top_of_subalgebra_le
    (A := (IntermediateField.adjoin ℚ_[p] {t}).toSubalgebra) (B := F.toSubalgebra) (IntermediateField.adjoin.mono _ _ _ (by simp))⟩
  have : IsAlgClosure F X.Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  refine ⟨X.Ω ≃ₐ[F] X.Ω, inferInstance, inferInstance, inferInstance, inferInstance, .mk' (fun e => e.restrictScalars ℚ_[p]) fun _ _ => rfl,
    fun A ⟨T, f, k⟩ => mem_map.2 (mem_of_superset ((eventually_all_finite f).2 fun z _ =>
    (stabilizer_isOpen_of_isIntegral (K := F) z).mem_nhds (Subgroup.one_mem _)) fun e he => k _ (mem_Fx_iff_forall_apply_eq.2 he)), fun s => ⟨fun hs => ⟨{ s with commutes' := fun z => ?_ }, rfl⟩, ?_⟩⟩
  · have : F ≤ IntermediateField.fixedField (X.PointwiseFixingSubgroup (insert t S)) := IntermediateField.adjoin_le_iff.2 fun y hy g => mem_Fx_iff_forall_apply_eq.1 g.2 y hy
    exact this z.2 ⟨s, hs⟩
  · rintro ⟨e, rfl⟩
    exact mem_Fx_iff_forall_apply_eq.2 fun z hz => e.commutes ⟨z, IntermediateField.subset_adjoin _ _ hz⟩
theorem p2_of (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (c9 : ProPGrothendieck.HyperbolicCurves.C9) (p1 : ProPGrothendieck.HyperbolicCurves.P1) : ProPGrothendieck.HyperbolicCurves.P2 := by
  intro p _ Y st O h x sy' ch X A tg _ bad
  have hp := Y.odd
  obtain ⟨⟨d, y, l, H⟩, hδ⟩ := exists_dualBasis_and_character_sub_one_bound hB.1 Y st sy' ch
  obtain ⟨ρ, hρ⟩ := p2_rho H ch
  obtain ⟨N, hN⟩ := exists_openSubgroup_trivialOnFrattini H sy'.1 ch
  obtain ⟨⟨-, uq, nr, -⟩⟩ : Nonempty _ := ⟨hB.2.2.2.2.2.2.1 p X hp Y.Q A tg⟩
  obtain ⟨S, fS, hS⟩ := Eventually.and (f := nearOneFilter₂ X) (nr N).1 bad
  obtain ⟨E, _, _, _, _, ι, ti, hι⟩ := p2_E hp X A.mp.rc.1 S
  choose κ g1 g2 using fun e => (hS (ι e) (Fx_le_Fx_of_subset (Set.subset_insert _ _) ((hι _).2 ⟨e, rfl⟩))).1
  have sc := fun e => (hS (ι e) (Fx_le_Fx_of_subset (Set.subset_insert _ _) ((hι _).2 ⟨e, rfl⟩))).2 _ (g1 e)
  have sm := fun e => hN _ (g1 e).1 (g2 e)
  obtain ⟨k, rfl⟩ : ∃ k : E →* MulAut Y.Q, ⇑k = κ := ⟨.mk' κ fun a b => uq _ _ _ (g1 _) (map_mul ι a b ▸ galoisAction_mul (g1 a) (g1 b)), rfl⟩
  have km : ∀ e, ∀ u ∈ O, k e u ∈ O := fun e u => ((sm e).2.1 u).2
  have kc : ∀ u, Continuous fun e => k e u := fun u => continuous_iff_continuousAt.2 fun g => by
    have kt : Tendsto (k · u) (𝓝 1) (𝓝 u) := tendsto_nhds.2 fun W w hu => by
      obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (w.preimage (continuous_const_mul u)) (by simpa using hu)
      exact (ti.eventually (p := fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ U.toOpenSubgroup) (nr U.toOpenSubgroup).1).mono fun e ⟨κ', a, b⟩ => by simpa [uq _ _ _ a (g1 e)] using hU (b u)
    exact (((g1 g).1.tendsto u).comp (kt.comp ((continuous_const_mul g⁻¹).tendsto' _ _ (inv_mul_cancel g)))).congr fun a => by simp
  have cc : ∀ {ψ c : Y.Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ∀ u ∈ O, Continuous fun e => c (k e u) := fun z u hu => z.2.1.comp_continuous (kc u) fun e => km e u hu
  let ρ' : E →* Matrix (Fin d) (Fin d) ℤ_[p] := ⟨⟨ρ ∘ k, Matrix.ext fun i j => e1_iso.injective (((hρ _ (g1 1).1).1 i j).trans (by simp [(H.1 i).2.2.2, Matrix.one_apply, apply_ite]))⟩,
    fun a b => (congrArg ρ (map_mul k a b)).trans ((hρ _ (g1 a).1).2.2 _ (g1 b).1)⟩
  have r0 : ∀ e i j, zC p (ρ' e i j) = l i (k e (y j)) := fun e => (hρ _ (g1 e).1).1
  have rc : Continuous ρ' := continuous_pi fun i => continuous_pi fun j => e1_iso.isEmbedding.continuous_iff.2 ((cc (H.1 i).2.1 _ (H.1 j).1).congr fun e => (r0 e i j).symm)
  refine ⟨_, fS.insert A.t, fun s hs => let ⟨e, q⟩ := (hι s).1 hs; ⟨_, q ▸ g1 e, sm e⟩, fun θ hθ z ψ => ?_⟩
  choose t ht using fun i : θ.support => show ∃ e, k e = i from let ⟨s, hs, a⟩ := hθ i i.2; let ⟨e, q⟩ := (hι s).1 hs; ⟨e, uq _ _ _ (q ▸ g1 e) a⟩
  have lw' : ∀ c u, lw θ c u = ∑ i : θ.support, θ i * lg (k (t i)) c u := fun c u => by
    simp only [lw, Finsupp.sum, ht, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact (Finset.sum_coe_sort _ fun i => θ i * lg i c u).symm
  obtain ⟨δ, d1, d0, d2⟩ := hδ ψ
  choose M hM using fun e => (p1 p Y st O h x sy' ch _ (sm e)).2 δ d1
  obtain ⟨M₀, m0⟩ := ((Set.finite_range t).insert 1).image M |>.bddAbove
  obtain ⟨c₀, hc⟩ := pow_unbounded_of_one_lt M₀ (p2_p1 (p := p))
  let Z : Set (Y.Q → ℂ_[p]) := {c | (NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c ∨ NodalCurveWithGroup.IsCharacterCocyclePair O 1 c) ∧ ∀ u ∈ O, ‖c u‖ ≤ 1}
  have hZ : ∀ c ∈ Z, ∃ ψ', NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c ∧ ∀ u ∈ O, ‖ψ' u - 1‖ ≤ δ ∧ ‖c u‖ ≤ 1 := fun c m =>
    m.1.elim (fun a => ⟨_, a, fun u hu => ⟨d2 u hu, m.2 u hu⟩⟩) fun a => ⟨_, a, fun u hu => ⟨by simpa using d0, m.2 u hu⟩⟩
  have ha : ∀ e, ∀ c ∈ Z, ∀ u ∈ O, ∀ j : ℕ, c (k (e ^ p ^ j) u) - c u - p ^ j * lg (k e) c u ∈ p2B p (2 * j - c₀) := fun e c m u hu j => by
    obtain ⟨ψ', a, b⟩ := hZ c m
    simpa using p2_in (((hM 1 _ (sm e) ψ' c a b u hu j).1.trans (m0 ⟨_, .inl rfl, rfl⟩)).trans hc.le)
  have hb : ∀ i e, ∀ c ∈ Z, ∀ u ∈ O, ∀ j : ℕ, lg (k (t i)) c (k (e ^ p ^ j) u) - lg (k (t i)) c u ∈ p2B p (j - c₀) := fun i e c m u hu j => by
    obtain ⟨ψ', a, b⟩ := hZ c m
    simpa using p2_in (((hM (t i) _ (sm e) ψ' c a b u hu j).2.trans (m0 ⟨_, .inr ⟨i, rfl⟩, rfl⟩)).trans hc.le)
  have tl : ∀ e, ∀ c ∈ Z, ∀ u ∈ O, Tendsto (fun j : ℕ => ((p : ℂ_[p]) ^ j)⁻¹ * (c (k (e ^ p ^ j) u) - c u)) atTop (𝓝 (lg (k e) c u)) := fun e c m u hu =>
    p2_tend (.of_forall fun j => p2_div (ha e c m u hu j))
  have hl : ∀ i, l i ∈ Z ∧ y i ∈ O := fun i => ⟨⟨.inr (H.1 i).2.1, (H.1 i).2.2.1⟩, (H.1 i).1⟩
  choose q hq using fun (ij : Fin d × Fin d) i => show lg (k (t i)) (l ij.1) (y ij.2) ∈ (algebraMap ℚ_[p] ℂ_[p]).fieldRange from
    (AddMonoidHomClass.isometry_of_norm (algebraMap ℚ_[p] ℂ_[p]) padicComplex_norm_algebraMap).isClosedEmbedding.isClosed_range.mem_of_tendsto (tl _ _ (hl _).1 _ (hl _).2) (.of_forall fun j =>
      show _ ∈ (algebraMap ℚ_[p] ℂ_[p]).fieldRange from mul_mem (inv_mem (pow_mem (natCast_mem _ p) j)) (sub_mem ⟨_, r0 _ _ _⟩ ⟨_, (r0 1 ij.1 ij.2).trans (by simp)⟩))
  obtain ⟨W, cl, hW⟩ := p2_S (Z := {c // NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c ∧ ∀ u ∈ O, ‖c u‖ ≤ 1}) (fun c (u : O) => c.1 u) fun u => ψ.1 u - 1
  obtain ⟨a, e⟩ := (hW _).1 (p2_rat W (fun i c u => lg (k (t i)) c.1 u) q (fun a o => by
    obtain ⟨n, n1, n2⟩ := p2_lim k km (fun c m => m.2) ha hb (fun c m => let ⟨_, a, _⟩ := hZ c m; cc a) c9 hp ρ' rc hl r0 a fun i j => by simpa only [← hq (i, j)] using o (i, j)
    refine cl.mem_of_tendsto (b := atTop) (f := fun j c u => ((p : ℂ_[p]) ^ j)⁻¹ * (c.1 (k (n j) u) - c.1 u))
      (tendsto_pi_nhds.2 fun c => tendsto_pi_nhds.2 fun u => by simpa using n2 c.1 ⟨.inl c.2.1, c.2.2⟩ u u.2) (.of_forall fun j => (hW _).2 ?_)
    obtain ⟨α, f⟩ := sc _ ((hρ _ (g1 _).1).2.1 (n1 j)) ψ
    refine ⟨((p : ℂ_[p]) ^ j)⁻¹ * (α - 1), fun c => ?_⟩
    obtain ⟨b, f⟩ := f c.1 c.2.1
    refine ⟨((p : ℂ_[p]) ^ j)⁻¹ * b, funext fun u => ?_⟩
    have := f u u.2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination ((p : ℂ_[p]) ^ j)⁻¹ * this) (fun i => θ i) fun ij => by
      simpa only [lw', ← hq ij] using z _ (H.1 ij.1).2.1 _ (H.1 ij.2).1)
  refine ⟨a, fun c zc => ?_⟩
  obtain ⟨C, hC⟩ := (O.isClosed_of_isOpen sy'.1).isCompact.exists_bound_of_continuousOn zc.2.1
  obtain ⟨r, hr⟩ := NormedField.exists_lt_norm ℂ_[p] (max C 0)
  have r0 : 0 < ‖r‖ := (le_max_right _ _).trans_lt hr
  obtain ⟨c, rfl⟩ : ∃ c', c = r • c' := ⟨r⁻¹ • c, (smul_inv_smul₀ (norm_pos_iff.1 r0) c).symm⟩
  have m : NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c ∧ ∀ u ∈ O, ‖c u‖ ≤ 1 := ⟨by simpa [inv_smul_smul₀ (norm_pos_iff.1 r0)] using d1_lin r⁻¹ zc ψ.2.1, fun u hu =>
    le_of_mul_le_mul_left (by simpa using ((hC u hu).trans (le_max_left _ _)).trans hr.le) r0⟩
  obtain ⟨b, e⟩ := e ⟨c, m⟩
  refine ⟨r * b, fun u hu => ?_⟩
  have f : ∀ i, lg (k (t i)) (r • c) u = r * lg (k (t i)) c u := fun i => Tendsto.limUnder_eq (((tl _ c ⟨.inl m.1, m.2⟩ u hu).const_mul r).congr fun j => by
    simp only [map_pow, Pi.smul_apply, smul_eq_mul]; ring)
  have := congrFun e ⟨u, hu⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, lw', f, mul_left_comm _ r, ← Finset.mul_sum] at this ⊢
  linear_combination r * this
end ProPGrothendieck.HyperbolicCurves
