import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.TwoScalarsTorsion

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : OpenSubgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q}
theorem exists_nhds_eigenvalue_norm_sub_one_le (y : Y.IsSurfaceSystemOf O.toSubgroup x) : ∃ N : OpenSubgroup Y.Q, ∀ (κ : MulAut Y.Q) (l : Y.Q → ℂ_[p]) a, (∀ u, u⁻¹ * κ u ∈ N) → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l ∘ x ≠ 0 →
    (∀ u ∈ O, l (κ u) = a * l u) → ‖a - 1‖ ≤ (p : ℝ)⁻¹ := by
  classical
  have o : ∀ᶠ u in nhds (1 : Y.Q), u ∈ O ∧ ∀ i, ‖NodalCurveWithGroup.hm (p := p) O.toSubgroup x (Pi.single i 1) u‖ < (p : ℝ)⁻¹ := .and (O.isOpen.mem_nhds O.one_mem) (eventually_all.2 fun i =>
    ((Zc_hm_and_hm_comp₂ y _).1.2.1.continuousAt (O.isOpen.mem_nhds O.one_mem)).norm.eventually_lt continuousAt_const (by simpa [trivial_cocycle_map_one (Zc_hm_and_hm_comp₂ y _).1] using (Fact.out : p.Prime).pos))
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_subset_of_mem_nhds _ o
  refine ⟨N.toOpenSubgroup, fun κ l a k z n e => ?_⟩
  refine le_of_mul_le_mul_right (.trans (norm_smul (a - 1) (l ∘ x)).ge ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)) (norm_pos_iff.2 n)
  obtain ⟨m, b⟩ := hN _ (k (x i))
  obtain ⟨v, hv⟩ := ((systemsCocyclesSecondHomology_holds p Y _).2 h x y).2.2.2 _ m
  have := trivial_cocycle_map_mul z ((two_le_and_generators_mem y).2 i) m
  rw [mul_inv_cancel_left, e _ ((two_le_and_generators_mem y).2 i), hv l z] at this
  rw [show ((a - 1) • l ∘ x) i = ∑ j, zC p (v j) * l (x j) by simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]; linear_combination this]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul _ _).trans_le (mul_le_mul ?_ (norm_le_pi_norm (l ∘ x) j) (norm_nonneg _) (by positivity))
  have := b j
  rw [hv _ (Zc_hm_and_hm_comp₂ y _).1] at this
  have q : ∀ k, NodalCurveWithGroup.hm (p := p) O.toSubgroup x (Pi.single j 1) (x k) = Pi.single (M := fun _ => ℂ_[p]) j 1 k := congrFun (Zc_hm_and_hm_comp₂ y _).2
  simpa [q, Pi.single_apply] using this.le
theorem exists_eigenvalue_of_pow_eigenvalue (y : Y.IsSurfaceSystemOf O.toSubgroup x) (ch : SubgroupLayerCondition O.toSubgroup) {κ : MulAut Y.Q} (k : Continuous κ) (b : ∀ (l : Y.Q → ℂ_[p]) a, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l ∘ x ≠ 0 → (∀ u ∈ O, l (κ u) = a * l u) → ‖a - 1‖ ≤ (p : ℝ)⁻¹)
    {e : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 e) {M : ℕ} {ν : ℂ_[p]} (m : M ≠ 0) (n : ν ≠ 0) (t : ∀ u ∈ O, e ((κ ^ M) u) = ν * e u) : ∃ a, ∀ u ∈ O, e (κ u) = a * e u := by
  choose v hv using fun i => ((systemsCocyclesSecondHomology_holds p Y _).2 h x y).2.2.2 _ ((ch κ k _).2 ((two_le_and_generators_mem y).2 i))
  let K : Module.End ℂ_[p] (Ix h → ℂ_[p]) := Matrix.toLin' (.of fun i j => zC p (v i j))
  have k1 : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → K (l ∘ x) = (l ∘ κ) ∘ x := fun l z => funext fun i => (hv i l z).symm
  have k2 : ∀ n : ℕ, (K ^ n) (e ∘ x) = (e ∘ ⇑(κ ^ n)) ∘ x := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, k1 _ (cocycle_comp_of_continuous ch (continuous_aut_pow_of_continuous k n) z), pow_succ]; rfl
  have k3 : ∀ l (a : ℂ_[p]), NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → K (l ∘ x) = a • l ∘ x → ∀ u ∈ O, l (κ u) = a * l u := fun l a z o u m => by
    simpa using cocycle_eq_on_of_comp_generators_eq y (cocycle_comp_of_continuous ch k z) (d1_lin a z (d1_zero _)) (by rw [← k1 l z, o, add_zero]; rfl) u m
  have k4 : ∀ (a : ℂ_[p]) w, w ≠ 0 → K w = a • w → ‖a - 1‖ ≤ (p : ℝ)⁻¹ := fun a w o q => by
    rw [← (Zc_hm_and_hm_comp₂ y w).2] at o q
    exact b _ a (Zc_hm_and_hm_comp₂ y w).1 o (k3 _ a (Zc_hm_and_hm_comp₂ y w).1 q)
  exact (exists_eigenvalue_of_pow_of_unique K m n ((k2 M).trans (funext fun i => t _ ((two_le_and_generators_mem y).2 i))) fun a b w w' o o' q q' r r' =>
    pow_injective_of_norm_sub_one_le Y.odd (k4 a w o q) (k4 b w' o' q') m (r.trans r'.symm)).imp fun a => k3 e a z
theorem two_scalars_of_lemmas (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (gz : ProPGrothendieck.HyperbolicCurves.FourZerosIndependent) (lkg : ProPGrothendieck.HyperbolicCurves.LKg) (_cq : ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (iq : ProPGrothendieck.HyperbolicCurves.KernelIsotropy)
    (p4 : ProPGrothendieck.HyperbolicCurves.P4) (p5 : ProPGrothendieck.HyperbolicCurves.P5) (tj : ProPGrothendieck.HyperbolicCurves.MapOfPreservedKernels) (av2 : ProPGrothendieck.HyperbolicCurves.AutomorphismSubgroupStatement) : ProPGrothendieck.HyperbolicCurves.EQ' := by
  intro p _ X Y S A tg nc N
  by_contra! bad
  obtain ⟨N', gz⟩ := gz p X Y S A tg nc
  have D : deepPowerActsByTwoScalars A := fun N₁ => by
    obtain ⟨O, le, ch, p5⟩ := p5 p X Y A tg nc (N₁ ⊓ (N ⊓ N'))
    obtain ⟨h, x, y⟩ := (systemsCocyclesSecondHomology_holds p Y _).1 O.isOpen
    obtain ⟨T, f, hT⟩ := nearOne_and (p4 p Y S _ h x y ch X A tg nc (lkg p X Y.odd Y.Q A ⟨O, normal_of_ch ch⟩ tg (gz _ (fun _ o => (le o).2.2) h x y ch)) (bad O (fun _ o => (le o).2.1) ch))
      (iq p Y S _ h x y ch X A tg nc).2
    refine ⟨O, fun _ o => (le o).1, ch, T, f, fun s m κ g => ?_⟩
    obtain ⟨A₁, cm⟩ := exists_curve_cm_of_continuous A g.1
    obtain ⟨k, k0, μ, a⟩ := p5 κ A₁ g.1 cm ((hT s m).1 κ g A₁ cm)
    refine ⟨k, k0, μ, actsByTwoScalars_of_similitude hB iq S tg nc y ch (continuous_aut_pow_of_continuous g.1 k) a fun l l' z z' => ?_⟩
    rw [(hT _ (pow_mem m k)).2 _ (ga_pow_pow g k) l l' z z', map_pow, Units.val_pow_eq_pow_val, map_pow]
  obtain ⟨O, -, ch, D0⟩ := D ⊤
  obtain ⟨h, x, y⟩ := (systemsCocyclesSecondHomology_holds p Y _).1 O.isOpen
  obtain ⟨l, z, b⟩ := exists_cocycle_form_ne_zero hB iq S tg nc y ch
  obtain ⟨e, we, be, u, uo, eu⟩ := exists_weight_zero_form_eq_zero_ne_zero hB iq S tg nc y ch
  obtain ⟨N₂, nb⟩ := exists_nhds_eigenvalue_norm_sub_one_le y
  refine pow_ne_zero 2 eu (eq_zero_of_smul_eq_char_zpow_mul Y.odd A.mp.rc.1 hB.2.2.2.2.1 one_ne_zero (nearOne_mono (nearOne_and (nearOne_and ((hB.2.2.2.2.2.2.1 p X Y.odd Y.Q A tg).2.2.1 N₂).1 D0) (nearOne_and we.2
    (R' := fun s => s A.t = A.t) ⟨{A.t}, Set.finite_singleton _, fun s m => mem_Fx_iff_forall_apply_eq.1 m _ rfl⟩)) fun s ⟨⟨⟨κ, g, k⟩, d⟩, w, st⟩ c1 => ?_))
  obtain ⟨m, m0, μ, L⟩ := d κ g
  obtain ⟨j, j0, r⟩ := exists_scalar_pow_sq_eq_character_pow tj av2 tg (curve_na_holds hB S tg) D ch st g L z b we.1 be uo eu
  have L' := (actsByTwoScalars_pow ch (continuous_aut_pow_of_continuous g.1 m) L j e we.1).2 be
  have n : μ ^ j ≠ 0 := fun o => pow_ne_zero j (pow_ne_zero m ((X.χ s).isUnit.map (zC p)).ne_zero) (by rw [← r, o, zero_pow two_ne_zero])
  rw [← pow_mul] at L'
  have t : ∀ u ∈ O, e ((κ ^ (m * j)) u) = μ ^ j * e u := fun u o => mul_left_cancel₀ n (by rw [L' u o, ← r]; ring)
  obtain ⟨a, ha⟩ := exists_eigenvalue_of_pow_eigenvalue y ch g.1 (fun l a => nb κ l a k) we.1 (mul_ne_zero m0 j0) n t
  have t' : ∀ n : ℕ, e ((κ ^ n) u) = a ^ n * e u := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', MulAut.mul_apply, ha _ ((ch _ (continuous_aut_pow_of_continuous g.1 n) u).2 uo), ih]; ring
  have a2 : a ^ 2 = zC p (X.χ s) := pow_injective_of_norm_sub_one_le Y.odd (norm_pow_sub_one_le_and_padicLogNearOne_pow Y.odd (nb κ e a k we.1 (fun o => eu (cocycle_eq_on_of_comp_generators_eq y we.1 (d1_zero _) o u uo)) ha) 2).1 c1 (mul_ne_zero m0 j0) (by
    rw [← pow_mul, mul_comm 2, pow_mul, mul_right_cancel₀ eu ((t' _).symm.trans (t u uo)), r, pow_mul])
  have := w κ g u uo
  rw [ha u uo, pow_zero, one_mul] at this
  rw [zpow_one, ← a2, ← mul_pow, this]
  exact map_pow (galoisExtendCompletion (X.res s)) _ _
end ProPGrothendieck.HyperbolicCurves
