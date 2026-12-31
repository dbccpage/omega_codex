import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.ConvergenceRate

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves.MetabelianOpenCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem quotientsConvergeUniformly_of_small₂ {Y : rfG p} {O : Subgroup Y.Q} {h : ℕ} {x : GeneratorIndex₄ h → Y.Q} (qe : CharacterDiscCoordinates) (p1 : P1) (S : Unit) (sx : Y.IsOpenFreeProPBasis O x) (ch : SubgroupLayerCondition O) {κ : MulAut Y.Q} (sm : ActsTriviallyOnFrattiniQuotient p O κ) : quotientsConvergeUniformly p O κ := by
  classical
  refine ⟨sm.1, fun ψ c z => ?_⟩
  obtain ⟨e1, -, e3⟩ := qe p Y S O h x sx ch
  have xO : ∀ i, x i ∈ O := fun i => sx.2.elim fun z o => o.1 i ▸ (z i).2
  obtain ⟨c₀, z₀, a, b⟩ := (e3 ψ (ψ ∘ x - 1) (dp_z0 z)).2 trivial
  have e := (uqS sx _ _ _ _ z₀ (cocycle_character_sub_one₂ z) rfl).2 a
  obtain ⟨M, hM⟩ := (p1 p Y S O h x sx ch κ sm).2 ‖ψ ∘ x - 1‖ ((pi_norm_lt_iff one_pos).2 ((e1 (ψ ∘ x)).2
    ⟨⟨fun u => if u ∈ O then ψ u else 0, d1_mono le_rfl (dp_z0 z) fun u m => if_pos m, fun u m => if_neg m⟩, funext fun i => if_pos (xO i)⟩))
  obtain ⟨B, hB⟩ := (O.isClosed_of_isOpen sx.1).isCompact.exists_bound_of_continuousOn z.2.1
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℂ_[p] (max B 0)
  have t0 : 0 < ‖t‖ := (le_max_right _ _).trans_lt ht
  replace hM := hM κ sm ψ _ (d1_lin t⁻¹ z (dp_z0 z)) fun u m => ⟨(congrArg norm (e m)).symm.trans_le (b u m), by
    simpa [inv_mul_le_one₀ t0] using (hB u m).trans ((le_max_left _ _).trans ht.le)⟩
  have T : TendstoUniformlyOn (autDifferenceQuotient κ c) (t • lg κ (t⁻¹ • c + 0)) atTop O := Metric.tendstoUniformlyOn_iff.2 fun ε ε0 =>
    (((p3_pt (p := p)).norm.const_mul (‖t‖ * M)).eventually (eventually_lt_nhds (by simpa using ε0))).mono fun k hk u m => by
      refine lt_of_le_of_lt ?_ hk
      have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have := (hM u m k).1
      rw [dist_comm, dist_eq_norm, show autDifferenceQuotient κ c k u - (t • lg κ (t⁻¹ • c + 0)) u = t * ((p : ℂ_[p]) ^ k)⁻¹ *
        ((t⁻¹ • c + 0) ((κ ^ p ^ k) u) - (t⁻¹ • c + 0) u - (p : ℂ_[p]) ^ k * lg κ (t⁻¹ • c + 0) u) from by
          have := norm_pos_iff.1 t0
          have := p3_p0 (p := p) k
          simp only [autDifferenceQuotient, add_zero, Pi.smul_apply, smul_eq_mul]; field_simp, norm_mul, norm_mul, norm_inv, norm_pow, mp_norm_p, inv_pow, inv_inv, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ t0.le
      rw [le_mul_inv_iff₀ (by positivity)]
      exact le_of_eq_of_le (by ring) this
  exact T.congr_right fun u m => (log_eq_of_tendsto_autDifferenceQuotient (T.tendsto_at m)).symm
theorem exists_dual_homs_and_character_near_one (qe : CharacterDiscCoordinates) (Y : rfG p) (st : Unit) {O : Subgroup Y.Q} {h : ℕ} {x : GeneratorIndex₄ h → Y.Q} (s : Y.IsOpenFreeProPBasis O x) (ch : SubgroupLayerCondition O) :
    (∃ (d : ℕ) (y : Fin d → Y.Q) (l : Fin d → Y.Q → ℂ_[p]), P2c O y l) ∧ ∀ ψ : CharacterSpace₂ p O, ∃ δ < (1 : ℝ), 0 ≤ δ ∧ ∀ u ∈ O, ‖ψ.1 u - 1‖ ≤ δ := by
  classical
  obtain ⟨q1, -, q3⟩ := qe p Y st O h x s ch
  have s1 := uqS s
  have s2 := (exponentialLogarithm_ec_holds p Y.Q O h x Y.odd (syF s).1 (syF s).2).2.2.2.2.2
  refine ⟨?_, fun ψ => ⟨‖ψ.1 ∘ x - 1‖, (pi_norm_lt_iff one_pos).2 ((q1 _).2 ⟨ψ, rfl⟩), norm_nonneg _, fun u hu => ?_⟩⟩
  · have σ := (Fintype.equivFin (GeneratorIndex₄ h)).symm
    choose l l1 l2 l3 using fun i => (q3 1 (Pi.single (σ i) 1) (d1_zero O)).2 trivial
    refine ⟨_, x ∘ σ, l, fun i => ⟨let ⟨z, e, _⟩ := s.2; show x _ ∈ O from e _ ▸ (z _).2, l1 i, fun u hu => (l3 i u hu).trans (by simp [Pi.norm_single]), fun j => (congrFun (l2 i) (σ j)).trans ?_⟩, fun u hu => ?_⟩
    · simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    · obtain ⟨n, e⟩ := s2 u hu
      exact ⟨n ∘ σ, fun m z => (e m z).trans (σ.sum_comp fun i => zC p (n i) * m (x i)).symm⟩
  · obtain ⟨c, a, b, e⟩ := (q3 ψ.1 (ψ.1 ∘ x - 1) ψ.2.1).2 trivial
    exact (congrArg norm ((s1 _ _ _ _ a (e1_bd ψ.2.1) rfl).2 b hu)).ge.trans (e u hu)
section
variable {X : ClosedCurveField p} {Y : rfG p} {O : Subgroup Y.Q} {ψ c : Y.Q → ℂ_[p]} {h : ℕ} {x : GeneratorIndex₄ h → Y.Q} {i : GeneratorIndex₄ h}
variable (O ψ) in
def p3F (Λ : (Y.Q → ℂ_[p]) → ℂ_[p]) : Prop := (∀ c c', NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → Set.EqOn c c' O → Λ c = Λ c') ∧
  (∀ (a : ℂ_[p]) c c', NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O ψ c' → Λ (a • c + c') = a * Λ c + Λ c') ∧ Λ (ψ - 1) = 0
theorem cocycle_sum_smul_and_functional_sum {I : Type} (s : Finset I) (a : I → ℂ_[p]) {f : I → Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (hf : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (f i)) :
    NodalCurveWithGroup.IsCharacterCocyclePair O ψ (∑ i ∈ s, a i • f i) ∧ ∀ Λ, p3F O ψ Λ → Λ (∑ i ∈ s, a i • f i) = ∑ i ∈ s, Λ (f i) * a i := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨z, fun Λ h => by simpa using h.2.1 1 0 0 z z⟩
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    exact ⟨d1_lin _ (hf i) ih.1, fun Λ h => by rw [h.2.1 _ _ _ (hf i) ih.1, ih.2 Λ h, mul_comm]⟩
theorem exists_functional_eq_sum_basis_cocycles (sx : Y.IsOpenFreeProPBasis O x) (kk : ∀ j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (kc O x i ψ j) ∧ kc O x i ψ j ∘ x = Pi.single j 1) (n : ψ (x i) - 1 ≠ 0) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) :
    ∃ w : Fin h → ℂ_[p], ∀ Λ, p3F O ψ Λ → Λ c = ∑ j, Λ (kc O x i ψ (i.succAbove j)) * w j := by
  obtain ⟨a, b⟩ := cocycle_sum_smul_and_functional_sum Finset.univ (fun j => c (x (i.succAbove j)) - c (x i) / (ψ (x i) - 1) * (ψ (x (i.succAbove j)) - 1)) (dp_z0 z) fun j => (kk (i.succAbove j)).1
  refine ⟨_, fun Λ H => .trans ?_ (b Λ H)⟩
  rw [H.1 _ _ z ((uqS sx _ _ _ _ z (d1_lin (c (x i) / (ψ (x i) - 1)) (cocycle_character_sub_one₂ z) a) rfl).2 (funext fun k => ?_)), H.2.1 _ _ _ (cocycle_character_sub_one₂ z) a, H.2.2, mul_zero, zero_add]
  have q : ∀ j k, kc O x i ψ j (x k) = Pi.single (M := fun _ => ℂ_[p]) j 1 k := fun j => congrFun (kk j).2
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩ <;> simp [q, Pi.single_apply, n]
theorem formValue_functional_of_formValue_eq_zero (A : Cu X Y.Q) (o : IsOpen (O : Set Y.Q)) (ch : SubgroupLayerCondition O) {V : A.P} (b : A.bz ψ (ψ - 1) V = 0) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) {T} (hT : p3O O T) (t : ∀ u ∈ O, T (ψ - 1) u = 0) :
    p3F O ψ (A.bz ψ · V) ∧ p3F O ψ fun c => A.bz ψ (T c) V := by
  have co := (co_holds p X Y.odd A.t A.B A.J Y.Q A.π A.mp ⟨O, o⟩).2 ψ
  have f : p3F O ψ (A.bz ψ · V) := ⟨fun c c' z e => congrFun ((co c z).1 ψ c' (fun _ _ => rfl) e) V, fun a c c' z z' => congrFun ((co c z).2.1 a c' z') V, b⟩
  exact ⟨f, fun c c' z e => f.1 _ _ (cocycle_map_of_map_character_sub_one_eq_zero hT z t) (hT.cg O ch c c' e), fun a c c' z z' => (f.1 _ _ (cocycle_map_of_map_character_sub_one_eq_zero hT (d1_lin a z z') t) (hT.lin ψ c c' a z z')).trans
    (f.2.1 a _ _ (cocycle_map_of_map_character_sub_one_eq_zero hT z t) (cocycle_map_of_map_character_sub_one_eq_zero hT z' t)), (f.1 _ 0 (cocycle_map_of_map_character_sub_one_eq_zero hT (cocycle_character_sub_one₂ z) t) t).trans (by simpa using f.2.1 1 0 0 z z)⟩
theorem exists_isGermAt_of_mem_span₂ {l : Y.Q → ℂ_[p]} (hl : IsBoundedHom O l) (ζ : CharacterSpace₂ p O) (k : CharacterSpace₂ p O → Y.Q → ℂ_[p]) (u : Y.Q) {S : Set ((Y.Q → ℂ_[p]) → Y.Q → ℂ_[p])}
    (H : ∀ T ∈ S, ∃ f ∈ ExponentialSumRing (l '' O), IsGermAt l ζ (fun ψ => T (k ψ) u) f) : ∀ T ∈ Submodule.span ℂ_[p] S, ∃ f ∈ ExponentialSumRing (l '' O), IsGermAt l ζ (fun ψ => T (k ψ) u) f := fun T m => by
  induction m using Submodule.span_induction with
  | mem T m => exact H T m
  | zero => exact ⟨0, zero_mem _, ⟨0, series_bounded_zero le_rfl⟩, fun z _ _ _ => (mp_zero z).symm⟩
  | add _ _ _ _ a b =>
    obtain ⟨f, m, a⟩ := a
    obtain ⟨g, n, b⟩ := b
    have := add_mem (show (f, sv f) ∈ k2T p from ⟨a.1, fun _ _ => rfl⟩) (show (g, sv g) ∈ k2T p from ⟨b.1, fun _ _ => rfl⟩)
    exact ⟨_, add_mem m n, this.1, fun z ψ o t => (congrArg₂ (· + ·) (a.2 z ψ o t) (b.2 z ψ o t)).trans (this.2 z o).symm⟩
  | smul s _ _ a =>
    obtain ⟨f, m, a⟩ := a
    have := mul_mem (C_mem_seriesOnDisc s) (show (f, sv f) ∈ k2T p from ⟨a.1, fun _ _ => rfl⟩)
    exact ⟨_, mul_mem (by simpa [expSeries_zero₃] using exp_mul_C_mem_exponentialRing (L := l '' O) ⟨1, one_mem _, dp_one hl.1⟩ s) m, this.1, fun z ψ o t => (congrArg (s * ·) (a.2 z ψ o t)).trans (this.2 z o).symm⟩
end
section
variable {X : ClosedCurveField p}
variable {Y : rfG p} {O : Subgroup Y.Q} {N : OpenNormalSubgroup Y.Q} {ψ c : Y.Q → ℂ_[p]} {d h : ℕ} {b : Fin d → Y.Q → ℂ_[p]} {x : GeneratorIndex₄ h → Y.Q} {κ : MulAut Y.Q} (A : Cu X Y.Q)
variable (O x ψ) in
def FormKernelSpan : Submodule ℂ_[p] (GeneratorIndex₄ h → ℂ_[p]) := Submodule.span _ {w | ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ c ∘ x = w ∧ A.bz ψ c = 0}
variable (O N ψ b) in
def P4B : Prop := (∀ j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (b j)) ∧ P4I N.toSubgroup b ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ∃ v : Fin d → ℂ_[p], ∀ u ∈ N, c u = ∑ j, v j * b j u
theorem p4_gm (hN : ∀ u ∈ N, u ∈ O ∧ ψ u = 1) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {c' : Y.Q → ℂ_[p]} (e : ∀ u ∈ N, c u = c' u) : A.bz ψ c = A.bz 1 c' :=
  ((co_holds p X Y.odd _ _ _ Y.Q _ A.mp N.toOpenSubgroup).2 ψ _ (d1_mono (fun u hu => (hN u hu).1) z fun _ _ => rfl)).1 1 _ (fun u hu => (hN u hu).2) e
theorem p4_B {I : Type} [Fintype I] {e : I → Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (ind : ∀ v : I → ℂ_[p], (∀ u ∈ N, ∑ i, v i * e i u = 0) → v = 0)
    (sp : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ∃ a : I → ℂ_[p], ∀ u ∈ N, c u = ∑ i, a i * e i u) : ∃ (d : ℕ) (b : Fin d → Y.Q → ℂ_[p]), P4B O N ψ b := by
  let H : Submodule ℂ_[p] (I → ℂ_[p]) := Submodule.ofLinearComb {a | ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ ∀ u ∈ N, c u = ∑ i, a i * e i u} ⟨0, 0, z, by simp⟩ (by
    rintro _ ⟨c, hc, k⟩ _ ⟨c', hc', k'⟩ s t
    exact ⟨_, d1_lin s hc (d1_lin t hc' z), fun u hu => by simp [k u hu, k' u hu, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]⟩)
  let β := Module.finBasis ℂ_[p] H
  choose b h1 h2 using fun j => (β j).2
  have k : ∀ (v : _ → ℂ_[p]), ∀ u ∈ N, ∑ j, v j * b j u = ∑ i, (∑ j, v j • β j).1 i * e i u := fun v u hu => by
    simp only [h2 _ u hu, Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  refine ⟨_, b, h1, p4_I fun v hv => funext (Fintype.linearIndependent_iff.1 β.linearIndependent v (Subtype.ext (ind _ fun u hu => (k v u hu).symm.trans (hv u hu)))), fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := sp c hc
  exact ⟨β.repr ⟨a, c, hc, ha⟩, fun u hu => by rw [k _ u hu, β.sum_repr, ha u hu]⟩
theorem p4_dim (sy : Y.IsOpenFreeProPBasis O x) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (hN : ∀ u ∈ N, u ∈ O ∧ ψ u = 1) {u₀ : Y.Q} (m : u₀ ∈ O) (ne : ψ u₀ ≠ 1) (B : P4B O N ψ b) (W : Submodule ℂ_[p] (Fin d → ℂ_[p]))
    (hW : ∀ v, v ∈ W ↔ A.bz 1 (fun u => ∑ j, v j * b j u) = 0) : Module.finrank ℂ_[p] W + 1 = Module.finrank ℂ_[p] (FormKernelSpan O ψ x A) := by
  let Φ : (W × ℂ_[p]) →ₗ[ℂ_[p]] (GeneratorIndex₄ h → ℂ_[p]) := ((Fintype.linearCombination ℂ_[p] fun j => b j ∘ x) ∘ₗ W.subtype).coprod (LinearMap.toSpanSingleton _ _ ((ψ - 1) ∘ x))
  let γ := fun (v : Fin d → ℂ_[p]) (t : ℂ_[p]) => t • (ψ - 1) + fun u => ∑ j, v j * b j u
  have zc : ∀ v t, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (γ v t) := fun v t => d1_lin t (e1_bd z) (e1_sum z B.1 v)
  have hΦ : ∀ y, Φ y = γ y.1 y.2 ∘ x := fun y => funext fun i => by simp [Φ, γ, Fintype.linearCombination_apply, add_comm]
  clear_value Φ
  have gN : ∀ v t, ∀ u ∈ N, γ v t u = ∑ j, v j * b j u := fun v t u hu => by simp [γ, (hN u hu).2]
  have n0 := sub_ne_zero.2 ne
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun ⟨⟨v, hv⟩, t⟩ k => by
    have := ((uqS sy _ _ _ _ (zc v t) z rfl).2 ((hΦ (⟨v, hv⟩, t)).symm.trans k))
    obtain ⟨u, hu, d0⟩ := B.2.1
    obtain rfl := Matrix.eq_zero_of_vecMul_eq_zero d0 (v := v) (funext fun k => (gN v t _ (hu k)).symm.trans (this (hN _ (hu k)).1))
    obtain rfl : t = 0 := by simpa [γ, n0] using this m
    rfl
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : FormKernelSpan O ψ x A = LinearMap.range Φ := le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨c, hc, rfl, k⟩
    obtain ⟨v, hv⟩ := B.2.2 c hc
    obtain ⟨-, y, e, -⟩ := sy
    refine ⟨(⟨v, (hW v).2 ((p4_gm A hN hc hv).symm.trans k)⟩, (c u₀ - γ v 0 u₀) / (ψ u₀ - 1)), (hΦ _).trans (funext fun i => ?_)⟩
    have := e1_inj (d1_lin (-1) hc (zc v ((c u₀ - γ v 0 u₀) / (ψ u₀ - 1)))) N.toSubgroup (fun u hu => by simp [gN _ _ u hu, hv u hu]) m ne (by simp [γ, n0]) (x i) (e i ▸ (y i).2)
    exact (neg_add_eq_zero.1 (by simpa using this)).symm)) (by
    rintro _ ⟨y, rfl⟩
    exact Submodule.subset_span ⟨_, zc _ _, (hΦ y).symm, (p4_gm A hN (zc _ _) (gN _ _)).trans ((hW _).1 y.1.2)⟩)
  rw [this, LinearMap.finrank_range_of_inj inj, Module.finrank_prod, Module.finrank_self]
theorem converges_of_character_near_one (p1 : P1) (S : Unit) (sy : Y.IsOpenFreeProPBasis O x) (ch : SubgroupLayerCondition O) (k : ActsTriviallyOnFrattiniQuotient p O κ) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {δ : ℝ} (d1 : δ < 1) (hδ : ∀ u ∈ O, ‖ψ u - 1‖ ≤ δ) : P4C O κ c := fun u hu => by
  obtain ⟨M, hM⟩ := (p1 p Y S O h x sy ch κ k).2 δ d1
  obtain ⟨C, hC⟩ := (O.isClosed_of_isOpen sy.1).isCompact.exists_bound_of_continuousOn z.2.1
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℂ_[p] C
  have a0 : 0 < ‖a‖ := ((norm_nonneg _).trans (hC u hu)).trans_lt ha
  have := hM κ k ψ _ (d1_lin a⁻¹ z (e1_z0 z)) (fun u hu => ⟨hδ u hu, by
    simpa [inv_mul_le_iff₀ a0] using (hC u hu).trans ha.le⟩) u hu
  generalize lg κ (a⁻¹ • c + 0) u = l at this
  refine tendsto_nhds_limUnder ⟨a * l, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun n => ‖a‖ * M * ‖(p : ℂ_[p]) ^ n‖) (fun _ => norm_nonneg _) (fun n => ?_) (by
    simpa using (p4_p0 (p := p)).norm.const_mul (‖a‖ * M)))⟩
  have e : ‖(p : ℂ_[p]) ^ n‖ = ((p : ℝ) ^ n)⁻¹ := by
    rw [norm_pow, ← map_natCast (zC p), e1_iso.norm_map_of_map_zero (map_zero _), PadicInt.norm_p, inv_pow]
  have p0 : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have := (this n).1
  have a1 := norm_pos_iff.1 a0
  have a2 := prime_pow_ne_zero_padicComplex (p := p) n
  rw [show ((p : ℂ_[p]) ^ n)⁻¹ * (c ((κ ^ p ^ n) u) - c u) - a * l = a * (((a⁻¹ • c + 0) ((κ ^ p ^ n) u) - (a⁻¹ • c + 0) u - p ^ n * l) * ((p : ℂ_[p]) ^ n)⁻¹) by
    simp only [add_zero, Pi.smul_apply, smul_eq_mul]; field_simp, norm_mul, norm_mul, norm_inv, e, inv_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ a0.le
  rwa [le_mul_inv_iff₀ p0, mul_assoc, ← pow_add, ← two_mul]
theorem continuous_mulAut_pow₁₀ (k : Continuous κ) (n : ℕ) : Continuous (κ ^ n : MulAut Y.Q) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => rw [pow_succ]; exact ih.comp k
theorem cocycle_comp_mulAut₂ (k : Continuous κ) (ch : SubgroupLayerCondition O) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ ∘ κ) (c ∘ κ) :=
  have m := fun u hu => (ch κ k u).2 hu
  ⟨z.1.comp k.continuousOn m, z.2.1.comp k.continuousOn m, by simp [z.2.2.1], fun a ha b hb => by simpa using z.2.2.2 _ (m a ha) _ (m b hb)⟩
theorem p4_fix (sy : Y.IsOpenFreeProPBasis O x) (ch : SubgroupLayerCondition O) (k : Continuous κ) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) {j : ℕ} (o : ∀ u ∈ O, ψ u ^ p ^ j = 1) (cv : P4C O κ (ψ - 1)) : ∀ᶠ n in atTop, E1k O ψ (κ ^ p ^ n) := by
  have f : {x : ℂ_[p] | x ^ p ^ j = 1}.Finite := by
    classical
    exact (Polynomial.nthRoots (p ^ j) (1 : ℂ_[p])).toFinset.finite_toSet.subset fun x hx => by simpa [Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos j)] using hx
  have xm : ∀ i, x i ∈ O := fun i => let ⟨y, e, _⟩ := sy.2; e i ▸ (y i).2
  refine (eventually_all.2 fun i => ((p4_to cv _ (xm i)).add_const 1).eventually ((f.sdiff (t := {ψ (x i)})).isClosed.isOpen_compl.mem_nhds (by simp))).mono fun n hn => ?_
  have m := ch _ (continuous_mulAut_pow₁₀ k (p ^ n))
  refine ⟨continuous_mulAut_pow₁₀ k _, fun u hu => ⟨(m u).2 hu, ((uqS sy _ _ _ _ (cocycle_comp_mulAut₂ (continuous_mulAut_pow₁₀ k _) ch z) z (funext fun i => ?_)).1 hu)⟩⟩
  simpa [o _ ((m _).2 (xm i))] using hn i
end
variable {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q} {O : Subgroup Y.Q} {N : OpenNormalSubgroup Y.Q} {ψ : Y.Q → ℂ_[p]} {d d' h : ℕ} {b : Fin d → Y.Q → ℂ_[p]} {f : Fin d' → Y.Q → ℂ_[p]}
  {x : GeneratorIndex₄ h → Y.Q} {κ : MulAut Y.Q}
variable (A O N ψ f) in
def P4F : Prop := (∀ j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (f j) ∧ A.bz ψ (f j) = 0) ∧ P4I N.toSubgroup f ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → A.bz ψ c = 0 → ∃ v : Fin d' → ℂ_[p], ∀ u ∈ N, c u = ∑ j, v j * f j u
variable (A O ψ κ) in
def P4K : Prop := Continuous κ ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → P4C O κ c ∧ (A.bz ψ c = 0 → NodalCurveWithGroup.IsCharacterCocyclePair O ψ (lg κ c) ∧ A.bz ψ (lg κ c) = 0)
theorem exists_matrix_of_eq_sum_on_subgroup {N : Subgroup Y.Q} {ι J : Type} [Fintype ι] {b : ι → Y.Q → ℂ_[p]} {g : J → Y.Q → ℂ_[p]} (h : ∀ j, ∃ v : ι → ℂ_[p], ∀ u ∈ N, g j u = ∑ i, v i * b i u) : ∃ C, P4R N b g C :=
  let ⟨C, k⟩ := Classical.skolem.1 h; ⟨C, fun u hu => funext fun j => k j u hu⟩
variable (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (hN : ∀ u ∈ N, u ∈ O ∧ ψ u = 1) (B : P4B O N ψ b) {W : Submodule ℂ_[p] (Fin d → ℂ_[p])} (hW : ∀ v, v ∈ W ↔ A.bz 1 (fun u => ∑ j, v j * b j u) = 0)
include z hN B hW
theorem p4_F : ∃ f : Fin (Module.finrank ℂ_[p] W) → Y.Q → ℂ_[p], P4F A O N ψ f := by
  let β := Module.finBasis ℂ_[p] W
  have k : ∀ (v : _ → ℂ_[p]) u, ∑ j, v j * ∑ i, (β j).1 i * b i u = ∑ i, (∑ j, v j • β j).1 i * b i u := fun v u => by
    simp only [Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  obtain ⟨u, hu, d0⟩ := B.2.1
  refine ⟨fun j u => ∑ i, (β j).1 i * b i u, fun j => ⟨e1_sum z B.1 _, (p4_gm A hN (e1_sum z B.1 _) fun _ _ => rfl).trans ((hW _).1 (β j).2)⟩, p4_I fun v hv => funext
    (Fintype.linearIndependent_iff.1 β.linearIndependent v (Subtype.ext (Matrix.eq_zero_of_vecMul_eq_zero d0 (funext fun j => (k v _).symm.trans (hv _ (hu j)))))), fun c hc c0 => ?_⟩
  obtain ⟨a, ha⟩ := B.2.2 c hc
  exact ⟨β.repr ⟨a, (hW a).2 ((p4_gm A hN hc ha).symm.trans c0)⟩, fun u hu => by rw [k, β.sum_repr, ha u hu]⟩
variable (ch : SubgroupLayerCondition N.toSubgroup)
include ch
theorem p4_st (K : P4K A O ψ κ) (k : E1k O ψ κ) {M L} (r : P4R N.toSubgroup b (fun j => b j ∘ κ) M) (s : P4S M) (l : P4R N.toSubgroup b (fun j => lg κ (b j)) L) :
    ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → A.bz ψ c = 0 → A.bz ψ (c ∘ κ) = 0 := fun c hc c0 => by
  have m := ch κ K.1
  have cv : ∀ j, P4C N.toSubgroup κ (b j) := fun j u hu => (K.2 _ (B.1 j)).1 u (hN u hu).1
  obtain ⟨v, hv⟩ := B.2.2 c hc
  refine (p4_gm A hN (e1_comp hc k) fun u hu => ?_).trans ((hW _).1 (p4_keep Y.odd s (p4_L B.2.1 m cv r l) W (fun v hv => ?_) v ((hW v).2 ((p4_gm A hN hc hv).symm.trans c0))))
  · exact (hv _ ((m u).2 hu)).trans ((congrArg (v ⬝ᵥ ·) (r u hu)).trans (Matrix.dotProduct_mulVec _ _ _))
  · have s := e1_sum z B.1 v
    obtain ⟨a, e⟩ := (K.2 _ s).2 ((p4_gm A hN s fun _ _ => rfl).trans ((hW v).1 hv))
    refine (hW _).2 ((p4_gm A hN a fun u hu => ?_).symm.trans e)
    exact (congrFun (relationMatrix_log (g := fun _ : Unit => fun u => ∑ j, v j * b j u) (C := .of fun _ => v) m cv (fun _ _ => rfl) u hu) ()).trans
      ((congrArg (v ⬝ᵥ ·) (l u hu)).trans (Matrix.dotProduct_mulVec _ _ _))
theorem p4_net (F : P4F A O N ψ f) {T : Type} {𝓕 : Filter T} {k : T → MulAut Y.Q} {L : T → _} {L' : T → _} (hk : ∀ᶠ e in 𝓕, P4K A O ψ (k e) ∧ E1k O ψ (k e) ∧
      P4R N.toSubgroup b (fun j => lg (k e) (b j)) (L e) ∧ P4R N.toSubgroup f (fun j => lg (k e) (f j)) (L' e)) (t : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ∀ u ∈ O, Tendsto (fun e => c (k e u)) 𝓕 (𝓝 (c u))) :
    ∀ᶠ e in 𝓕, (∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → A.bz ψ c = 0 → A.bz ψ (c ∘ k e) = 0) ∧ (∃ M, P4R N.toSubgroup b (fun j => b j ∘ k e) M ∧ ‖(L e).trace‖ ≤ (p : ℝ)⁻¹ ∧ exp (L e).trace = M.det) ∧
      ∃ M, P4R N.toSubgroup f (fun j => f j ∘ k e) M ∧ ‖(L' e).trace‖ ≤ (p : ℝ)⁻¹ ∧ exp (L' e).trace = M.det := by
  have h1 := p4_near B.2.1 (hk.mono fun e a => exists_matrix_of_eq_sum_on_subgroup fun j => B.2.2 _ (e1_comp (B.1 j) a.2.1)) fun j u hu => t _ (B.1 j) u (hN u hu).1
  have h2 := (hk.and h1).mono fun e ⟨a, M, r, s, _⟩ => p4_st z hN B hW ch a.1 a.2.1 r s a.2.2.1
  have h3 := p4_near F.2.1 ((hk.and h2).mono fun e a => exists_matrix_of_eq_sum_on_subgroup fun j => F.2.2 _ (e1_comp (F.1 j).1 a.1.2.1) (a.2 _ (F.1 j).1 (F.1 j).2)) fun j u hu => t _ (F.1 j).1 u (hN u hu).1
  filter_upwards [hk, h1, h2, h3] with e a ⟨M, r, _, s⟩ c ⟨M', r', _, s'⟩
  exact ⟨c, ⟨M, r, p4_det Y.odd s (p4_L B.2.1 (ch _ a.1.1) (fun j u hu => (a.1.2 _ (B.1 j)).1 u (hN u hu).1) r a.2.2.1)⟩,
    M', r', p4_det Y.odd s' (p4_L F.2.1 (ch _ a.1.1) (fun j u hu => (a.1.2 _ (F.1 j).1).1 u (hN u hu).1) r' a.2.2.2)⟩
omit z hN B hW ch in
theorem matrix_log_linearCombination {N : Subgroup Y.Q} {ι : Type} [Fintype ι] {b : ι → Y.Q → ℂ_[p]} {𝒦 : Subgroup (MulAut Y.Q)} {L : 𝒦 → Matrix ι ι ℂ_[p]} (l : ∀ κ : 𝒦, P4R N b (fun j => lg κ.1 (b j)) (L κ)) (θ : 𝒦 →₀ ℂ_[p]) :
    P4R N b (fun j => lw (θ.mapDomain Subtype.val) (b j)) (Finsupp.linearCombination ℂ_[p] L θ) := fun u hu => by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_mulVec]
  funext j
  beta_reduce
  rw [lw, Finsupp.sum_mapDomain_index_inj Subtype.val_injective, Finsupp.sum, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun κ _ => by rw [Matrix.smul_mulVec, ← l κ u hu]; rfl
omit z hN B hW ch in
theorem p4_V (sy : Y.IsOpenFreeProPBasis O x) (cO : SubgroupLayerCondition O) {y : GeneratorIndex₄ h → Y.Q → ℂ_[p]} (hy : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (y i) ∧ y i ∘ x = Pi.single i 1 ∧ ∀ u ∈ O, ‖y i u‖ ≤ 1)
    {𝒦 : Subgroup (MulAut Y.Q)} (hK : ∀ κ : 𝒦, P4K A O ψ κ ∧ ActsTriviallyOnFrattiniQuotient p O κ.1 ∧ ∀ i, P4C O κ.1 (y i)) : ∃ V : 𝒦 → Matrix (GeneratorIndex₄ h) (GeneratorIndex₄ h) ℂ_[p],
    (∀ θ : 𝒦 →₀ ℂ_[p], Finsupp.linearCombination ℂ_[p] V θ = 0 → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ u ∈ O, lw (θ.mapDomain Subtype.val) l u = 0) ∧
    ∀ n, ∃ T : Module.End ℂ_[p] _, (∀ κ, V (n * κ * n⁻¹) = T (V κ)) ∧ ∀ k v, (T ^ p ^ k) v = v → T v = v := by
  have xm : ∀ i, x i ∈ O := fun i => let ⟨y, e, _⟩ := sy.2; e i ▸ (y i).2
  have y1 : (Matrix.of fun j k => y j (x k)) = 1 := Matrix.ext fun j k => (congrFun (hy j).2.1 k).trans (by rw [Pi.single_apply, Matrix.one_apply]; simp only [eq_comm])
  have iy : P4I O y := ⟨x, xm, by simp [y1]⟩
  have ry : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ u ∈ O, l u = ∑ i, l (x i) * y i u := fun l hl => (uqS sy _ _ _ _ hl (e1_sum (d1_zero O) (fun i => (hy i).1) _) rfl).2
    (funext fun k => by simp [show ∀ i, y i (x k) = _ from fun i => congrFun (hy i).2.1 k, Pi.single_apply])
  have rk : ∀ κ : MulAut Y.Q, Continuous κ → P4R O y (fun j => y j ∘ κ) (.of fun j k => y j (κ (x k))) := fun κ k u hu => funext fun j => ry _ (cocycle_comp_mulAut₂ k cO (hy j).1) u hu
  choose V hV using fun κ : 𝒦 => p4_ex iy (hK κ).2.2 (.of_forall fun n => ⟨_, rk _ (continuous_mulAut_pow₁₀ (hK κ).1.1 _)⟩)
  refine ⟨V, fun θ e l hl u hu => ?_, fun n => ?_⟩
  · have := congrArg ((fun i => l (x i)) ⬝ᵥ ·) (matrix_log_linearCombination hV θ u hu)
    simp only [e, Matrix.zero_mulVec, dotProduct_zero] at this
    rw [← this]
    simp only [lw, Finsupp.sum_mapDomain_index_inj Subtype.val_injective]
    simp only [Finsupp.sum, dotProduct, Finset.sum_apply, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [show lg κ.1 l u = ∑ i, l (x i) * lg κ.1 (y i) u from congrFun (relationMatrix_log (g := fun _ : Unit => l) (C := .of fun _ i => l (x i)) (hK κ).2.1.2.1 (hK κ).2.2
      (fun u hu => funext fun _ => ry l hl u hu) u hu) (), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨M, hM⟩ : ∃ M, M = Matrix.of fun j k => y j (n.1 (x k)) := ⟨_, rfl⟩
  have rn := hM ▸ rk _ (hK n).1.1
  have un := p4_unit iy (hK n).2.1.2.1 rn
  have sm : P4S M := fun j k => by
    obtain ⟨v, hv, e⟩ := (hK n).2.1.2.2 _ (xm k)
    rw [hM, ← y1, Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, e _ (hy j).1, add_sub_cancel_left, norm_mul, ← map_natCast (zC p), e1_iso.norm_map_of_map_zero (map_zero _), PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) ((hy j).2.2 v hv)
  refine ⟨LinearMap.mulLeftRight ℂ_[p] (M, M⁻¹), fun κ => logMatrix_conj_eq iy (hK κ).2.1.2.1 (hK n).2.1.2.1 (hK κ).2.2 rn (hV κ) (hV (n * κ * n⁻¹)), fun k v e => ?_⟩
  have : ∀ q v, (LinearMap.mulLeftRight ℂ_[p] (M, M⁻¹) ^ q) v * M ^ q = M ^ q * v := fun q => by
    induction q with
    | zero => simp
    | succ q ih => exact fun v => by rw [pow_succ, Module.End.mul_apply, pow_succ, ← mul_assoc, ih, LinearMap.mulLeftRight_apply, mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ un, mul_assoc]
  have := this (p ^ k) v
  rw [e] at this
  rw [LinearMap.mulLeftRight_apply, ← (p4_cm' Y.odd sm (prime_pow_ne_zero₂ k) this).eq, Matrix.mul_nonsing_inv_cancel_right _ _ un]
end ProPGrothendieck.HyperbolicCurves.MetabelianOpenCurves
