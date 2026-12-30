import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.InertiaCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
open Filter Topology
open PadicHodge (Qp)
noncomputable section
namespace ArtinSoluble.L.Blk.Sen.Fib
variable {p : ℕ} [hp : Fact p.Prime] {R G Q : Type} [NormedCommRing R] [NormedAlgebra (Qp p) R] [Group G] [TopologicalSpace G]
  [NormedCommRing Q] [Algebra R Q] (F : Fib p R G Q) (δ : G →ₜ* R) [IsBoundedSMul R Q] [IsTopologicalGroup G] [CompactSpace G]

def Cob : Submodule R (G → R) where
  carrier := {f | ∃ β, ∀ᶠ g in 𝓝 1, F.ρ g β = β + algebraMap R Q (f g)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, (h.and k).mono fun g h => by simp only [map_add, h.1, h.2, Pi.add_apply]; ring⟩
  smul_mem' r _ := fun ⟨a, h⟩ => ⟨r • a, h.mono fun g h => by rw [map_smul, h]; simp [Algebra.smul_def, mul_add]⟩

irreducible_def lg (g : G) : ℚ_[p] := algebraLog ((cyc (F.κ g) : ℤ_[p]) : ℚ_[p])

theorem hasLog (u : ℤ_[p]ˣ) : HasLog p (u.1 : ℚ_[p]) := .of_norm p (by simp)
theorem logCyclotomic_mul (g h) : F.lg (g * h) = F.lg g + F.lg h := by
  simp only [lg_def, map_mul, Units.val_mul, PadicInt.coe_mul, (hasLog _).algebraLog_mul (hasLog _)]
theorem logCyclotomic_eq_zero {g} (h : cyc (F.κ g) = 1) : F.lg g = 0 := by simp [lg_def, h]
theorem logCyclotomic_pow (g) (n : ℕ) : F.lg (g ^ n) = n * F.lg g := by
  simp only [lg_def, map_pow, Units.val_pow_eq_pow_val, PadicInt.coe_pow, (hasLog _).algebraLog_pow]
theorem cont_eps : Continuous fun g => ((cyc (F.κ g) : ℤ_[p]) : ℚ_[p]) :=
  continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[p])).comp (Z := ℤ_[p]) (cont_cyc.comp F.κ.continuous))
theorem continuous_logCyclotomic : Continuous F.lg := by
  rw [funext F.lg_def]; exact continuous_iff_continuousAt.2 fun g => (hasLog _).continuousAt_algebraLog.tendsto.comp (F.cont_eps.tendsto g)
theorem tendsto_logCyclotomic : Tendsto F.lg (𝓝 1) (𝓝 0) := F.continuous_logCyclotomic.tendsto' _ _ (F.logCyclotomic_eq_zero (by simp))

theorem isOpen_gen {V U : Subgroup G} (o : IsOpen (V : Set G)) (h : ∀ g ∈ V, F.lg g = 0 → g ∈ U) (cl : IsClosed (U : Set G)) {γ} (m : γ ∈ U ⊓ V)
    (n : F.lg γ ≠ 0) : IsOpen (U : Set G) := by
  have : ∀ a : ℤ_[p], (a : ℚ_[p]) * F.lg γ ∈ F.lg '' (U ⊓ V : Subgroup G) := fun a => PadicInt.denseRange_natCast.induction_on a
    (((cl.inter (V.isClosed_of_isOpen o)).isCompact.image F.continuous_logCyclotomic).isClosed.preimage (continuous_subtype_val.mul_const _))
    fun n => ⟨γ ^ n, pow_mem m n, by simp [logCyclotomic_pow]⟩
  refine U.isOpen_of_mem_nhds (g := 1) ?_
  filter_upwards [o.mem_nhds V.one_mem, (F.tendsto_logCyclotomic.neg.div_const (F.lg γ)).norm.eventually_le_const (u := 1) (by simp)] with g hg l
  obtain ⟨u, m, e⟩ := this ⟨_, l⟩
  exact (U.mul_mem_cancel_left m.1).1 (h _ (V.mul_mem m.2 hg) (by rw [logCyclotomic_mul, e]; simp [n]))

variable [IsUltrametricDist Q] [CompleteSpace Q] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra ℚ_[p] R] [NormedAlgebra ℚ_[p] Q]

theorem alog_smul_eq_add {a : R} {x : Q} (h : HasLog p a) (k : HasLog p x) : algebraLog (a • x) = algebraLog x + algebraMap R Q (algebraLog a) := by
  rw [Algebra.smul_def, (h.map _ (continuous_algebraMap R Q)).algebraLog_mul k, h.algebraLog_map _ (continuous_algebraMap R Q), add_comm]

theorem hasLog_char (g : G) : HasLog p (δ g) :=
  (((mapClusterPt_one_atTop_pow g).frequently (((map_continuous δ).tendsto' 1 1 (map_one _)).eventually
    (eventually_norm_sub_lt _ (Tilt.prime_inv_pos (p := p))))).and_eventually (eventually_ne_atTop 0)).exists.imp fun n h => ⟨h.2, map_pow δ g n ▸ h.1⟩

theorem log_mem {u : Q} (U : IsUnit u) (h : ∀ g, F.ρ g u = δ g • u) : (fun g => algebraLog (δ g)) ∈ F.Cob := by
  obtain ⟨s, f, l⟩ := F.dense_smooth.exists_mem_open (U := {s | ‖u * s - 1‖ < 1}) (isOpen_lt (by fun_prop) continuous_const) ⟨↑U.unit⁻¹, by simp⟩
  have L := HasLog.of_lt p l
  exact ⟨algebraLog (u * s), Eventually.mono f fun g e => by
    rw [← L.algebraLog_map _ (map_continuous (F.ρ g)), map_mul, h, e, smul_mul_assoc, alog_smul_eq_add (hasLog_char δ g) L]⟩

theorem exp_unit {y : R} (h : ‖y‖ < (p : ℝ)⁻¹) : ∃ v : Rˣ, NormedSpace.exp y = 1 + y * v := by
  have l : p * ‖y‖ < 1 := (lt_inv_mul_iff₀ Tilt.p_pos).1 (by simpa)
  have b : ∀ n : ℕ, ‖((n + 2).factorial : ℚ_[p])⁻¹ • y ^ (n + 1)‖ ≤ (p * ‖y‖) ^ (n + 1) := fun n => by
    rw [norm_smul, mul_pow]; gcongr
    exacts [HasLog.norm_inv_factorial p _, norm_pow_le' _ n.succ_pos]
  have s := ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) l)).of_norm_bounded b
  have n := (IsUltrametricDist.norm_tsum_le_of_forall_le fun n => (b n).trans (pow_le_of_le_one (by positivity) l.le n.succ_ne_zero)).trans_lt l
  rw [← norm_neg] at n
  refine ⟨.oneSub _ n, ?_⟩
  have := ((hasSum_nat_add_iff' 2).2 (NormedSpace.expSeries_hasSum_exp_of_mem_ball' y (HasLog.mem_radius h))).unique
    ((s.hasSum.mul_left y).congr_fun fun n => by rw [mul_smul_comm, ← pow_succ'])
  rw [Units.val_oneSub, sub_neg_eq_add, mul_add, ← this]; simp [Finset.sum_range_succ]; ring

theorem isWt {w : R} (ne : ∃ g, F.lg g ≠ 0) (h : (fun g => F.lg g • w - algebraLog (δ g)) ∈ F.Cob) : F.IsWt δ w := by
  obtain ⟨β, h⟩ := h
  have p0 := Tilt.prime_inv_pos (p := p)
  obtain ⟨s, f, l⟩ := F.dense_smooth.exists_dist_lt β p0
  rw [dist_eq_norm] at l
  obtain ⟨Ω, n, e, -⟩ := HasLog.exists_exp l
  rw [← n] at l
  have L := HasLog.of_lt p (l.trans Tilt.prime_inv_lt_one)
  have U : IsUnit Ω := by simpa using (Units.oneSub (1 - Ω) (norm_sub_rev Ω 1 ▸ l.trans Tilt.prime_inv_lt_one)).isUnit
  have t0 : Tendsto (fun g => ‖F.lg g • w‖) (𝓝 1) (𝓝 0) := by simpa using (F.tendsto_logCyclotomic.smul_const w).norm
  have sm := t0.eventually_lt_const p0
  have t : Tendsto (fun g => NormedSpace.exp (F.lg g • w)) (𝓝 1) (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (t0.congr' (sm.mono fun g h => (HasLog.norm_exp h).symm))
  have P : ∀ᶠ g in 𝓝 1, δ g • F.ρ g Ω = NormedSpace.exp (F.lg g • w) • Ω ∧ (F.lg g = 0 → cyc (F.κ g) = 1) := by
    filter_upwards [h, f, sm, ((((map_continuous δ).fun_smul (F.cont Ω)).tendsto 1).sub_const 1).norm.eventually_lt_const (u := (p : ℝ)⁻¹) (by simpa [F.one]),
      ((t.smul_const Ω).sub_const 1).norm.eventually_lt_const (u := (p : ℝ)⁻¹) (by simpa),
      (F.cont_eps.tendsto' 1 1 (by simp)).eventually (eventually_norm_sub_lt _ p0)] with g h f sm a b c
    refine ⟨HasLog.eq_of_algebraLog_eq a b ?_, fun z => Units.ext (PadicInt.ext (norm_sub_eq_zero_iff.1 ?_))⟩
    · rw [alog_smul_eq_add (hasLog_char δ g) (L.map _ (map_continuous (F.ρ g))), alog_smul_eq_add (.of_exp sm) L, L.algebraLog_map _ (map_continuous (F.ρ g)), e,
        HasLog.algebraLog_exp sm, map_sub, h, f, map_sub]; ring
    · rw [Units.val_one, PadicInt.coe_one, ← HasLog.norm_algebraLog c, ← lg_def, z, norm_zero]
  have : TotallyDisconnectedSpace G := ⟨isTotallyDisconnected_of_image (gal.comp F.κ).continuous.continuousOn (gal_injective.comp F.emb.injective)
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨O, hO, o, m⟩ := eventually_nhds_iff.1 P
  obtain ⟨⟨⟨V, o⟩, _⟩, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  have fr : ∃ᶠ g in 𝓝 1, F.lg g ≠ 0 := fun z => by
    obtain ⟨g, n⟩ := ne
    obtain ⟨k, a, b⟩ := (((mapClusterPt_one_atTop_pow g).frequently z).and_eventually (eventually_ne_atTop 0)).exists
    simp [logCyclotomic_pow, n, b] at a
  obtain ⟨γ, n, m, sm, dec⟩ := (fr.and_eventually ((o.eventually_mem V.one_mem).and (sm.and (F.decompletion_mod_invariants (V := V) o t)))).exists
  obtain ⟨v, hv⟩ := exp_unit sm
  have le : insert γ (F.N V) ⊆ (Subgroup.closure (insert γ (F.N V))).topologicalClosure := Subgroup.subset_closure.trans subset_closure
  obtain ⟨r, Ω', e, v1⟩ : ∃ (r : R) (Ω' : Qˣ), Ω'.1 = r • Ω ∧ r * F.ev Ω = 1 := ⟨_, (U.map F.ev).unit⁻¹ • U.unit, rfl, (U.map F.ev).val_inv_mul⟩
  have E : ∀ g ∈ V, δ g • F.ρ g Ω' = NormedSpace.exp (F.lg g • w) • Ω'.1 := fun g m => by rw [e, map_smul, smul_comm, (hO g (hV m)).1, smul_comm]
  exact F.isWt_of_period δ o m (F.isOpen_gen (V := V) o (fun g m z => le (.inr ⟨m, (hO g (hV m)).2 z⟩)) isClosed_closure ⟨le (.inl rfl), m⟩ n) Ω'
    (by rwa [e, map_smul]) ((n.isUnit.map (algebraMap _ R)).unit * v) (by rw [hv, Units.val_mul, IsUnit.unit_spec, Algebra.smul_def]; ring)
    (fun g m => by simp [E g m.1, F.logCyclotomic_eq_zero m.2]) (E γ m) dec

end ArtinSoluble.L.Blk.Sen.Fib
