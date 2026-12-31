import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Uniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Representatives
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Descent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Decompletion

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
structure TateSenOneVariable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] (χ : Γ →* ℤ_[p]ˣ) (E : Type) [NormedRing E] [MulSemiringAction Γ E] : Prop where
  one : ‖(1 : E)‖ ≤ 1
  iso : ∀ (s : Γ) (x : E), ‖s • x‖ = ‖x‖
  con : ∀ x : E, Continuous fun s : Γ => s • x
  cc : Continuous fun s => (χ s : ℤ_[p])
  tr : ∀ U N : OpenNormalSubgroup Γ, ∃ x : E, T1 (U.toSubgroup ⊓ χ.ker) N.toSubgroup x ∧ ‖x‖ ≤ p
  tb : ∀ U : OpenNormalSubgroup Γ, ∃ M : ℝ, 1 ≤ M ∧ ∀ ε > 0, ∃ g ∈ U, χ g ≠ 1 ∧ ‖(χ g : ℤ_[p]) - 1‖ < ε ∧ KernelImageSplittingBound nb g (FixedElements₂ (U.toSubgroup ⊓ χ.ker) (Set.univ : Set E)) M
section
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] {χ : Γ →* ℤ_[p]ˣ}
  {E : Type} [NormedRing E] [MulSemiringAction Γ E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
theorem exists_openNormalSubgroup_of_eventually_nhds_one {Q : Γ → Prop} (h : ∀ᶠ s in 𝓝 1, Q s) : ∃ U : OpenNormalSubgroup Γ, ∀ s ∈ U, Q s := by
  obtain ⟨W, a, b, c⟩ := eventually_nhds_iff.1 h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c
  exact ⟨U, fun s hs => a s (hU hs)⟩
def OdL (χ : Γ →* ℤ_[p]ˣ) (s : Γ) (l : ℤ_[p]) : Prop := ‖l‖ < 1 ∧ exp (l : ℚ_[p]) = (χ s : ℤ_[p])
def OdG (χ : Γ →* ℤ_[p]ˣ) (u : Γ → E) (P A : E) : Prop := ∀ᶠ s in 𝓝 1, ∀ l, OdL χ s l → u s * s • P = P * exp ((l : ℚ_[p]) • A)
variable (hp : p ≠ 2)
include hp
omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem lo_all {s t : Γ} {l m : ℤ_[p]} (a : OdL χ s l) (b : OdL χ t m) : OdL χ (s * t) (l + m) ∧ ‖l - m‖ = ‖(χ (t⁻¹ * s) : ℤ_[p]) - 1‖ := by
  have k := (ex_holds₂ p ℚ_[p] hp (by simp)).1 _ _ (norm_coe_le_inv_prime_of_norm_lt_one a.1) (norm_coe_le_inv_prime_of_norm_lt_one b.1)
  refine ⟨⟨(PadicInt.nonarchimedean _ _).trans_lt (max_lt a.1 b.1), by rw [PadicInt.coe_add, k.2.2 (Commute.all _ _), a.2, b.2, map_mul]; rfl⟩, ?_⟩
  have := k.2.1
  rw [a.2, b.2] at this
  rw [show (χ (t⁻¹ * s) : ℤ_[p]) - 1 = (χ t)⁻¹.1 * (χ s - χ t) by simp [mul_sub], norm_mul, PadicInt.norm_units, one_mul]
  exact this.symm
omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem lo_norm {s : Γ} {l : ℤ_[p]} (a : OdL χ s l) : ‖l‖ = ‖(χ s : ℤ_[p]) - 1‖ := by simpa using (lo_all hp a (t := 1) (m := 0) ⟨by simp, by simp⟩).2
omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem lo_ex {s : Γ} (a : ‖(χ s : ℤ_[p]) - 1‖ < 1) : ∃ l, OdL χ s l ∧ (χ s ≠ 1 → (l : ℚ_[p]) ≠ 0) := by
  obtain ⟨l, l1, l2, -⟩ := exp_log ex_holds₂ hp ((PadicInt.norm_lt_one_iff_dvd _).1 a)
  exact ⟨l, ⟨l1, l2⟩, fun n z => n (Units.ext (Subtype.ext (by rw [z, exp_zero] at l2; exact l2.symm)))⟩
omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [MulSemiringAction Γ E] [IsUltrametricDist E] [CompleteSpace E] in
theorem lo_small (cc : Continuous fun s => (χ s : ℤ_[p])) (A : E) {δ : ℝ} (h : 0 < δ) : ∀ᶠ s in 𝓝 1, (∃ l, OdL χ s l) ∧ ∀ l, OdL χ s l → ‖(l : ℚ_[p]) • A‖ ≤ δ := by
  obtain ⟨ε, e0, hε⟩ := exists_pos_forall_norm_smul_le (p := p) A h
  filter_upwards [((cc.sub continuous_const (g := fun _ => 1)).norm.tendsto 1).eventually_lt_const (u := min ε 1) (by simp [e0])] with s hs
  exact ⟨(lo_ex hp (lt_min_iff.1 hs).2).imp fun _ h => h.1, fun l a => hε l ((lo_norm hp a).trans_le (lt_min_iff.1 hs).1.le)⟩
variable (h : TateSenOneVariable χ E)
include h
theorem senOperator_eventually_fixed {u : Γ → E} (hu : ∀ s t, u (s * t) = u s * s • u t) {P : Eˣ} {A : E} (g : OdG χ u P A) : ∀ᶠ s : Γ in 𝓝 1, s • A = A := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  obtain ⟨U, k⟩ := exists_openNormalSubgroup_of_eventually_nhds_one (g.and (lo_small hp h.cc A p0))
  obtain ⟨M, -, hM⟩ := h.tb U
  obtain ⟨t, t1, t2, t3, -⟩ := hM 1 one_pos
  obtain ⟨m, m1, m0⟩ := lo_ex hp t3
  filter_upwards [U.isOpen.mem_nhds U.one_mem] with s s1
  obtain ⟨a1, ⟨l, l1⟩, a2⟩ := k s s1
  have n1 := a2 l l1
  have n2 := (k t t1).2.2 m m1
  have c := (k _ (U.mul_mem s1 t1)).1 _ (lo_all hp l1 m1).1
  rw [hu, mul_smul, mul_assoc, ← smul_mul', (k t t1).1 m m1, smul_mul', ← mul_assoc, a1 l l1, PadicInt.coe_add, add_smul,
    ((ex_holds₂ p _ hp h.one).1 _ _ n1 n2).2.2 (((Commute.refl A).smul_left _).smul_right _), mul_assoc, Units.mul_right_inj, (exp_unit ex_holds₂ hp h.one n1).mul_right_inj, act_exp ex_holds₂ hp h.one h.iso _ n2] at c
  have := ((ex_holds₂ p _ hp h.one).1 _ _ ((h.iso s _).trans_le n2) n2).2.1
  rw [c, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, act_smul h.iso] at this
  exact smul_right_injective _ (m0 t2) this
omit h hp in
theorem exists_pos_mul_le_inv_prime_sq_mul_lt_one (c : ℝ) (c1 : 1 ≤ c) : ∃ δ > 0, c * δ ≤ (p : ℝ)⁻¹ ∧ δ ≤ (p : ℝ)⁻¹ ∧ c ^ 2 * δ < 1 := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have e : c ^ 2 * ((p : ℝ)⁻¹ / c ^ 2) = (p : ℝ)⁻¹ := mul_div_cancel₀ _ (by positivity)
  have d : 0 < (p : ℝ)⁻¹ / c ^ 2 := by positivity
  exact ⟨_, d, (mul_le_mul_of_nonneg_right (by nlinarith) d.le).trans e.le, div_le_self (by positivity) (by nlinarith), e.trans_lt (inv_lt_one_of_one_lt₀ p1)⟩
theorem mul_eq_mul_of_exp_intertwine {A B b : E} (q : ∀ᶠ s : Γ in 𝓝 1, s • A = A ∧ s • B = B ∧ ∀ l, OdL χ s l → exp ((l : ℚ_[p]) • A) * s • b = b * exp ((l : ℚ_[p]) • B)) : A * b = b * B := by
  obtain ⟨U, q⟩ := exists_openNormalSubgroup_of_eventually_nhds_one q
  obtain ⟨c, c1, hM⟩ := h.tb U
  obtain ⟨δ, δ0, -, δ1, δ2⟩ := exists_pos_mul_le_inv_prime_sq_mul_lt_one (p := p) c c1
  obtain ⟨ε, ε0, hε⟩ := exists_pos_forall_norm_smul_le (p := p) A δ0
  obtain ⟨η, η0, hη⟩ := exists_pos_forall_norm_smul_le (p := p) B δ0
  obtain ⟨g, g1, g2, g3, sl⟩ := hM (min 1 (min ε η)) (by positivity)
  simp only [lt_min_iff] at g3
  obtain ⟨l, l1, l0⟩ := lo_ex hp g3.1
  have nA := hε l ((lo_norm hp l1).trans_le g3.2.1.le)
  have nB := hη l ((lo_norm hp l1).trans_le g3.2.2.le)
  have fe : ∀ x : E, ‖(l : ℚ_[p]) • x‖ ≤ δ → ∀ t : Γ, t • x = x → t • exp ((l : ℚ_[p]) • x) = exp ((l : ℚ_[p]) • x) := fun x n t f => by
    rw [act_exp ex_holds₂ hp h.one h.iso t (n.trans δ1), act_smul h.iso, f]
  have e := (q g g1).2.2 l l1
  have := (dc_holds₂ _ _ h.one h.iso (fixedSubringOfSubgroup _ _) g c δ (isClosed_fixedRing_of_isometry h.iso _) (smul_mem_fxr_of_normal _ g) sl c1 δ2).2 _ ⟨trivial, fun t ht => fe A nA t (q t ht.1).1⟩ _ ⟨trivial, fun t ht => fe B nB t (q t ht.1).2.1⟩ b
    ⟨trivial, fun t ht => by simpa using (q t ht.1).2.2 0 ⟨by simp, by simp [MonoidHom.mem_ker.1 ht.2]⟩⟩
    ((exp_norm ex_holds₂ hp h.one (nA.trans δ1)).trans_le nA) ((exp_norm ex_holds₂ hp h.one (nB.trans δ1)).trans_le nB) (fe A nA g (q g g1).1) (fe B nB g (q g g1).2.1) e
  rw [this] at e
  have y := ex_iso hp b (nB.trans δ1) (nA.trans δ1)
  rw [e, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, mul_smul_comm, smul_mul_assoc] at y
  exact (smul_right_injective _ (l0 g2) y).symm
theorem senOperator_intertwine {u v : Γ → E} (hu : ∀ s t, u (s * t) = u s * s • u t) (hv : ∀ s t, v (s * t) = v s * s • v t) {P Q : Eˣ} {A B T : E} (g : OdG χ u P A) (g' : OdG χ v Q B)
    (i : ∀ᶠ s : Γ in 𝓝 1, u s * s • T = T * v s) : P * A * P⁻¹.1 * T = T * (Q * B * Q⁻¹.1) := by
  have := mul_eq_mul_of_exp_intertwine hp h (A := A) (B := B) (b := P⁻¹.1 * T * Q) (by
    filter_upwards [senOperator_eventually_fixed hp h hu g, senOperator_eventually_fixed hp h hv g', g, g', i] with s a b c d e
    refine ⟨a, b, fun l hl => ?_⟩
    rw [mul_assoc _ Q.1, ← d l hl, ← P.mul_right_inj, ← mul_assoc, ← c l hl, mul_assoc, ← smul_mul']
    simp only [mul_assoc, Units.mul_inv_cancel_left, smul_mul']
    rw [← mul_assoc, e, mul_assoc])
  have := congrArg (fun x => P.1 * x * Q⁻¹.1) this
  simpa [mul_assoc] using this
omit hp [TotallyDisconnectedSpace Γ] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] in
theorem cocycle_norm_sub_one_le_of_chi_near_one {w : Γ → E} (c : Continuous w) (U : OpenNormalSubgroup Γ) (z : ∀ s ∈ U, χ s = 1 → w s = 1) {δ : ℝ} (d : 0 < δ) : ∃ ε > 0, ∀ s ∈ U, ‖(χ s : ℤ_[p]) - 1‖ < ε → ‖w s - 1‖ ≤ δ := by
  have K : IsCompact {s | s ∈ U ∧ δ ≤ ‖w s - 1‖} := (U.isClosed.inter (isClosed_le continuous_const (c.sub continuous_const).norm)).isCompact
  obtain ⟨ε, e0, hε⟩ := K.exists_forall_le' (f := fun s => ‖(χ s : ℤ_[p]) - 1‖) (h.cc.sub continuous_const).norm.continuousOn (a := 0) fun s hs => norm_pos_iff.2 fun e =>
    absurd hs.2 (by rw [z s hs.1 (Units.ext (sub_eq_zero.1 e))]; simpa using d)
  exact ⟨ε, e0, fun s hs l => le_of_not_gt fun n => (hε s ⟨hs, n.le⟩).not_gt l⟩
theorem exists_senOperator {u : Γ → E} (hu : ∀ s t, u (s * t) = u s * s • u t) (u1 : u 1 = 1) (cu : Continuous u) : ∃ (P : Eˣ) (A : E), OdG χ u P A := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have un : ∀ (x : E) (r : ℝ), ‖x - 1‖ ≤ r → r < 1 → ∃ d : Eˣ, d.1 = x := fun x r a b => ⟨Units.oneSub (1 - x) (by rw [norm_sub_rev]; exact a.trans_lt b), sub_sub_cancel _ _⟩
  have cn : ∀ f : Γ → E, Continuous f → ∀ ε > 0, ∃ N : OpenNormalSubgroup Γ, ∀ s ∈ N, ‖f s - f 1‖ ≤ ε := fun f c ε e =>
    exists_openNormalSubgroup_of_eventually_nhds_one (((c.sub continuous_const (g := fun _ => f 1)).norm.tendsto 1).eventually_le_const (u := ε) (by simpa using e))
  obtain ⟨δ, δ0, δ1, -, -⟩ := exists_pos_mul_le_inv_prime_sq_mul_lt_one (p := p) p p1.le
  have δ2 := δ1.trans_lt (inv_lt_one_of_one_lt₀ p1)
  obtain ⟨U, hU⟩ := cn u cu δ δ0
  obtain ⟨x, x1, x2⟩ := ds_holds₂ U.toSubgroup E h.one (fun s => h.iso s.1) (χ.ker.subgroupOf _) (Set.range fun N : OpenNormalSubgroup Γ => N.toSubgroup.subgroupOf U.toSubgroup) p δ (fun s => u s)
    ⟨⟨_, U, rfl⟩, by rintro _ ⟨N, rfl⟩; have := Subgroup.finiteIndex_of_finite_quotient (H := N.toSubgroup); exact ⟨inferInstance, inferInstance⟩, by
      rintro _ ⟨N, rfl⟩ _ ⟨N', rfl⟩; exact ⟨_, ⟨N ⊓ N', rfl⟩, fun s hs => hs⟩⟩
    (fun x ε e => let ⟨N, k⟩ := cn _ (h.con x) ε e; ⟨_, ⟨N, rfl⟩, fun s hs => k s hs⟩) (by
      rintro _ ⟨N, rfl⟩
      obtain ⟨x, a, b⟩ := h.tr U N
      have := Subgroup.finiteIndex_of_finite_quotient (H := N.toSubgroup)
      have := Fintype.ofFinite (↥(U.toSubgroup ⊓ χ.ker) ⧸ N.toSubgroup.subgroupOf _)
      obtain ⟨f, r⟩ : ∃ f : (↥(U.toSubgroup ⊓ χ.ker) ⧸ N.toSubgroup.subgroupOf _) → Γ, IsCosetRepresentativeSystem₂ (U.toSubgroup ⊓ χ.ker) N.toSubgroup f := ⟨_, isCosetRepresentativeSystem_out _ _⟩
      have r' : IsCosetRepresentativeSystem₂ (χ.ker.subgroupOf U.toSubgroup) (N.toSubgroup.subgroupOf U.toSubgroup) fun q => ⟨f q, (r.1 q).1⟩ := ⟨fun q => (r.1 q).2, fun s hs => r.2 _ ⟨s.2, hs⟩⟩
      have fx : ∀ s ∈ χ.ker.subgroupOf U.toSubgroup ⊓ N.toSubgroup.subgroupOf U.toSubgroup, s • x = x := fun s hs => a.1 _ ⟨⟨s.2, hs.1⟩, hs.2⟩
      exact ⟨x, ⟨fx, (trc_eq_sum_smul_of_representatives r' fx).trans ((trc_eq_sum_smul_of_representatives r a.1).symm.trans a.2)⟩, b⟩) p1.le δ2 (fun s t => hu s t)
    (fun ε e => let ⟨N, k⟩ := cn _ cu ε e; ⟨_, ⟨N, rfl⟩, fun s hs => k s hs⟩) fun s => u1 ▸ hU s s.2
  obtain ⟨d, rfl⟩ := un x _ x1 δ2
  have gz : ∀ d : Eˣ, Continuous (fun s => d⁻¹.1 * (u s * s • d.1)) ∧ ∀ s t, d⁻¹.1 * (u (s * t) * (s * t) • d.1) = d⁻¹.1 * (u s * s • d.1) * s • (d⁻¹.1 * (u t * t • d.1)) := fun d =>
    ⟨continuous_const.mul (cu.mul (h.con _)), fun s t => by rw [hu, mul_assoc d⁻¹.1, mul_assoc (u s), mul_assoc (u s), mul_smul, ← smul_mul', ← smul_mul', Units.mul_inv_cancel_left]⟩
  obtain ⟨c, c1, hM⟩ := h.tb U
  obtain ⟨η, η0, η1, η2, η3⟩ := exists_pos_mul_le_inv_prime_sq_mul_lt_one (p := p) c c1
  have z1 : ∀ s ∈ U, χ s = 1 → d⁻¹.1 * (u s * s • d.1) = 1 := fun s a b => by rw [show u s * s • d.1 = d.1 from x2 ⟨s, a⟩ b, d.inv_mul]
  obtain ⟨ε, ε0, hε⟩ := cocycle_norm_sub_one_le_of_chi_near_one h (gz d).1 U z1 η0
  obtain ⟨g, g1, g2, g3, sl⟩ := hM (min 1 ε) (by positivity)
  obtain ⟨m, m1, m0⟩ := lo_ex hp (lt_min_iff.1 g3).1
  have n0 := hε g g1 (lt_min_iff.1 g3).2
  obtain ⟨y, y1, v, -, y2, v1, v2⟩ := (dc_holds₂ _ _ h.one h.iso (fixedSubringOfSubgroup _ _) g c η (isClosed_fixedRing_of_isometry h.iso _) (smul_mem_fxr_of_normal _ g) sl c1 η3).1 _ ⟨trivial, fun n hn => by
    have := (gz d).2 g (g⁻¹ * n * g)
    rwa [z1 (g⁻¹ * n * g) (U.mul_mem (U.mul_mem (U.inv_mem g1) hn.1) g1) (by simp [MonoidHom.mem_ker.1 hn.2]), smul_one, mul_one, show g * (g⁻¹ * n * g) = n * g by group, (gz d).2, z1 n hn.1 hn.2,
      one_mul] at this⟩ n0
  obtain ⟨e, rfl⟩ := un y _ y2 (η1.trans_lt (inv_lt_one_of_one_lt₀ p1))
  have nv : ‖v - 1‖ ≤ (p : ℝ)⁻¹ := by
    have a1 : ‖g • e.1 - 1‖ ≤ (p : ℝ)⁻¹ := by rw [← smul_one (M := Γ) g, ← smul_sub, h.iso]; exact y2.trans η1
    have q1 := inv_lt_one_of_one_lt₀ p1
    generalize d⁻¹.1 * (u g * g • d.1) = w at n0 v2
    have a2 : ‖(w - 1) * (g • e.1 - 1) + (w - 1) + (g • e.1 - 1) + -(e.1 - 1)‖ ≤ (p : ℝ)⁻¹ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (n0.trans η2))) a1))
        ((norm_neg _).trans_le (y2.trans η1)))
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ((n0.trans η2).trans q1.le)).trans a1)
    have := IsUltrametricDist.norm_add_le_max ((w - 1) * (g • e.1 - 1) + (w - 1) + (g • e.1 - 1) + -(e.1 - 1)) (-((e.1 - 1) * (v - 1)))
    rw [show (w - 1) * (g • e.1 - 1) + (w - 1) + (g • e.1 - 1) + -(e.1 - 1) + -((e.1 - 1) * (v - 1)) = v - 1 + (w * g • e.1 - e.1 * v) by noncomm_ring, v2, sub_self, add_zero, norm_neg, le_max_iff] at this
    rcases this with t | t
    · exact t.trans a2
    · nlinarith [norm_mul_le (e.1 - 1) (v - 1), norm_nonneg (v - 1), norm_nonneg (e.1 - 1), y2.trans η1]
  obtain ⟨a, a1, a2⟩ := (ex_holds₂ p E hp h.one).2 v nv
  have sa : ∀ r : ℤ_[p], ‖(r : ℚ_[p]) • a‖ ≤ (p : ℝ)⁻¹ := fun r => (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) r.2).trans a1)
  obtain ⟨cw, hw⟩ := gz (d * e)
  have z2 : ∀ s ∈ U, χ s = 1 → (d * e)⁻¹.1 * (u s * s • (d * e).1) = 1 := fun s a b => by
    rw [Units.val_mul, smul_mul', y1.2 s ⟨a, b⟩, ← mul_assoc (u s), show u s * s • d.1 = d.1 from x2 ⟨s, a⟩ b, ← Units.val_mul d, Units.inv_mul]
  have wg : (d * e)⁻¹.1 * (u g * g • (d * e).1) = v := by rw [mul_inv_rev, Units.val_mul, Units.val_mul, smul_mul', mul_assoc, ← mul_assoc (u g), ← mul_assoc d⁻¹.1, v2, Units.inv_mul_cancel_left]
  refine ⟨d * e, (m : ℚ_[p])⁻¹ • a, ?_⟩
  generalize d * e = P at cw hw z2 wg
  have wn : ∀ n : ℕ, OdL χ (g ^ n) (n * m) ∧ P⁻¹.1 * (u (g ^ n) * g ^ n • P.1) = exp (((n : ℤ_[p]) : ℚ_[p]) • a) := fun n => by
    induction n with
    | zero => exact ⟨⟨by simp, by simp⟩, by simp [u1]⟩
    | succ n ih =>
      rw [pow_succ, hw, ih.2, wg, show g ^ n • v = v from (MulAction.stabilizer Γ v).pow_mem v1 n, Nat.cast_succ, add_mul, one_mul, PadicInt.coe_add, add_smul, PadicInt.coe_one, one_smul,
        ((ex_holds₂ p E hp h.one).1 _ _ (sa n) a1).2.2 ((Commute.refl a).smul_left _), a2]
      exact ⟨(lo_all hp ih.1 m1).1, rfl⟩
  filter_upwards [U.isOpen.mem_nhds U.one_mem, lo_small hp h.cc (m : ℚ_[p])⁻¹ one_pos] with s s1 s2 l hl
  let r : ℤ_[p] := ⟨_, s2.2 l hl⟩
  have rl : r * m = l := Subtype.ext (inv_mul_cancel_right₀ (m0 g2) _)
  rw [smul_smul, ← Units.inv_mul_eq_iff_eq_mul]
  refine eq_of_forall_dist_le fun θ θ0 => ?_
  obtain ⟨ε', e0, he⟩ := cocycle_norm_sub_one_le_of_chi_near_one h cw U z2 θ0
  obtain ⟨n, hn⟩ := PadicInt.denseRange_natCast.exists_dist_lt r (lt_min θ0 e0)
  rw [dist_eq_norm, lt_min_iff] at hn
  have k := he _ (U.mul_mem (U.inv_mem (U.pow_mem g1 n)) s1) (by
    rw [← (lo_all hp hl (wn n).1).2, ← rl, ← sub_mul, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) m.2).trans_lt hn.2)
  refine (IsUltrametricDist.dist_triangle_max _ (exp (((n : ℤ_[p]) : ℚ_[p]) • a)) _).trans (max_le ?_ ?_)
  · rw [dist_eq_norm, ← mul_inv_cancel_left (g ^ n) s, hw, (wn n).2, ← mul_sub_one, show ∀ x : E, g ^ n • x - 1 = g ^ n • (x - 1) from fun x => by rw [smul_sub, smul_one]]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((h.iso _ _).trans_le k))
    simpa using (IsUltrametricDist.norm_add_le_max (exp (((n : ℤ_[p]) : ℚ_[p]) • a) - 1) 1).trans (max_le ((exp_norm ex_holds₂ hp h.one (sa n)).trans_le ((sa n).trans (inv_lt_one_of_one_lt₀ p1).le)) h.one)
  · rw [dist_comm, dist_eq_norm]
    refine ((ex_holds₂ p E hp h.one).1 _ _ (sa r) (sa n)).2.1.trans_le ?_
    rw [← sub_smul]
    exact (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (a1.trans (inv_lt_one_of_one_lt₀ p1).le)).trans hn.1.le)
end
end ProPGrothendieck.SenTheoryCharts
