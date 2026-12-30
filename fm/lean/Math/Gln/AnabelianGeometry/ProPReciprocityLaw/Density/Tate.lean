import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.TateInvariants

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open Filter Topology AnabelianReciprocityLaw.DeRham AnabelianReciprocityLaw.DeRham.Tate

variable {p : ℕ} [hp : Fact p.Prime]

namespace UnramifiedDescent
variable {m : ℕ} {z ζ ξ : PadicAlgCl p} {g : LocalGroup p}

theorem norm_sub_lt_one_trans (h : ‖z - ζ‖ < 1) (h' : ‖ζ - ξ‖ < 1) : ‖z - ξ‖ < 1 := by
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')

theorem norm_eq_one_of_pow (hm : ¬ p ∣ m) (hζ : ζ ^ m = 1) : ‖ζ‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (n := m) (by rintro rfl; simp at hm)).1
    (by rw [← norm_pow, hζ, norm_one])

theorem one_le_norm_sub (hm : ¬ p ∣ m) (hζ : ζ ^ m = 1) (hξ : ξ ^ m = 1) (h : ζ ≠ ξ) :
    1 ≤ ‖ζ - ξ‖ := by
  have h0 : ξ ≠ 0 := by simp [← norm_pos_iff, norm_eq_one_of_pow hm hξ]
  have hw : (ζ / ξ) ^ m = 1 := by simp [div_pow, hζ, hξ]
  calc 1 = ‖(m : PadicAlgCl p)‖ := by
        rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap',
          Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 hm)]
    _ = ‖∑ i ∈ Finset.range m, ((ζ / ξ) ^ i - 1)‖ := by
        simp [geom_sum_eq (div_ne_one_of_ne h), hw]
    _ ≤ ‖ζ / ξ - 1‖ :=
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => by
          rw [← geom_sum_mul, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) <|
            IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
              rw [norm_pow, norm_eq_one_of_pow hm hw, one_pow]
    _ = _ := by simp [div_sub_one h0, norm_eq_one_of_pow hm hξ]

theorem exists_rootOfUnity_near (hm : m ≠ 0) (h : ‖z ^ m - 1‖ < 1) :
    ∃ ζ, ζ ^ m = 1 ∧ ‖z - ζ‖ < 1 := by
  have : NeZero m := ⟨hm⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) m
  have prod := hξ.pow_sub_pow_eq_prod_sub_mul z 1 hm.bot_lt
  simp only [one_pow, mul_one] at prod
  contrapose! h
  rw [prod, norm_prod]
  exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
    fun ζ hζ => h ζ ((Polynomial.mem_nthRootsFinset hm.bot_lt 1).1 hζ)

theorem exists_norm_pow_sub_one_lt (hz : ‖z‖ = 1) : ∃ m ≠ 0, ‖z ^ m - 1‖ < 1 := by
  obtain ⟨L, _, hL, -⟩ := exists_fixedField (openStabilizer z)
  have := FiniteDimensional.proper ℚ_[p] L
  let y : L := ⟨z, (hL z).2 fun _ => id⟩
  obtain ⟨a, -, φ, mono, lim⟩ := (isCompact_closedBall (0 : L) 1).tendsto_subseq (x := (y ^ ·))
    fun n => by rw [mem_closedBall_zero_iff, norm_pow, show ‖y‖ = 1 from hz, one_pow]
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq 1 one_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (mono n.lt_add_one)
  have near : dist (z ^ φ (n + 1)) (z ^ φ n) < 1 := hn (n + 1) n.le_succ
  rw [dist_eq_norm, hk, add_assoc, pow_add, ← mul_sub_one, norm_mul, norm_pow, hz] at near
  exact ⟨k + 1, k.succ_ne_zero, by simpa using near⟩

theorem exists_teichmuller (hz : ‖z‖ = 1) : ∃ m, ¬ p ∣ m ∧ ∃ ζ, ζ ^ m = 1 ∧ ‖z - ζ‖ < 1 := by
  obtain ⟨n, hn, h⟩ := exists_norm_pow_sub_one_lt hz
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  rw [pow_mul'] at h
  obtain ⟨ξ, hξ, near⟩ := exists_rootOfUnity_near (left_ne_zero_of_mul hn) h
  refine ⟨m, hm, exists_rootOfUnity_near (right_ne_zero_of_mul hn) (norm_sub_lt_one_trans near ?_)⟩
  rcases eq_or_ne ξ 1 with rfl | ne
  · simp
  obtain ⟨k, hk⟩ := exists_isPrimitiveRoot hξ ne
  exact not_le.1 fun le => (inv_lt_one_of_one_lt₀ (one_lt_prime p)).not_ge
    ((one_le_pow₀ le).trans_eq (norm_sub_one_pow_totient hk))

def FixesUnramified (g : LocalGroup p) : Prop := ∀ m, ¬ p ∣ m → ∀ ζ, ζ ^ m = 1 → g ζ = ζ

theorem FixesUnramified.conj (hg : FixesUnramified g) (h : LocalGroup p) :
    FixesUnramified (h⁻¹ * (g * h)) := fun m hm ζ hζ =>
  h.symm_apply_eq.2 (hg m hm (h ζ) (by rw [← map_pow, hζ, map_one]))

theorem FixesUnramified.isInertial (hg : FixesUnramified g) : IsInertial g.toRingEquiv := by
  refine ⟨Tate.norm_conj g, fun z hz => ?_⟩
  obtain ⟨ζ, fix, near⟩ : ∃ ζ, g ζ = ζ ∧ ‖z - ζ‖ < 1 := by
    rcases hz.lt_or_eq with h | h
    · exact ⟨0, map_zero g, by simpa⟩
    · obtain ⟨m, hm, ζ, hζ, near⟩ := exists_teichmuller h
      exact ⟨ζ, hg m hm ζ hζ, near⟩
  exact norm_sub_lt_one_trans (z := g z) (ζ := ζ) (by rwa [← fix, ← map_sub, Tate.norm_conj])
    (by rwa [norm_sub_rev])

theorem exists_stabilizer_subset {U : Set (LocalGroup p)} (hU : IsOpen U)
    (h : ∀ g, FixesUnramified g → g ∈ U) :
    ∃ m, ¬ p ∣ m ∧ ∃ ζ, ζ ^ m = 1 ∧ ∀ g : LocalGroup p, g ζ = ζ → g ∈ U := by
  have : Nonempty {m // ¬ p ∣ m} := ⟨1, hp.out.not_dvd_one⟩
  obtain ⟨⟨m, hm⟩, sub⟩ := exists_subset_nhds_of_compactSpace (U := U)
    (V := fun m : {m // ¬ p ∣ m} => {g : LocalGroup p | ∀ ζ, ζ ^ m.1 = 1 → g ζ = ζ})
    (fun m n => ⟨⟨m * n, hp.out.not_dvd_mul m.2 n.2⟩,
      fun g hg ζ hζ => hg ζ (by rw [pow_mul, hζ, one_pow]),
      fun g hg ζ hζ => hg ζ (by rw [pow_mul', hζ, one_pow])⟩)
    (fun m => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun ζ => isClosed_iInter fun _ => (openStabilizer ζ).isClosed)
    (hU.mem_nhdsSet.2 fun g hg => h g fun m hm => Set.mem_iInter.1 hg ⟨m, hm⟩)
  have : NeZero m := ⟨by rintro rfl; simp at hm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) m
  refine ⟨m, hm, ζ, hζ.1, fun g hg => sub fun ξ hξ => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  rw [map_pow, hg]

theorem pow_eq_one_of_mem_conjugates {H : Subgroup (LocalGroup p)} (hζ : ζ ^ m = 1)
    (h : ξ ∈ conjugates H ζ) : ξ ^ m = 1 := by
  obtain ⟨g, -, rfl⟩ := mem_conjugates.1 h
  rw [← map_pow, hζ, map_one]

open scoped Classical in
theorem norm_euler_le_one {H : Subgroup (LocalGroup p)} (hm : ¬ p ∣ m) (hζ : ζ ^ m = 1)
    (h : ξ ∈ conjugates H ζ) : ‖euler H ζ ξ‖ ≤ 1 := by
  obtain ⟨g, hg, rfl⟩ := mem_conjugates.1 h
  rw [← conj_euler hg, Tate.norm_conj]
  refine (norm_euler_le (norm_eq_one_of_pow hm hζ).le).trans (inv_le_one_of_one_le₀ ?_)
  rw [different, norm_prod]
  exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
    fun s hs => one_le_norm_sub hm hζ (pow_eq_one_of_mem_conjugates hζ (Finset.mem_of_mem_erase hs))
      (Finset.ne_of_mem_erase hs).symm

def tateTwist (g : LocalGroup p) : ℂ_[p] →+ ℂ_[p] :=
  .mk' (fun v => cyclotomic g • act g v) fun _ _ => by rw [map_add, smul_add]

theorem tateTwist_apply (g : LocalGroup p) (v : ℂ_[p]) : tateTwist g v = cyclotomic g • act g v := rfl

theorem tateTwist_mul (g h : LocalGroup p) (v : ℂ_[p]) :
    tateTwist (g * h) v = tateTwist g (tateTwist h v) := by
  simp only [tateTwist_apply, cyclotomic_mul, act_mul, act_smul, mul_smul]

theorem tateTwist_coe_mul (g : LocalGroup p) (a : PadicAlgCl p) (v : ℂ_[p]) :
    tateTwist g (a * v) = g a * tateTwist g v := by
  simp only [tateTwist_apply, map_mul, act_coe, mul_smul_comm]

theorem norm_tateTwist (g : LocalGroup p) (v : ℂ_[p]) : ‖tateTwist g v‖ = ‖v‖ := by
  rw [tateTwist_apply, norm_smul, norm_cyclotomic, norm_act, one_mul]

theorem isOpen_norm_tateTwist_sub_lt (v : ℂ_[p]) (ε : ℝ) :
    IsOpen {g : LocalGroup p | ‖tateTwist g v - v‖ < ε} := by
  have := continuous_act_prod.comp (Continuous.prodMk_left (X := LocalGroup p) v)
  exact isOpen_lt ((continuous_cyclotomic.smul this).sub continuous_const).norm continuous_const

def AlmostFixed (G : OpenSubgroup (LocalGroup p)) (δ : ℝ) (v : ℂ_[p]) : Prop :=
  ∀ g ∈ G, ‖tateTwist g v - v‖ ≤ δ ∧ (FixesUnramified g → tateTwist g v = v)

variable {G : OpenSubgroup (LocalGroup p)} {δ ε : ℝ} {v : ℂ_[p]}

theorem AlmostFixed.exists_improvement (hv : AlmostFixed G δ v) (hε : 0 < ε) :
    ∃ w, AlmostFixed G ε w ∧ ‖w - v‖ ≤ δ := by
  obtain ⟨m, hm, ζ, hζ, small⟩ := exists_stabilizer_subset
    (G.isClosed.isOpen_compl.union (isOpen_norm_tateTwist_sub_lt v ε))
    fun g hg => not_or_of_imp fun mem => by simpa [(hv g mem).2 hg]
  choose! r hr hrζ using fun s => (mem_conjugates (H := G.1) (x := ζ) (y := s)).1
  have bound {η : ℝ} (a : PadicAlgCl p → PadicAlgCl p) (f f' : PadicAlgCl p → ℂ_[p])
      (h : ∀ s ∈ conjugates G.1 ζ, a s ∈ conjugates G.1 ζ ∧ ‖f s - f' s‖ ≤ η) :
      ‖∑ s ∈ conjugates G.1 ζ, (euler G.1 ζ (a s) : ℂ_[p]) * f s -
        ∑ s ∈ conjugates G.1 ζ, (euler G.1 ζ (a s) : ℂ_[p]) * f' s‖ ≤ η := by
    rw [← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨ζ, self_mem_conjugates⟩ fun s hs => ?_
    grw [← mul_sub, norm_mul, PadicComplex.norm_extends, norm_euler_le_one hm hζ (h s hs).1, one_mul,
      (h s hs).2]
  let w : ℂ_[p] := ∑ s ∈ conjugates G.1 ζ, (euler G.1 ζ s : ℂ_[p]) * tateTwist (r s) v
  refine ⟨w, fun g (hg : g ∈ G.1) => ?_, ?_⟩
  · have mem (s) (hs : s ∈ conjugates G.1 ζ) : (r (g s))⁻¹ * (g * r s) ∈ G.1 :=
      mul_mem (inv_mem (hr _ (conj_mem_conjugates hg hs))) (mul_mem hg (hr s hs))
    have key {η : ℝ} (h : ∀ s ∈ conjugates G.1 ζ, ‖tateTwist ((r (g s))⁻¹ * (g * r s)) v - v‖ ≤ η) :
        ‖tateTwist g w - w‖ ≤ η := by
      unfold w
      rw [map_sum, ← sum_conjugates hg fun s => (euler G.1 ζ s : ℂ_[p]) * tateTwist (r s) v]
      simp only [tateTwist_coe_mul, conj_euler hg]
      refine bound g _ _ fun s hs => ⟨conj_mem_conjugates hg hs, (h s hs).trans_eq' ?_⟩
      rw [← norm_tateTwist (r (g s)), map_sub, ← tateTwist_mul, mul_inv_cancel_left, tateTwist_mul]
    refine ⟨key fun s hs => le_of_lt ((small _ ?_).neg_resolve_left (mem s hs)),
      fun fix => eq_of_norm_sub_le_zero (key fun s hs => ?_)⟩
    · exact (AlgEquiv.symm_apply_eq _).2
        ((congrArg g (hrζ s hs)).trans (hrζ _ (conj_mem_conjugates hg hs)).symm)
    · rw [(hv _ (mem s hs)).2, sub_self, norm_zero]
      rw [fix m hm s (pow_eq_one_of_mem_conjugates hζ hs)]
      exact fix.conj _
  · simpa only [w, id, ← Finset.sum_mul, PadicComplex.coe_eq, ← map_sum, sum_euler, map_one, one_mul]
      using bound id (fun s => tateTwist (r s) v) (fun _ => v) fun s hs => ⟨hs, (hv _ (hr s hs)).1⟩

theorem AlmostFixed.exists_fixed (hv : AlmostFixed G δ v) (hδ : 0 < δ) :
    ∃ w, (∀ g ∈ G, tateTwist g w = w) ∧ dist v w ≤ 2 * δ := by
  choose! next almost near using fun (n : ℕ) (v : ℂ_[p]) (hv : AlmostFixed G (δ * 2⁻¹ ^ n) v) =>
    hv.exists_improvement (ε := δ * 2⁻¹ ^ (n + 1)) (by positivity)
  let u (n : ℕ) : ℂ_[p] := n.rec v next
  have hu (n : ℕ) : AlmostFixed G (δ * 2⁻¹ ^ n) (u n) := by
    induction n with
    | zero => rwa [pow_zero, mul_one]
    | succ n ih => exact almost n _ ih
  have step (n : ℕ) : dist (u n) (u (n + 1)) ≤ δ * 2⁻¹ ^ n :=
    (dist_eq_norm' _ _).trans_le (near n _ (hu n))
  obtain ⟨w, lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ two_inv_lt_one step)
  refine ⟨w, fun g hg => eq_of_norm_sub_le_zero ?_,
    (dist_le_of_le_geometric_of_tendsto₀ _ _ two_inv_lt_one step lim).trans_eq (by ring)⟩
  have cont := (AddMonoidHomClass.isometry_of_norm _ (norm_tateTwist g)).continuous
  exact (le_of_tendsto_of_tendsto' (((cont.tendsto w).comp lim).sub lim).norm
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) two_inv_lt_one).const_mul δ)
    fun n => (hu n g hg).1).trans_eq (mul_zero δ)

end UnramifiedDescent

open UnramifiedDescent in
variable (p) in
theorem tateInertia : TateInertia p := by
  intro c h
  by_contra hc
  have pos := norm_pos_iff.2 hc
  obtain ⟨G, hG⟩ : ∃ G, AlmostFixed G (‖c‖ / 4) c := by
    refine eventually_nhds_one_iff.1 ?_
    filter_upwards [eventually_map.1 h, (isOpen_norm_tateTwist_sub_lt c (‖c‖ / 4)).mem_nhds (x := 1)
      (by simpa [tateTwist_apply])] with g fixed near
    exact ⟨le_of_lt near, fun hg => (Algebra.smul_def _ _).trans
      (fixed hg.isInertial (act g) (continuous_act g) (act_coe g)).symm⟩
  obtain ⟨w, fixed, near⟩ := hG.exists_fixed (by positivity)
  have zero : w⁻¹ = 0 := Forms.Rigidity.MochizukiProPIsomorphism.eq_zero_of_act_eq_cyclotomic_smul G fun g hg => by
    rw [map_inv₀, (eq_inv_smul_iff₀ (cyclotomic_ne_zero g)).2 (fixed g hg), smul_inv₀, inv_inv]
  rw [inv_eq_zero.1 zero, dist_zero_right] at near
  linarith

end MainClauses.AnabelianReciprocity.ProP.Density
