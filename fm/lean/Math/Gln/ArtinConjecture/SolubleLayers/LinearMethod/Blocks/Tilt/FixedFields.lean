import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Tilt.Basic
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tilt
variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def graph : Subring (Cfl p × Qp p) :=
  ((((PreTilt.coeff 0).comp (RingHom.fst (Fl p) (PadicComplexIntegers₃ p))).eqLocus ((Ideal.Quotient.mk _).comp (RingHom.snd _ _))).map
    ((algebraMap (Fl p) (Cfl p)).prodMap (𝓞_ℂ_[p]).subtype)).comap ((RingHom.id _).prodMap (algebraMap (Qp p) ℂ_[p]))

theorem mem_graph {x : Cfl p} {y : Qp p} :
    (x, y) ∈ graph p ↔ ∃ X : Fl p, algebraMap _ _ X = x ∧ ‖(X.untilt : ℂ_[p]) - y‖ ≤ (p : ℝ)⁻¹ := by
  have k (X : Fl p) (a : PadicComplexIntegers₃ p) : PreTilt.coeff 0 X = Ideal.Quotient.mk _ a ↔ ‖(X.untilt : ℂ_[p]) - a‖ ≤ (p : ℝ)⁻¹ := by
    rw [← np, ← mk_eq_iff, PreTilt.mk_untilt_eq_coeff_zero]
  constructor
  · rintro ⟨⟨X, a⟩, h, e⟩
    have e2 : (a : ℂ_[p]) = y := congrArg Prod.snd e
    exact ⟨X, congrArg Prod.fst e, e2 ▸ (k X a).1 h⟩
  · rintro ⟨X, rfl, h⟩
    refine ⟨(X, ⟨y, (mem_padicComplexInt_iff_norm_le_one₃ _).2 ?_⟩), (k _ _).2 h, rfl⟩
    rw [← sub_sub_cancel (X.untilt : ℂ_[p]) y]
    exact (norm_sub_le_max_ultrametric₃ _ _).trans (max_le (nOC _) (h.trans prime_inv_lt_one.le))

theorem graph_norm {x : Cfl p} {y : Qp p} (h : (x, y) ∈ graph p) {η : ℝ} (e : (p : ℝ)⁻¹ ≤ η) : ‖x‖ ≤ η ↔ ‖y‖ ≤ η := by
  rw [mem_graph] at h
  obtain ⟨X, rfl, h⟩ := h
  rw [norm_algebraMap_tilt, nF, ← PadicComplex.norm_extends p y]
  constructor <;> intro k
  · simpa only [sub_sub_cancel] using (norm_sub_le_max_ultrametric₃ _ _).trans (max_le k (h.trans e))
  · simpa only [add_sub_cancel] using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le k (h.trans e))

theorem graph_dist {x x' : Cfl p} {y y' : Qp p} (h : (x, y) ∈ graph p) (k : (x', y') ∈ graph p) {η : ℝ} (e : (p : ℝ)⁻¹ ≤ η) :
    ‖x - x'‖ ≤ η ↔ ‖y - y'‖ ≤ η := graph_norm (Prod.mk_sub_mk x x' y y' ▸ sub_mem h k) e

theorem graph_smul {x : Cfl p} {y : Qp p} (h : (x, y) ∈ graph p) {w : Weil p} (e : deg w = 0) : (w • x, gal w y) ∈ graph p := by
  rw [mem_graph] at h
  obtain ⟨X, rfl, h⟩ := h
  refine mem_graph.2 ⟨_, (smul_algebraMap_of_deg_eq_zero e X).symm, ?_⟩
  rw [← norm_σC (gal w), map_sub, σC_coe] at h
  rw [untilt_σF]; exact h

theorem graph_of_eq {X : Fl p} {y : Qp p} (h : (X.untilt : ℂ_[p]) = y) : (algebraMap _ _ X, y) ∈ graph p :=
  mem_graph.2 ⟨X, rfl, by simp [h]⟩

theorem graph_left {y : Qp p} (h : ‖y‖ ≤ 1) : ∃ x, (x, y) ∈ graph p :=
  (untilt_surj (⟨y, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ : PadicComplexIntegers₃ p)).elim fun _ e =>
    ⟨_, graph_of_eq (congrArg Subtype.val e)⟩

theorem graph_right {x : Cfl p} (h : ‖x‖ ≤ 1) : ∃ y, (x, y) ∈ graph p ∧ ∀ w : Weil p, deg w = 0 → w • x = x → gal w y = y := by
  obtain ⟨X, hX⟩ := exists_algebraMap_eq_of_norm_le_one₂ h
  have := p_pos (p := p)
  obtain ⟨y, a, b⟩ := axC ((degHom.toMonoidHom.ker ⊓ MulAction.stabilizer (Weil p) x).map gal.toMonoidHom) X.untilt
    ((p : ℝ)⁻¹ / p ^ p) (by positivity) (by
      rintro _ ⟨w, ⟨a, b : w • x = x⟩, rfl⟩
      rw [← hX, smul_algebraMap_of_deg_eq_zero a] at b
      have e := untilt_σF (gal w) X
      rw [IsFractionRing.injective _ _ b] at e
      have e : σC (gal.toMonoidHom w) X.untilt = X.untilt := congrArg Subtype.val e.symm
      rw [e, sub_self, norm_zero]; positivity)
  exact ⟨y, mem_graph.2 ⟨X, hX, b.trans_eq (by field_simp)⟩, fun w c d => a _ ⟨w, ⟨c, d⟩, rfl⟩⟩

theorem graph_per {t : Qp p} (h : t ∈ per p (Qp p)) : ∃ x ∈ algClosurePrimeField p, (x, t) ∈ graph p := by
  have t1 := norm_per_le h
  obtain ⟨_ | f, f0, h⟩ := h
  · omega
  obtain ⟨X, hX⟩ := exists_seq (fun n => t ^ p ^ (f * n)) (fun n => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) t1)
    fun n => by conv_rhs => rw [← h]
                ring
  refine ⟨_, per_map (algebraMap (Fl p) (Cfl p)) (x := X) ⟨_, f0, tilt_ext_untilt_rt fun n => Subtype.ext ?_⟩, graph_of_eq ((hX 0).trans ?_)⟩
  · rw [map_pow, map_pow, SubmonoidClass.coe_pow, hX, ← map_pow, pow_right_comm, h]
  · rw [mul_zero, pow_zero, pow_one]; rfl

theorem pow_inj (n : ℕ) {x y : Cfl p} : x ^ p ^ n = y ^ p ^ n ↔ x = y := (iterateFrobenius (Cfl p) p n).injective.eq_iff
theorem pow_surj (n : ℕ) (x : Cfl p) : ∃ y, y ^ p ^ n = x := IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos n)

theorem exists_pow_pow_lt {a ε : ℝ} (a0 : 0 ≤ a) (a1 : a < 1) (e0 : 0 < ε) : ∃ n, a ^ p ^ n < ε :=
  (exists_pow_lt_of_lt_one e0 a1).imp fun n h => (pow_le_pow_of_le_one a0 a1.le (self_le_prime_pow n)).trans_lt h

theorem mem_fbar_of_inertia_fixed {x : Cfl p} (h : ∀ w : Weil p, deg w = 0 → w • x = x) : x ∈ algClosurePrimeField p := by
  have k (x : Cfl p) (h : ∀ w : Weil p, deg w = 0 → w • x = x) (x1 : ‖x‖ < 1) : x = 0 := by
    by_contra x0
    obtain ⟨n, hn⟩ := exists_pow_pow_lt (p := p) (prime_inv_pos (p := p)).le prime_inv_lt_one (norm_pos_iff.2 x0)
    obtain ⟨x, rfl⟩ := pow_surj n x
    simp only [smul_pow', pow_inj, norm_pow] at h hn x1
    have x1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 x1
    have hn := lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) hn
    obtain ⟨y, a, b⟩ := graph_right x1.le
    exact hn.not_ge ((graph_norm a le_rfl).2 (norm_le_of_unramified (fun g hg => b hg.weil rfl (h _ rfl))
      (((graph_norm a hn.le).1 le_rfl).trans_lt x1)))
  rcases le_or_gt ‖x‖ 1 with x1 | x1
  · obtain ⟨X, rfl⟩ := exists_algebraMap_eq_of_norm_le_one₂ x1
    obtain ⟨r, a, b⟩ := exists_residue_rep_tiltNorm_sub_lt_one X
    have m : algebraMap _ _ r ∈ algClosurePrimeField p := per_map (algebraMap (Fl p) (Cfl p)) a
    rw [← norm_algebraMap_tilt, map_sub] at b
    rwa [sub_eq_zero.1 (k _ (fun w e => by rw [smul_sub, h w e, smul_eq_of_mem_fbar_of_deg_zero e m]) b)]
  · rw [inv_eq_zero.1 (k x⁻¹ (fun w e => by rw [smul_inv'', h w e]) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ x1))]
    exact zero_mem _

variable (p) in
def cycKer : Subgroup (Weil p) := degHom.toMonoidHom.ker ⊓ cyc.ker

theorem mem_cycKer {w : Weil p} : w ∈ cycKer p ↔ deg w = 0 ∧ cyc w = 1 := Iff.rfl

instance : (cycKer p).Normal := Subgroup.normal_inf_normal _ _

theorem approx_zeta (z : P.Roots p) {x : Cfl p} (h : ∀ w ∈ cycKer p, w • x = x) (x1 : ‖x‖ ≤ 1) {ε : ℝ} (e0 : 0 < ε) :
    ∃ y ∈ AddSubgroup.closure {y | ∃ c ∈ algClosurePrimeField p, ∃ a, c * zeta z a = y}, ‖x - y‖ ≤ ε := by
  let S : Submonoid (Cfl p) :=
    { carrier := {y | ∃ c ∈ algClosurePrimeField p, ∃ a, c * zeta z a = y}
      one_mem' := ⟨1, one_mem _, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨c, hc, a, rfl⟩ ⟨d, hd, b, rfl⟩
        exact ⟨_, mul_mem hc hd, a + b, by rw [AddChar.map_add_eq_mul]; ring⟩ }
  obtain ⟨n, hn⟩ := exists_pow_pow_lt (p := p) (prime_inv_pos (p := p)).le prime_inv_lt_one e0
  obtain ⟨x, rfl⟩ := pow_surj n x
  simp only [smul_pow', pow_inj, norm_pow] at h x1
  have x1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 x1
  obtain ⟨y, a, b⟩ := graph_right x1
  obtain ⟨_, ⟨⟨u, v⟩, ⟨c, d⟩, rfl⟩, e⟩ := approx_cyclo ((graph p ⊓ (Subring.closure (S : Set (Cfl p))).comap (RingHom.fst _ _)).map (RingHom.snd _ _))
    (fun n => ⟨_, ⟨_, ⟨graph_of_eq (untilt_zetaFlat z _), Subring.subset_closure ⟨1, one_mem _, _, one_mul _⟩⟩, rfl⟩, isPrimitiveRoot_ee_inv_prime_pow z n⟩)
    (fun t ht => (graph_per ht).elim fun c h => ⟨_, ⟨h.2, Subring.subset_closure ⟨c, h.1, 0, by simp⟩⟩, rfl⟩)
    (fun g hg e => b hg.weil rfl (h _ ⟨rfl, Units.ext e⟩)) ((graph_norm a prime_inv_lt_one.le).1 x1) (prime_inv_pos (p := p))
  refine ⟨u ^ p ^ n, ?_, le_trans ?_ hn.le⟩
  · have := Subring.mem_closure_iff.1 (pow_mem (show u ∈ Subring.closure (S : Set (Cfl p)) from d) (p ^ n))
    rwa [Submonoid.closure_eq] at this
  · rw [← sub_pow_char_pow, norm_pow]
    gcongr
    exact (graph_dist a c le_rfl).2 e

theorem tilt_seq {η : ℝ} (e : (p : ℝ)⁻¹ ≤ η) (e1 : η < 1) (y : ℕ → Qp p) (y1 : ∀ n, ‖y n‖ ≤ 1) (h : ∀ n, ‖y n - y (n + 1) ^ p‖ ≤ η) :
    ∃ x : Cfl p, ∀ w : Weil p, deg w = 0 → ((∀ n, gal w (y n) = y n) → w • x = x) ∧ (w • x = x → ‖gal w (y 0) - y 0‖ ≤ η) := by
  have e0 := prime_inv_pos.le.trans e
  choose X hX using fun n => graph_left (y1 n)
  have pw (n : ℕ) {a b : Cfl p} (h : ‖a - b‖ ≤ η) : dist (a ^ p ^ n) (b ^ p ^ n) ≤ η * η ^ n := by
    rw [dist_eq_norm, ← sub_pow_char_pow, norm_pow, ← pow_succ']
    exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans (pow_le_pow_of_le_one e0 e1.le (Nat.lt_pow_self hp.out.one_lt))
  have st (n : ℕ) : dist (X n ^ p ^ n) (X (n + 1) ^ p ^ (n + 1)) ≤ η * η ^ n := by
    rw [pow_succ', pow_mul]
    exact pw n ((graph_dist (hX n) (Prod.pow_mk (X (n + 1)) (y (n + 1)) p ▸ pow_mem (hX (n + 1)) p) e).2 (h n))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun n => X n ^ p ^ n) η η e1 st)
  refine ⟨x, fun w hw => ⟨fun f => ?_, fun f => ?_⟩⟩
  · refine dist_le_zero.1 ((le_of_tendsto_of_tendsto' ((hx.const_smul w).dist hx)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one e0 e1).const_mul η) fun n => ?_).trans_eq (mul_zero _))
    rw [smul_pow']
    exact pw n ((graph_dist (graph_smul (hX n) hw) (hX n) e).2 (by simpa [f n]))
  · have : dist (X 0) x ≤ η := le_of_tendsto' (tendsto_const_nhds.dist hx) fun n => by
      induction n with
      | zero => simpa
      | succ n ih =>
        exact (IsUltrametricDist.dist_triangle_max _ _ _).trans
          (max_le ih ((st n).trans (mul_le_of_le_one_right e0 (pow_le_one₀ e0 e1.le))))
    refine (graph_dist (graph_smul (hX 0) hw) (hX 0) e).1 ?_
    rw [show w • X 0 - X 0 = w • (X 0 - x) - (X 0 - x) by rw [smul_sub, f]; ring]
    exact (norm_sub_le_max_ultrametric₃ _ _).trans (by rwa [norm_smul_zero hw, max_self, ← dist_eq_norm])

open PeriodModulesAndTowers.SenRamifiedTowerTraces PhiModuleTheory.T.TameResidues PhiModuleTheory.T.PthPowerApproximationInTower PhiModuleTheory.T.CyclotomicFixedFieldTower in
theorem separate (U : Subgroup (PadicAbsoluteGaloisGroup₂ p)) (hU : IsOpen (U : Set (PadicAbsoluteGaloisGroup₂ p))) {s : Weil p} (hs : s ∈ cycKer p)
    (h : ∀ x : Cfl p, (∀ w ∈ cycKer p, gal w ∈ U → w • x = x) → s • x = x) : gal s ∈ U := by
  by_contra sU
  let χ : U →* ℤ_[p]ˣ := MonoidHom.mk' (fun g => cyclotomicCharacter (Qp p) p g.1.toRingEquiv) fun a b =>
    Units.ext (chi_mul a.1 b.1)
  have hc : Continuous fun g : U => (χ g : ℤ_[p]) :=
    (Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qp p))).comp continuous_subtype_val
  have hq0 : 0 < ‖(p : ℤ_[p])‖ := by rw [PadicInt.norm_p]; exact prime_inv_pos
  obtain ⟨σ, ⟨σU, σ1⟩, σ2, σ3⟩ := ex_sigma _ (open_Hs χ hU hc (half_pos hq0))
  obtain ⟨L, θ, mono, t1, h1, h2, h3, h4⟩ := tower χ hU hc ⟨σ, σU⟩ σ2 (σ1.trans_lt (half_lt_self hq0))
    fun h => σ3 (congrArg Units.val h)
  obtain ⟨k, ζ, hζ, z1, z2, z3⟩ := root_near (p := p) t1
  obtain ⟨m, hm⟩ := h4 ((p : ℝ) ^ (-k : ℤ)) (zpow_pos p_pos _) (1 - ζ) fun g hg => by
    rw [map_sub, map_one, (fix_iff hζ g.1).2 hg]
  have e1 : max θ (p : ℝ)⁻¹ < 1 := max_lt t1 prime_inv_lt_one
  have key := PhiModuleTheory.T.AlmostSurjectiveTrace.shrink (fun y => ∃ n, y ∈ L n) (gal s) z3 z2 z1 (by
      rw [map_sub, map_one, (fix_iff hζ _).2 (by rw [show chi (gal s) = 1 from congrArg Units.val hs.2, sub_self, norm_zero]; positivity)])
    (by positivity) e1
    (by
      rintro y ⟨n, hy⟩ y1
      obtain ⟨x, x1, x2, x3⟩ := h1 n y hy y1
      exact ⟨x, ⟨_, x1⟩, ⟨max (n + 1) m, div_mem (mono (le_max_left _ _)
        (sub_mem (mono n.le_succ hy) (pow_mem x1 p))) (mono (le_max_right _ _) hm)⟩, x2, x3⟩)
    (by
      intro y hy y1
      have : ∀ a : {y : Qp p // (∃ n, y ∈ L n) ∧ ‖y‖ ≤ 1}, ∃ b : {y : Qp p // (∃ n, y ∈ L n) ∧ ‖y‖ ≤ 1}, ‖a.1 - b.1 ^ p‖ ≤ θ :=
        fun ⟨y, ⟨n, hy⟩, y1⟩ => (h1 n y hy y1).elim fun x h => ⟨⟨x, ⟨_, h.1⟩, h.2.1⟩, h.2.2⟩
      choose f hf using this
      obtain ⟨x, hx⟩ := tilt_seq (le_max_right _ _) e1 (fun n => (f^[n] ⟨y, hy, y1⟩).1) (fun n => (f^[n] _).2.2) fun n => by
        rw [Function.iterate_succ_apply']; exact le_max_of_le_left (hf _)
      exact (hx s hs.1).2 (h x fun w a b => (hx w a.1).1 fun n => (f^[n] ⟨y, hy, y1⟩).2.1.elim fun i hi => h2 i _ hi ⟨_, b⟩ a.2))
  obtain ⟨z, hz, h5⟩ := h3 _ sU
  by_cases z1 : ‖z‖ ≤ 1
  · exact h5 (key z ⟨0, hz⟩ z1)
  · have := key z⁻¹ ⟨0, inv_mem hz⟩ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 z1).le)
    rw [map_inv₀, inv_inj] at this
    exact h5 this

end ArtinSoluble.L.Blk.Tilt
