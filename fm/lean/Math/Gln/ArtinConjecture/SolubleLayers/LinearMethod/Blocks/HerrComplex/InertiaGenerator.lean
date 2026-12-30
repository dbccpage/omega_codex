import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.FundamentalAnnulus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.TwistedAction
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.HerrComplex
open Tate Ann FrobeniusEquationRadii
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {I J I' J' E : Ivl} {R S n : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]
  [NormedCommRing S] [Algebra (Unr p) S] [hS : Coef p S] [Fintype n] [DecidableEq n] {ρ : ContinuousWeilRep K R n} {Φ v w : weil K} {γ : inertia K}

structure Gen (γ : inertia K) : Prop where
  inf : ¬IsOfFinOrder (cyc γ.1)
  ind : ∀ {P : inertia K → Prop}, IsClosed {g | P g} → (∀ (k : ℕ) (g : inertia K), cyc g.1 = cyc (γ ^ k).1 → P g) → ∀ g, P g

def cy : inertia K →* ℤ_[p] := (Units.coeHom _).comp (cyc.comp (inertia K).subtype)
theorem inertiaCyclotomic_eq_iff {g h : inertia K} : cy g = cy h ↔ cyc g.1 = cyc h.1 := Units.val_inj
theorem continuous_inertiaCyclotomic : Continuous (cy (K := K)) := Units.continuous_val.comp (Tate.continuous_cyc.comp continuous_subtype_val)
def cyclotomicCharModPow (m : ℕ) : inertia K →* (ZMod (p ^ m))ˣ := ((PadicInt.toZModPow m).toMonoidHom.comp cy).toHomUnits

theorem cyclotomicCharModPow_eq₂ {m : ℕ} {g h : inertia K} : cyclotomicCharModPow m g = cyclotomicCharModPow m h ↔ ‖cy g - cy h‖ ≤ (p : ℝ) ^ (-m : ℤ) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, Units.ext_iff]; rfl

variable (K) in
theorem exists_gen [FiniteDimensional ℚ_[p] K] (p2 : p ≠ 2) : ∃ γ : inertia K, Gen γ := by
  have p0 := Tilt.p_pos (p := p); have p1 := Tilt.one_lt_p (p := p)
  let G (m : ℕ) : Set (inertia K) := cyclotomicCharModPow m ⁻¹' {u | ∀ g : inertia K, ∃ k : ℕ, cyclotomicCharModPow m g = u ^ k}
  have cl (m : ℕ) : IsClosed (G m) := by
    have : IsLocallyConstant (cyclotomicCharModPow (K := K) m) := (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
      (Metric.continuous_iff'.1 continuous_inertiaCyclotomic g _ (zpow_pos p0 (-m))).mono fun _ h => cyclotomicCharModPow_eq₂.2 (by rw [← dist_eq_norm]; exact h.le)
    exact ⟨this {u | ∀ g : inertia K, ∃ k : ℕ, cyclotomicCharModPow m g = u ^ k}ᶜ⟩
  obtain ⟨γ, h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed G
    (fun m γ h g => (h g).imp fun k e => by rw [← map_pow, cyclotomicCharModPow_eq₂] at e ⊢; exact e.trans (zpow_le_zpow_right₀ p1.le (by omega)))
    (fun m => by
      have := ZMod.isCyclic_units_of_prime_pow p hp.out p2 m
      obtain ⟨⟨_, γ, rfl⟩, h⟩ := IsCyclic.exists_monoid_generator (α := (cyclotomicCharModPow (K := K) m).range)
      exact ⟨γ, fun g => (h ⟨_, g, rfl⟩).imp fun _ e => congrArg Subtype.val e.symm⟩) (cl 0).isCompact cl
  have ind {P : inertia K → Prop} (c : IsClosed {g | P g}) (k : ∀ (k : ℕ) (g : inertia K), cyc g.1 = cyc (γ ^ k).1 → P g) (g) : P g := by
    obtain ⟨t, t1, t2⟩ : cy g ∈ cy '' closure (Set.range fun k : ℕ => γ ^ k) := continuous_inertiaCyclotomic.isClosedMap.closure_image_subset _ <|
      Metric.mem_closure_iff.2 fun ε e0 => by
        obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p e0
        obtain ⟨k, e⟩ := Set.mem_iInter.1 h m g
        rw [← map_pow, cyclotomicCharModPow_eq₂, ← dist_eq_norm] at e
        exact ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, e.trans_lt hm⟩
    simpa using closure_minimal (s := Set.range fun k : ℕ => γ ^ k) (t := (· * (t⁻¹ * g)) ⁻¹' {g | P g}) (Set.range_subset_iff.2 fun i => k i _ (by simp [inertiaCyclotomic_eq_iff.1 t2])) (c.preimage (continuous_mul_const _)) t1
  refine ⟨γ, fun fo => ?_, ind⟩
  obtain ⟨m, m0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 fo
  have all := ind (P := fun g => cy g ^ m = 1) (isClosed_eq (continuous_inertiaCyclotomic.pow m) continuous_const) fun k g h => by
    rw [inertiaCyclotomic_eq_iff.2 h, map_pow, pow_right_comm, show cy γ ^ m = 1 from congrArg Units.val e, one_pow]
  obtain ⟨w, hw⟩ := recip_surjective (K := K) (.mk0 (algebraMap ℚ_[p] K (p + 1 : ℕ)) ((map_ne_zero _).2 (NeZero.ne _)))
  have a := algNorm_recip w
  rw [hw, Units.val_mk0, Algebra.norm_algebraMap] at a
  have d : deg w.1 = 0 := by
    have := congrArg norm a
    rw [norm_pow, Padic.norm_natCast_eq_one_iff.2 (by simp), one_pow, norm_mul, PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_units, one_mul,
      Padic.norm_p_zpow, eq_comm, zpow_eq_one_iff_right₀ p0.le p1.ne'] at this
    omega
  rw [d, zpow_zero, mul_one] at a
  have b : ((cyc w.1 : ℤ_[p]) : ℚ_[p]) ^ m = 1 := congrArg Subtype.val (all ⟨w.1, w.2, d⟩)
  rw [← a, ← pow_mul] at b
  exact (Nat.one_lt_pow (mul_pos (Module.finrank_pos (R := ℚ_[p]) (M := K)) m0).ne' (Nat.succ_lt_succ hp.out.pos)).ne' (by exact_mod_cast b)

theorem inertiaTwist_congr {x} (h : x ∈ D J ρ) {a b : inertia K} (e : cyc a.1 = cyc b.1) : twI J ρ a x = twI J ρ b x := by
  rw [← mul_inv_cancel_left a b, inertiaTwist_mul, h (a⁻¹ * b) (by simp [e])]

theorem exists_extend {ι X Y Z : Type} [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace Z] (f : ι → X) (s : ι → Y)
    (u : ∀ ε > 0, ∃ δ > 0, ∀ i j, dist (f i) (f j) < δ → dist (s i) (s j) < ε) {g : Z → X} (hg : Continuous g) (m : ∀ z, g z ∈ closure (Set.range f)) :
    ∃ c : Z → Y, Continuous c ∧ ∀ i z, g z = f i → c z = s i := by
  let e (i) : closure (Set.range f) := ⟨f i, subset_closure ⟨i, rfl⟩⟩
  let _ : PseudoMetricSpace ι := .induced e inferInstance
  have a : IsUniformInducing e := ⟨rfl⟩
  have b : DenseRange e := Metric.denseRange_iff.2 fun x => (Metric.mem_closure_range_iff (e := f)).1 x.2
  have c : UniformContinuous s := Metric.uniformContinuous_iff.2 u
  exact ⟨_, (uniformContinuous_uniformly_extend a b c).continuous.comp (hg.subtype_mk m), fun i z h =>
    (congrArg _ (Subtype.ext h)).trans (uniformly_extend_of_ind a b c i)⟩

variable (J ρ) in
def CyclotomicQuotientCocycles : Submodule R (inertia K → n → Ann p R J) := InertiaCocycles J ρ ⊓ .pi {g | cyc g.1 = 1} fun _ => ⊥

theorem CyclotomicQuotientCocycles.zero {c} (h : c ∈ CyclotomicQuotientCocycles J ρ) (g : inertia K) (e : cyc g.1 = 1) : c g = 0 := h.2 g e

theorem CyclotomicQuotientCocycles.congr {c} (h : c ∈ CyclotomicQuotientCocycles J ρ) {a b : inertia K} (e : cyc a.1 = cyc b.1) : c a = c b := by
  rw [← mul_inv_cancel_left a b, h.1.2, zero h (a⁻¹ * b) (by simp [e]), map_zero, add_zero]

theorem CyclotomicQuotientCocycles.mem {c} (h : c ∈ CyclotomicQuotientCocycles J ρ) (a) : c a ∈ D J ρ := fun g e => by
  simpa only [h.1.2, zero h g e, zero_add] using congr h (a := g * a) (b := a) (by simp [e])

theorem Gen.ext (G : Gen γ) {c d} (hc : c ∈ InertiaCocycles J ρ) (hd : d ∈ InertiaCocycles J ρ) (k : ∀ g, cyc g.1 = 1 → c g = d g) (e : c γ = d γ) : c = d := by
  have h : c - d ∈ CyclotomicQuotientCocycles J ρ := ⟨sub_mem hc hd, fun g e => sub_eq_zero.2 (k g e)⟩
  have e : (c - d) γ = 0 := sub_eq_zero.2 e
  rw [← sub_eq_zero]
  generalize c - d = z at h e
  refine funext (G.ind (isClosed_eq h.1.1 continuous_const) fun i g q => (CyclotomicQuotientCocycles.congr h q).trans ?_)
  clear q
  induction i with
  | zero => exact CyclotomicQuotientCocycles.zero h _ (by simp)
  | succ i ih => rw [pow_succ, h.1.2, e, map_zero, add_zero, ih]

theorem Gen.exists_cocycle (G : Gen γ) {x} (hx : x ∈ D J ρ) : ∃ c ∈ CyclotomicQuotientCocycles J ρ, c γ = x := by
  obtain ⟨N, N0, hN⟩ := exists_norm_inertiaTwist_le ρ
  obtain ⟨s, hs⟩ : ∃ s : ℕ → n → Ann p R J, ∀ k, s k = ∑ i ∈ Finset.range k, twI J ρ (γ ^ i) x := ⟨_, fun _ => rfl⟩
  have add (k l) : s (k + l) = s k + twI J ρ (γ ^ k) (s l) := by simp only [hs, Finset.sum_range_add, pow_add, inertiaTwist_mul, map_sum]
  have small {ε : ℝ} (e0 : 0 < ε) : ∃ δ > 0, ∀ k, ‖cy (γ ^ k) - 1‖ ≤ δ → ‖s k‖ ≤ N * ε := by
    have c : IsClosed (cy '' {g | ε ≤ ‖twI J ρ g x - x‖}) := continuous_inertiaCyclotomic.isClosedMap _ (isClosed_le continuous_const (Tate.inertiaCoboundary_mem_cocycles ρ x).1.norm)
    obtain ⟨d, d0, hd⟩ := Metric.isOpen_iff.1 c.1 1 fun ⟨g, a, b⟩ => e0.not_ge (by simpa [hx g (Units.ext b)] using a)
    obtain ⟨m, m1, m2⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (Tilt.prime_inv_pos (p := p)).le Tilt.prime_inv_lt_one).eventually (gt_mem_nhds d0)).and
      (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hR.norm_p).norm.mul_const ‖x‖).eventually (ge_mem_nhds (a := ε) (by simpa)))).exists
    obtain ⟨o, o0, ho⟩ : ∃ o > 0, ∀ k, o ∣ k ↔ ‖cy (γ ^ k) - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := ⟨_, orderOf_pos (cyclotomicCharModPow m γ), fun k => by
      rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, ← map_one (cyclotomicCharModPow (K := K) m), cyclotomicCharModPow_eq₂, map_one]⟩
    have u0 : 0 < ‖cy (γ ^ o) - 1‖ := norm_sub_pos_iff.2 fun e => G.inf (isOfFinOrder_iff_pow_eq_one.2 ⟨o, o0, (map_pow cyc γ.1 o).symm.trans (Units.ext e)⟩)
    have q0 := zpow_pos (Tilt.p_pos (p := p)) (-m)
    refine ⟨_, mul_pos u0 q0, fun k hk => ?_⟩
    obtain ⟨l, rfl⟩ := (ho k).2 (hk.trans (mul_le_of_le_one_left q0.le (PadicInt.norm_le_one _)))
    rw [pow_mul, (cy (K := K)).map_pow _ l, ← mul_geom_sum, norm_mul, mul_le_mul_iff_right₀ u0] at hk
    have near (l : ℕ) : ‖s (o * l) - l • s o‖ ≤ N * ε := by
      induction l with
      | zero => simp [hs 0]; positivity
      | succ l ih =>
        rw [mul_add_one, add, succ_nsmul, add_sub_add_comm]
        refine norm_add_le_of_le_of_le₃ ih ?_
        rw [hs, map_sum, ← Finset.sum_sub_distrib]
        refine norm_sum_le_of_forall_le₄ fun i => ?_
        grw [← inertiaTwist_mul, pow_mul_comm, inertiaTwist_mul, ← map_sub, hN]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge fun h => hd (mem_ball_iff_norm.2 (((ho _).1 ⟨l, rfl⟩).trans_lt (by simpa using m1))) ⟨_, h, rfl⟩) N0.le
    refine ueq (norm_add_le_of_le_of_le₃ (near l) ?_) (sub_add_cancel ..)
    obtain ⟨j, rfl⟩ : p ^ m ∣ l := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_pow, ← PadicInt.norm_int_le_pow_iff_dvd]
      exact ueq (usub hk (norm_sum_le_of_forall_le₄ (s := .range l) fun i => (pow_sub_one_le (PadicInt.norm_le_one _) i).trans ((ho o).1 dvd_rfl))) (by simp)
    grw [mul_nsmul, IsUltrametricDist.norm_nsmul_le _ j, ← Nat.cast_smul_eq_nsmul R, norm_smul_le, hs, norm_sum_le_of_forall_le₄ fun i => hN J (γ ^ i) x, mul_left_comm, Nat.cast_pow, m2]
  obtain ⟨c, c1, c2⟩ := exists_extend (fun k : ℕ => cy (γ ^ k)) s (fun ε e0 => by
    obtain ⟨e, e0, he⟩ := exists_pos_mul_lt e0 (N * N)
    obtain ⟨δ, d0, h⟩ := small e0
    have k {i j : ℕ} (le : j ≤ i) (d : dist (cy (γ ^ i)) (cy (γ ^ j)) < δ) : dist (s i) (s j) < ε := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
      rw [dist_eq_norm, pow_add, map_mul, ← mul_sub_one, norm_mul, show ‖cy (γ ^ j)‖ = 1 from PadicInt.norm_units _, one_mul] at d
      grw [dist_eq_norm, add, add_sub_cancel_left, hN, h k d.le, ← mul_assoc]; exact he
    exact ⟨δ, d0, fun i j => (le_total j i).elim k fun l => by rw [dist_comm, dist_comm (s i)]; exact k l⟩)
    continuous_inertiaCyclotomic (G.ind (isClosed_closure.preimage continuous_inertiaCyclotomic) fun k g e => subset_closure ⟨k, inertiaCyclotomic_eq_iff.2 e.symm⟩)
  simp only [inertiaCyclotomic_eq_iff] at c2
  refine ⟨c, ⟨⟨c1, fun a b => ?_⟩, fun g (e : _ = _) => (c2 0 g (by simpa)).trans (by simp [hs])⟩, (c2 1 γ (by simp)).trans (by simp [hs, inertiaTwist_one])⟩
  revert a
  refine G.ind (isClosed_eq (c1.comp (continuous_mul_const b)) (c1.add (continuous_inertiaTwist ρ continuous_id continuous_const))) fun k a ha => ?_
  revert b
  refine G.ind (isClosed_eq (c1.comp (continuous_const_mul a)) (continuous_const.add (continuous_inertiaTwist ρ continuous_const c1))) fun l b hb => ?_
  rw [c2 k a ha, c2 l b hb, c2 (k + l) _ (by simp [ha, hb, pow_add]), add, inertiaTwist_congr (hs l ▸ sum_mem fun _ _ => inertiaTwist_mem_invariants ρ _ hx) ha]

end ArtinSoluble.L.Blk.HerrComplex
