import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SuccessiveApproximation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter NormedSpace Polynomial
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime] (T : Subgroup (padicInertiaSubgroup p))
def cyclotomicCongruenceSubgroup (m : ℕ) : Subgroup T :=
  ((PadicInt.toZModPow m).toMonoidHom.comp ((Units.coeHom _).comp ((inertiaCyclotomicChar p).comp T.subtype))).ker
def cyclotomicLayer₂ (m : ℕ) : Subfield ℂ_[p] := FixedPoints.subfield (cyclotomicCongruenceSubgroup T m) ℂ_[p]
variable {T}
theorem mem_cyclotomicCongruenceSubgroup_iff {m : ℕ} {s : T} : s ∈ cyclotomicCongruenceSubgroup T m ↔ (p : ℤ_[p]) ^ m ∣ (cH s : ℤ_[p]) - 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_one]
  rfl
theorem mem_cyclotomicLayer_iff {m : ℕ} {x : ℂ_[p]} : x ∈ cyclotomicLayer₂ T m ↔ ∀ s ∈ cyclotomicCongruenceSubgroup T m, galoisExtendCompletion s.1.1 x = x :=
  ⟨fun h s hs => h ⟨s, hs⟩, fun h s => h s.1 s.2⟩
theorem mem_cyclotomicLayer_iff_mem_level {m : ℕ} {x : ℂ_[p]} : x ∈ cyclotomicLayer₂ T m ↔ x ∈ CyclotomicLevelInvariants T m := by
  simp only [mem_cyclotomicLayer_iff, mem_cyclotomicCongruenceSubgroup_iff]; rfl
theorem cyclotomicLayer_mono₂ {m l : ℕ} (h : m ≤ l) : cyclotomicLayer₂ T m ≤ cyclotomicLayer₂ T l := fun _ hx =>
  mem_cyclotomicLayer_iff.2 fun s hs => mem_cyclotomicLayer_iff.1 hx s (mem_cyclotomicCongruenceSubgroup_iff.2 ((pow_dvd_pow _ h).trans (mem_cyclotomicCongruenceSubgroup_iff.1 hs)))
theorem galois_mem_cyclotomicLayer {m : ℕ} {x : ℂ_[p]} (h : x ∈ cyclotomicLayer₂ T m) (t : T) : galoisExtendCompletion t.1.1 x ∈ cyclotomicLayer₂ T m := mem_cyclotomicLayer_iff.2 fun s hs => by
  have := mem_cyclotomicLayer_iff.1 h (t⁻¹ * s * t) ((MonoidHom.normal_ker _).conj_mem' s hs t)
  have mul : ∀ (a b : T) y, galoisExtendCompletion (a * b).1.1 y = galoisExtendCompletion a.1.1 (galoisExtendCompletion b.1.1 y) := fun a b y => instMulSemiringActionAbsGaloisPadicComplex.mul_smul a.1.1 b.1.1 y
  rw [← mul, show s * t = t * (t⁻¹ * s * t) by group, mul, this]
theorem norm_galoisExtendCompletion_apply (s : T) (x : ℂ_[p]) : ‖galoisExtendCompletion s.1.1 x‖ = ‖x‖ := galoisExtendCompletion_norm s.1.1 x
theorem galois_rootOfUnity_eq_pow {s : T} {c j : ℕ} (hg : PadicInt.toZModPow j (cH s : ℤ_[p]) = c) {μ : ℂ_[p]} (h : μ ^ p ^ j = 1) : galoisExtendCompletion s.1.1 μ = μ ^ c := by
  refine (inertiaCyclotomicChar_cyc j μ h s.1).trans ?_
  rw [hg, ZMod.val_natCast, ← pow_eq_pow_mod _ h]
theorem rootOfUnity_mem_cyclotomicLayer {j : ℕ} {μ : ℂ_[p]} (h : μ ^ p ^ j = 1) : μ ∈ cyclotomicLayer₂ T j := mem_cyclotomicLayer_iff.2 fun s hs =>
  (galois_rootOfUnity_eq_pow (c := 1) (by rw [Nat.cast_one]; exact hs) h).trans (pow_one _)
theorem l1c_restoreUnknown {j : ℕ} {μ : ℂ_[p]} (h : IsPrimitiveRoot μ (p ^ (j + 1))) {s : T} (hs : galoisExtendCompletion s.1.1 (μ - 1) = μ - 1) : s ∈ cyclotomicCongruenceSubgroup T (j + 1) := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [map_sub, map_one, sub_left_inj] at hs
  have e := h.pow_inj (ZMod.val_lt _) (Nat.one_lt_pow (by omega) hp.out.one_lt) (((inertiaCyclotomicChar_cyc _ μ h.pow_eq_one s.1).symm.trans hs).trans (pow_one _).symm)
  show PadicInt.toZModPow (j + 1) (cH s : ℤ_[p]) = 1
  rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (j + 1) _), e, Nat.cast_one]
theorem orbit_rootOfUnity_sub_one_ncard_le {m d : ℕ} {μ : ℂ_[p]} (h : μ ^ p ^ (d + m) = 1) :
    (MulAction.orbit (cyclotomicCongruenceSubgroup T m) (μ - 1)).Finite ∧ (MulAction.orbit (cyclotomicCongruenceSubgroup T m) (μ - 1)).ncard ≤ p ^ d := by
  classical
  have : MulAction.orbit (cyclotomicCongruenceSubgroup T m) (μ - 1) ⊆ ((nthRoots (p ^ d) (μ ^ p ^ d)).toFinset.image (· - 1) : Finset _) := by
    rintro _ ⟨s, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨galoisExtendCompletion s.1.1.1 μ, ?_, show _ = galoisExtendCompletion s.1.1.1 (μ - 1) by simp [map_sub]⟩)
    rw [Multiset.mem_toFinset, mem_nthRoots (pow_pos hp.out.pos _), ← map_pow]
    exact rootOfUnity_mem_cyclotomicLayer (T := T) (by rw [← pow_mul, ← pow_add, h]) s
  refine ⟨(Finset.finite_toSet _).subset this, (Set.ncard_le_ncard this).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))
theorem exists_isPrimitiveRoot_prime_pow₄ (k : ℕ) : ∃ μ : ℂ_[p], IsPrimitiveRoot μ (p ^ k) := by
  obtain ⟨a, ha⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ k)
  exact ⟨_, ha.map_of_injective (f := algebraMap _ ℂ_[p]) (RingHom.injective _)⟩
theorem exists_norm_pow_eq_zpow_of_mem_cyclotomicLayer (hT : Tm T) {m : ℕ} {x : ℂ_[p]} (h : x ∈ cyclotomicLayer₂ T (m + 1)) (h0 : x ≠ 0) :
    ∃ (r e : ℕ) (n : ℤ), 0 < r ∧ r ≤ p ^ m ∧ ¬ p ∣ e ∧ ‖x‖ ^ (r * e) = (p : ℝ) ^ n := by
  obtain ⟨μ, hμ⟩ := exists_isPrimitiveRoot_prime_pow₄ (p := p) (m + 1)
  obtain ⟨f, c⟩ := orbit_rootOfUnity_sub_one_ncard_le (T := T) hμ.pow_eq_one
  have d := Subgroup.index_dvd_of_le (show MulAction.stabilizer (cyclotomicCongruenceSubgroup T 1) (μ - 1) ≤ MulAction.stabilizer _ x from
    fun s hs => mem_cyclotomicLayer_iff.1 h _ (l1c_restoreUnknown hμ hs))
  rw [MulAction.index_stabilizer _ (μ - 1)] at d
  have c0 := (Set.ncard_pos f).2 (MulAction.nonempty_orbit _)
  have r0 := Nat.pos_of_dvd_of_pos d c0
  obtain ⟨y, hy, hn⟩ := exists_fixed_norm_eq_pow_index (G := cyclotomicCongruenceSubgroup T 1) (fun s => norm_galoisExtendCompletion_apply s.1) x r0.ne'
  have d' := Subgroup.index_dvd_of_le (show T ≤ MulAction.stabilizer _ y from
    fun s hs => hy ⟨⟨s, hs⟩, mem_cyclotomicCongruenceSubgroup_iff.2 (by simpa using hT.2.2.2 _)⟩)
  have e : ¬ p ∣ (MulAction.stabilizer (padicInertiaSubgroup p) y).index := fun h' => hT.2.2.1 (h'.trans d')
  obtain ⟨z, hz, hn'⟩ := exists_fixed_norm_eq_pow_index (G := padicInertiaSubgroup p) (fun s => norm_padicAbsGalois_smul s.1) y (fun h' => e (h' ▸ dvd_zero _))
  rw [hn, ← pow_mul] at hn'
  obtain ⟨n, hn⟩ := exists_norm_eq_zpow_of_inertia_fixed z (by rw [← norm_ne_zero_iff, hn']; exact pow_ne_zero _ (norm_ne_zero_iff.2 h0)) hz
  exact ⟨_, _, n, r0, (Nat.le_of_dvd c0 d).trans c, e, hn'.symm.trans hn⟩
theorem norm_ne_norm_primitiveRoot_sub_one_pow (hT : Tm T) {m d i : ℕ} {μ x : ℂ_[p]} (hμ : IsPrimitiveRoot μ (p ^ (d + m + 1))) (h : x ∈ cyclotomicLayer₂ T (m + 1)) (i0 : 0 < i) (hi : i < p ^ d) :
    ‖x‖ ≠ ‖μ - 1‖ ^ i := fun e => by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (0 : ℝ) < p := by positivity
  rw [norm_primitiveRoot_sub_one₂ hμ] at e
  obtain ⟨r, f, n, r0, r1, hf, hn⟩ := exists_norm_pow_eq_zpow_of_mem_cyclotomicLayer hT h (by rw [← norm_ne_zero_iff, e]; positivity)
  rw [e, ← pow_mul, ← Real.rpow_mul_natCast p0.le, ← Real.rpow_intCast, Real.rpow_right_inj p0 p1.ne'] at hn
  have : ((i * r * f : ℕ) : ℝ) = (p : ℝ) ^ (d + m) * ((p - 1) * -n) := by
    have := (sub_pos.2 p1).ne'
    rw [← hn]; push_cast; field_simp
  have : ((p ^ (d + m) : ℕ) : ℤ) ∣ (i * r * f : ℕ) := ⟨(p - 1) * -n, by exact_mod_cast this⟩
  have := Nat.le_of_dvd (by positivity) ((Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hf)).dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 this))
  rw [pow_add] at this
  exact absurd (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hi r1 i0.le (r0.trans_le r1)) (not_lt.2 this)
theorem exists_orthogonal_expansion_primitiveRoot (hT : Tm T) {m d : ℕ} {μ x : ℂ_[p]} (hμ : IsPrimitiveRoot μ (p ^ (d + m + 1))) (h : x ∈ cyclotomicLayer₂ T (d + m + 1)) :
    ∃ (S : Finset ℕ) (a : ℕ → ℂ_[p]), x = ∑ i ∈ S, a i * (μ - 1) ^ i ∧ ∀ i ∈ S, a i ∈ cyclotomicLayer₂ T (m + 1) ∧ i < p ^ d ∧ ‖a i * (μ - 1) ^ i‖ ≤ ‖x‖ := by
  obtain ⟨f, c⟩ := orbit_rootOfUnity_sub_one_ncard_le (T := T) (m := m + 1) hμ.pow_eq_one
  obtain ⟨P, h1, rfl, h3⟩ := exists_invariant_polynomial_eval_eq (μ - 1) x f fun s hs => mem_cyclotomicLayer_iff.1 h _ (l1c_restoreUnknown hμ hs)
  have lt : ∀ i ∈ P.support, i < p ^ d := fun i hi => by
    have := (le_degree_of_mem_supp i hi).trans_lt h1
    exact lt_of_lt_of_le (by exact_mod_cast this) c
  have π0 : 0 < ‖μ - 1‖ := by rw [norm_primitiveRoot_sub_one₂ hμ]; exact Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _
  have ne : ∀ i ∈ P.support, ∀ j ∈ P.support, i < j → ‖P.coeff i * (μ - 1) ^ i‖ ≠ ‖P.coeff j * (μ - 1) ^ j‖ := fun i hi j hj hij e => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    have := lt _ hj
    refine norm_ne_norm_primitiveRoot_sub_one_pow hT hμ (div_mem (fun s => h3 s i) (fun s => h3 s (i + k))) (by omega) (show k < _ by omega) ?_
    have := norm_pos_iff.2 (mem_support_iff.1 hj)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_add] at e
    rw [norm_div]
    field_simp at e ⊢
    exact e
  refine ⟨P.support, P.coeff, eval_eq_sum, fun i hi => ⟨fun s => h3 s i, lt i hi, ?_⟩⟩
  rw [eval_eq_sum, Polynomial.sum, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, hi⟩ fun i hi j hj hij =>
    (lt_or_gt_of_ne hij).elim (ne i hi j hj) fun h => (ne j hj i hi h).symm]
  exact Finset.le_sup' (fun i => ‖P.coeff i * (μ - 1) ^ i‖) hi
theorem exists_mem_cyclotomicLayer_norm_sub_lt (hT : Tm T) {f : ℂ_[p]} (hf : f ∈ Lw T) {ε : ℝ} (hε : 0 < ε) : ∃ l, ∃ y ∈ cyclotomicLayer₂ T l, ‖f - y‖ < ε := by
  obtain ⟨y, hy, hn⟩ := ProPGrothendieck.SenTheoryCharts.exists_algebraic_approx_fixed_by_stabilizer f ε hε
  have : CompactSpace T := isCompact_iff_compactSpace.1 (T.isClosed_of_isOpen hT.2.1).isCompact
  have hc : IsClosed {s : T | s.1.1 y = y}ᶜ :=
    ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) y).preimage (continuous_subtype_val.comp continuous_subtype_val)).isClosed_compl
  have hi := (hc.isCompact.image ((inertiaCyclotomicChar_cont (p := p)).comp continuous_subtype_val)).isClosed.isOpen_compl
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hi 1 (by
    rintro ⟨s, hs, e⟩
    exact hs (hy _ (hf s (Units.ext e))))
  obtain ⟨l, hl⟩ := PadicInt.exists_pow_neg_lt p r0
  refine ⟨l, y, mem_cyclotomicLayer_iff.2 fun s hs => ?_, hn⟩
  by_contra h
  refine hr (a := (cH s : ℤ_[p])) ?_ ⟨s, fun e => h ((padicAbsGalois_smul_coe s.1.1 y).trans (congrArg _ e)), rfl⟩
  rw [mem_ball_iff_norm]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (Ideal.mem_span_singleton.2 (mem_cyclotomicCongruenceSubgroup_iff.1 hs))).trans_lt hl
end ProPGrothendieck.SurfaceGroupOuterActions.C
