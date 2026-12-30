import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PrincipalIdeals
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.FiniteOrbitCyclicClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicReduction.IrreducibleReduction

namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology
theorem exists_primary_part_tendsto_pow_one {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {l : ℕ} (hl : l.Prime) (c : Q) :
    ∃ h : Q, Tendsto (fun k => h ^ l ^ k) atTop (𝓝 1) ∧ ∀ S, IsClosed S → (∀ N, ¬ l ∣ N → c ^ N ∈ S) → h ∈ S := by
  obtain ⟨h, e⟩ := exists_clusterPt_of_compactSpace (map (fun k : ℕ => c ^ ordCompl[l] k.factorial) atTop)
  replace e : MapClusterPt h atTop _ := e
  refine ⟨h, MarkedSurfaceGroups.tendsto_pow_pow_iff_forall_openNormal.2 fun V => ?_, fun S o m => o.mem_of_mapClusterPt e (.of_forall fun k => m _ (Nat.not_dvd_ordCompl hl k.factorial_ne_zero))⟩
  have := Subgroup.quotient_finite_of_isOpen _ V.isOpen
  obtain ⟨k, a, b⟩ := ((e.frequently (p := fun y => h⁻¹ * y ∈ V.toSubgroup) ((V.isOpen.preimage (continuous_const_mul h⁻¹)).mem_nhds (by simp))).and_eventually
    (eventually_ge_atTop V.toSubgroup.index)).exists
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero V.toSubgroup.index_ne_zero_of_finite) b
  refine ⟨k.factorial.factorization l, (QuotientGroup.eq_one_iff _).1 ?_⟩
  rw [QuotientGroup.mk_pow, QuotientGroup.eq.2 a, ← QuotientGroup.mk_pow, ← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self, QuotientGroup.eq_one_iff, ht, pow_mul]
  exact pow_mem (V.toSubgroup.pow_index_mem c) t
variable {p l : ℕ} [hp : Fact p.Prime] {σ γ : padicAbsGaloisGroup p}
theorem mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity : σ ∈ padicInertiaSubgroup p ↔ ∀ (a : Qb p) m, ¬ p ∣ m → a ^ m = 1 → σ a = a := by
  refine ⟨fun h a m n e => padicInertiaSubgroup_fix_K0 ⟨σ, h⟩ a (IntermediateField.subset_adjoin _ _ ⟨m, Nat.pos_of_ne_zero (by rintro rfl; simp at n), n, e⟩), fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x m => ?_⟩
  induction m using IntermediateField.adjoin_induction with
  | mem x o => exact let ⟨m, _, n, e⟩ := o; h x m n e
  | algebraMap c => exact σ.commutes c
  | add _ _ _ _ a b => rw [map_add, a, b]
  | inv _ _ a => rw [map_inv₀, a]
  | mul _ _ _ _ a b => rw [map_mul, a, b]
theorem commutator_mem_padicInertiaSubgroup (σ τ : padicAbsGaloisGroup p) : σ * τ * σ⁻¹ * τ⁻¹ ∈ padicInertiaSubgroup p := mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity.2 fun a m n e => by
  have pw : ∀ (ρ : padicAbsGaloisGroup p) b, b ^ m = 1 → ∃ i, b ^ i = ρ b := fun ρ b e =>
    have : NeZero (orderOf b) := ⟨(isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero (by rintro rfl; simp at n), e⟩).orderOf_pos.ne'⟩
    ((IsPrimitiveRoot.orderOf b).eq_pow_of_pow_eq_one (by rw [← map_pow, pow_orderOf_eq_one, map_one])).imp fun _ h => h.2
  obtain ⟨b, rfl⟩ := (τ * σ).surjective a
  rw [← map_pow, map_eq_one_iff _ (τ * σ).injective] at e
  obtain ⟨i, hi⟩ := pw σ b e
  obtain ⟨j, hj⟩ := pw τ b e
  rw [← AlgEquiv.mul_apply, show σ * τ * σ⁻¹ * τ⁻¹ * (τ * σ) = σ * τ by group, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hi, ← hj, map_pow, map_pow, ← hi, ← hj, pow_right_comm]
theorem exists_rootOfUnity_apply_root_eq_mul {x y : Qb p} {m : ℕ} (m0 : m ≠ 0) (x0 : x ≠ 0) (f : σ x = x) (e : y ^ m = x) : y ≠ 0 ∧ ∃ ω, ω ^ m = 1 ∧ σ y = ω * y :=
  have y0 : y ≠ 0 := by rintro rfl; exact x0 (by rw [← e, zero_pow m0])
  ⟨y0, σ y / y, by rw [div_pow, ← map_pow, e, f, div_self x0], (div_mul_cancel₀ _ y0).symm⟩
theorem exists_prime_pow_root_not_fixed {x y : Qb p} {m : ℕ} (n : ¬ p ∣ m) (x0 : x ≠ 0) (f : σ x = x) (e : y ^ m = x) (h : σ y ≠ y) : ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ ∃ k z, z ^ l ^ k = x ∧ σ z ≠ z := by
  have m0 : m ≠ 0 := by rintro rfl; simp at n
  obtain ⟨y0, ω, a, b⟩ := exists_rootOfUnity_apply_root_eq_mul m0 x0 f e
  obtain ⟨l, hl, d⟩ := Nat.exists_prime_and_dvd (n := orderOf ω) fun o => h (by rw [b, orderOf_eq_one_iff.1 o, one_mul])
  refine ⟨l, hl, fun o => n (o ▸ d.trans (orderOf_dvd_of_pow_eq_one a)), _, y ^ ordCompl[l] m, by rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self, e], fun o => ?_⟩
  rw [map_pow, b, mul_pow, mul_eq_right₀ (pow_ne_zero _ y0)] at o
  exact Nat.not_dvd_ordCompl hl m0 (d.trans (orderOf_dvd_of_pow_eq_one o))
theorem prime_cast_padicAlgClosure_ne_zero : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
variable (hl : l.Prime) (ne : l ≠ p)
include hl ne
theorem not_prime_dvd_other_prime_pow (k : ℕ) : ¬ p ∣ l ^ k := fun d => ne ((Nat.prime_dvd_prime_iff_eq hp.out hl).1 (hp.out.dvd_of_dvd_pow d)).symm
theorem exists_root_prime_apply_eq_primitiveRoot_mul (m : σ ∈ padicInertiaSubgroup p) (h : ∃ k, ∃ z : Qb p, z ^ l ^ k = p ∧ σ z ≠ z) (j : ℕ) :
    ∃ k, ∃ z ω : Qb p, z ^ l ^ k = p ∧ σ z = ω * z ∧ ∃ i > j, IsPrimitiveRoot ω (l ^ i) ∧ ∀ N, (σ ^ N) z = z → l ^ i ∣ N := by
  obtain ⟨k, z, e, h⟩ := h
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (pow_pos hl.pos j)
  rw [← pow_mul, ← pow_add] at e
  obtain ⟨y0, ω, a, b⟩ := exists_rootOfUnity_apply_root_eq_mul (pow_ne_zero _ hl.ne_zero) prime_cast_padicAlgClosure_ne_zero (map_natCast σ p) e
  obtain ⟨i, -, o⟩ := (Nat.dvd_prime_pow hl).1 (orderOf_dvd_of_pow_eq_one a)
  refine ⟨_, y, ω, e, b, i, not_le.1 fun u => h ?_, o ▸ IsPrimitiveRoot.orderOf ω, fun N u => ?_⟩
  · rw [map_pow, b, mul_pow, orderOf_dvd_iff_pow_eq_one.1 (o ▸ pow_dvd_pow l u), one_mul]
  have : ∀ N, (σ ^ N) y = ω ^ N * y := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity.1 m ω _ (not_prime_dvd_other_prime_pow hl ne _) a, b, pow_succ, mul_assoc]
  rw [this, mul_eq_right₀ y0] at u
  exact o ▸ orderOf_dvd_of_pow_eq_one u
theorem exists_prime_pow_root_not_fixed_by_commutator {ξ : Qb p} {j : ℕ} (x : ξ ^ l ^ j = 1) (g : γ ξ ≠ ξ) (m : σ ∈ padicInertiaSubgroup p) (h : ∃ k, ∃ z : Qb p, z ^ l ^ k = p ∧ σ z ≠ z) :
    ∃ k, ∃ z : Qb p, z ^ l ^ k = p ∧ (γ * σ * γ⁻¹ * σ⁻¹) z ≠ z := by
  obtain ⟨k, z, ω, e, b, i, u, r, -⟩ := exists_root_prime_apply_eq_primitiveRoot_mul hl ne m h j
  obtain ⟨z0, θ, a, c⟩ := exists_rootOfUnity_apply_root_eq_mul (pow_ne_zero _ hl.ne_zero) prime_cast_padicAlgClosure_ne_zero (map_natCast γ p) e
  refine ⟨k, (σ * γ) z, by rw [← map_pow, e, map_natCast], fun o => g ?_⟩
  rw [← AlgEquiv.mul_apply, show γ * σ * γ⁻¹ * σ⁻¹ * (σ * γ) = γ * σ by group, AlgEquiv.mul_apply, AlgEquiv.mul_apply, b, map_mul, c, map_mul, mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity.1 m θ _ (not_prime_dvd_other_prime_pow hl ne _) a, b, mul_left_comm θ,
    ← c, mul_left_inj' ((map_ne_zero γ).2 z0)] at o
  have : NeZero (l ^ i) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨t, -, rfl⟩ := r.eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one x).trans (pow_dvd_pow l u.le)))
  rw [map_pow, o]
theorem exists_tame_inertia_of_Sn {ξ : Qb p} {j : ℕ} (x : ξ ^ l ^ j = 1) (g : γ ξ ≠ ξ) (n : ℕ) : ∀ B, Birational₂.IsSubnormalUpToFiniteIndex n B → γ ∈ B → ∃ σ ∈ B, σ ∈ padicInertiaSubgroup p ∧ ∃ k, ∃ z : Qb p, z ^ l ^ k = p ∧ σ z ≠ z := by
  induction n with
  | zero =>
    rintro B rfl -
    obtain ⟨z, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) hl.pos
    by_contra! H
    obtain ⟨n, k⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ (AbsoluteGrothendieck.PadicGaloisTowers.Red.integralSpanReduction_holds p) z (by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (maxUnramified p), IntermediateField.mem_fixedField_iff]
      exact fun σ m => H σ trivial m 1 z (by rwa [pow_one])) (exists_rootOfUnity_apply_root_eq_mul hl.ne_zero prime_cast_padicAlgClosure_ne_zero (map_natCast γ p) e).1
    have := congrArg norm e
    rw [norm_pow, k, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one,
      zpow_right_inj₀ (Nat.cast_pos.2 hp.out.pos) (Nat.cast_ne_one.2 hp.out.ne_one)] at this
    exact hl.not_dvd_one (Int.natCast_dvd_natCast.1 (dvd_neg.1 (Dvd.intro_left _ this)))
  | succ n ih =>
    rintro B ⟨-, A, le, o, s⟩ m
    obtain ⟨σ, a, b, c⟩ := ih A s (le m)
    rcases o with o | o
    · obtain ⟨N, N0, -, d⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero o a
      obtain ⟨k, z, -, e, -, i, u, -, f⟩ := exists_root_prime_apply_eq_primitiveRoot_mul hl ne b c N
      exact ⟨_, d.1, pow_mem b N, k, z, e, fun w => (Nat.le_of_dvd N0 (f N w)).not_gt (u.trans (Nat.lt_pow_self hl.one_lt))⟩
    · refine ⟨_, ?_, commutator_mem_padicInertiaSubgroup γ σ, exists_prime_pow_root_not_fixed_by_commutator hl ne x g b c⟩
      rw [mul_assoc γ, mul_assoc γ]
      exact mul_mem m (o.conj_mem ⟨γ⁻¹, inv_mem (le m)⟩ (inv_mem m) ⟨σ, a⟩)
omit hl ne
theorem exists_tame_root_not_fixed_by_commutator {n : ℕ} {B : Subgroup (padicAbsGaloisGroup p)} (s : Birational₂.IsSubnormalUpToFiniteIndex n B) (m : γ ∈ B) (h : γ ∉ padicInertiaSubgroup p) : ∃ σ ∈ B, ∃ (m : ℕ) (y : Qb p), ¬ p ∣ m ∧ y ^ m = p ∧ (γ * σ * γ⁻¹ * σ⁻¹) y ≠ y := by
  rw [mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity] at h
  push Not at h
  obtain ⟨a, k, d, e, h⟩ := h
  obtain ⟨l, hl, ne, j, ξ, x, g⟩ := exists_prime_pow_root_not_fixed d one_ne_zero (map_one γ) e h
  obtain ⟨σ, a, b, c⟩ := exists_tame_inertia_of_Sn hl ne x g n B s m
  obtain ⟨k, z, c⟩ := exists_prime_pow_root_not_fixed_by_commutator hl ne x g b c
  exact ⟨σ, a, _, z, not_prime_dvd_other_prime_pow hl ne k, c⟩
theorem tameGroupProperty_of_kummerExponents (_ : KummerExponentsExist) (wi : WildInertiaAndTameGroup) : TM := by
  intro p _ p2 n Γ cl inj s1 s2 ex
  obtain ⟨g, mg, h1, h2, m, y, d, e, h⟩ : ∃ g ∈ Γ, g.1 ∈ padicInertiaSubgroup p ∧ g.2 ∈ padicInertiaSubgroup p ∧ ∃ (m : ℕ) (y : Qb p), ¬ p ∣ m ∧ y ^ m = p ∧ g.1 y ≠ y := by
    obtain ⟨g, mg, ex⟩ := ex
    have cm : ∀ t ∈ Γ, g * t * g⁻¹ * t⁻¹ ∈ Γ := fun t o => mul_mem (mul_mem (mul_mem mg o) (inv_mem mg)) (inv_mem o)
    by_cases h1 : g.1 ∈ padicInertiaSubgroup p
    swap
    · obtain ⟨_, ⟨t, o, rfl⟩, k⟩ := exists_tame_root_not_fixed_by_commutator s1 ⟨g, mg, rfl⟩ h1
      exact ⟨_, cm t o, commutator_mem_padicInertiaSubgroup _ _, commutator_mem_padicInertiaSubgroup _ _, k⟩
    by_cases h2 : g.2 ∈ padicInertiaSubgroup p
    · exact ⟨g, mg, h1, h2, ex⟩
    obtain ⟨_, ⟨t, o, rfl⟩, m, y, d, e, k⟩ := exists_tame_root_not_fixed_by_commutator s2 ⟨g, mg, rfl⟩ h2
    refine ⟨_, cm t o, commutator_mem_padicInertiaSubgroup _ _, commutator_mem_padicInertiaSubgroup _ _, ?_⟩
    by_contra! H
    have T := ((wi p p2 _).1.1 H).2
    have : Tendsto (fun k => (g * t * g⁻¹ * t⁻¹) ^ p ^ k) atTop (𝓝 1) := tendsto_nhds_of_unique_mapClusterPt fun x c =>
      have : x.1 = 1 := eq_of_nhds_neBot ((c.continuousAt_comp continuousAt_fst).clusterPt.mono T)
      Prod.ext this ((inj x (cl.mem_of_mapClusterPt c (.of_forall fun _ => pow_mem (cm t o) _))).1 this)
    exact k ((wi p p2 _).1.2 ⟨commutator_mem_padicInertiaSubgroup _ _, this.snd_nhds⟩ m y d e)
  obtain ⟨l, hl, ne, c⟩ := exists_prime_pow_root_not_fixed d prime_cast_padicAlgClosure_ne_zero (map_natCast g.1 p) e h
  obtain ⟨k, z, -, e, -, i, u, -, f⟩ := exists_root_prime_apply_eq_primitiveRoot_mul hl ne h1 c 0
  obtain ⟨t, T, S⟩ := exists_primary_part_tendsto_pow_one hl g
  refine ⟨l, ⟨hl⟩, ne, t, S _ cl fun N _ => pow_mem mg N, S _ ((padicInertiaSubgroup_closed p).preimage continuous_fst) fun N _ => pow_mem h1 N,
    S _ ((padicInertiaSubgroup_closed p).preimage continuous_snd) fun N _ => pow_mem h2 N, T, fun K => ?_⟩
  refine S _ ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) z).isClosed_compl.preimage continuous_fst) (fun N o w => o ((dvd_pow_self l u.ne').trans (f N w))) ?_
  have := K.2 k z (by rw [PadicComplex.coe_eq, ← map_pow, e, map_natCast])
  rw [padicAbsGalois_smul_coe] at this
  exact (algebraMap (Qb p) ℂ_[p]).injective (by simpa [PadicComplex.coe_eq] using this)
end ProPGrothendieck.CurvesOverTowers
