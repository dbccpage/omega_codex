import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.TateAlgebra.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.WildInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SuccessiveApproximation

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.ForallProSigmaSurfaceQuotients Module
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem ne_lt {K : Type} [NormedField K] [IsUltrametricDist K] {a b : K} {c : ℝ} (h : ‖a‖ < c) (k : ‖b‖ < c) : ‖a + b‖ < c := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)

theorem norm_prime_algClosure_eq_inv : ‖(p : SenTheoryCharts.Qb p)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]

theorem norm_prime_algClosure_pos : 0 < ‖(p : SenTheoryCharts.Qb p)‖ := norm_pos_iff.2 l1_p0

theorem relIndex_ne_zero_of_isOpen_galois {H : Subgroup (padicAbsGaloisGroup p)} (o : IsOpen (H : Set (padicAbsGaloisGroup p))) (D : Subgroup (padicAbsGaloisGroup p)) : H.relIndex D ≠ 0 := by
  have := H.quotient_finite_of_isOpen o
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  exact Subgroup.FiniteIndex.index_ne_zero

theorem exists_fixed_norm_eq_pow_relIndex (D H : Subgroup (padicAbsGaloisGroup p)) (f : H.relIndex D ≠ 0) {t : SenTheoryCharts.Qb p} (h : ∀ σ ∈ D, σ ∈ H → σ t = t) : ∃ w : SenTheoryCharts.Qb p, (∀ σ ∈ D, σ w = w) ∧ ‖w‖ = ‖t‖ ^ H.relIndex D := by
  have : Finite (D ⧸ H.subgroupOf D) := Nat.finite_of_card_ne_zero f
  let _ := Fintype.ofFinite (D ⧸ H.subgroupOf D)
  refine ⟨∏ q : D ⧸ H.subgroupOf D, q.out.1 t, fun σ m => ?_, by simp [l1_iso, Subgroup.relIndex, Subgroup.index]⟩
  rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm (⟨σ, m⟩ : D)) fun q : D ⧸ H.subgroupOf D => q.out.1 t]
  refine Finset.prod_congr rfl fun q _ => ?_
  have : ((⟨σ, m⟩ : D) • q).out⁻¹ * (⟨σ, m⟩ * q.out) ∈ H.subgroupOf D := QuotientGroup.eq.1 ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.coe_smul_out _ _ q).symm)
  have := congrArg ((⟨σ, m⟩ : D) • q).out.1 (h _ (Subtype.property _) (Subgroup.mem_subgroupOf.1 this))
  simpa using this

theorem ne_disc {w : SenTheoryCharts.Qb p} (w0 : w ≠ 0) (h : ∀ σ ∈ padicInertiaSubgroup p, σ w = w) : ∃ k : ℤ, ‖w‖ = ‖(p : SenTheoryCharts.Qb p)‖ ^ k := by
  obtain ⟨n, e⟩ := SurfaceGroupOuterActions.C.exists_norm_eq_zpow_of_inertia_fixed (w : ℂ_[p]) ((map_ne_zero (algebraMap (SenTheoryCharts.Qb p) ℂ_[p])).2 w0) fun s => (padicAbsGalois_smul_coe _ _).trans (congrArg _ (h s.1 s.2))
  exact ⟨-n, by rw [← PadicComplex.norm_extends, e, norm_prime_algClosure_eq_inv, inv_zpow', neg_neg]⟩

theorem ne_b0 {z : SenTheoryCharts.Qb p} (z0 : z ≠ 0) (h : ∀ σ ∈ WildInertia₂ p, σ z = z) : ∃ m, ¬ p ∣ m ∧ ∃ k : ℤ, ‖z‖ ^ m = ‖(p : SenTheoryCharts.Qb p)‖ ^ k := by
  let N := (MulAction.stabilizer (padicAbsGaloisGroup p) z).normalCore
  have o : IsOpen (MulAction.stabilizer (padicAbsGaloisGroup p) z : Set (padicAbsGaloisGroup p)) := stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) z
  have := Subgroup.quotient_finite_of_isOpen _ o
  have := Subgroup.finiteIndex_of_finite_quotient (H := MulAction.stabilizer (padicAbsGaloisGroup p) z)
  have oN : IsOpen (N : Set (padicAbsGaloisGroup p)) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ o))
  have nW : (WildInertia₂ p).Normal := (fixingSubgroup_normal_and_isClosed (S := {z : SenTheoryCharts.Qb p | ∃ n, ¬ p ∣ n ∧ z ^ n = p}) fun g z ⟨n, a, b⟩ => ⟨n, a, by rw [← map_pow, b, map_natCast]⟩).1
  have WN : WildInertia₂ p ≤ N := Subgroup.normal_le_normalCore.2 h
  have f := relIndex_ne_zero_of_isOpen_galois oN (padicInertiaSubgroup p)
  obtain ⟨w, w1, w2⟩ := exists_fixed_norm_eq_pow_relIndex (padicInertiaSubgroup p) N f (t := z) fun σ _ m => Subgroup.normalCore_le _ m
  refine ⟨_, fun d => ?_, (ne_disc (norm_pos_iff.1 (w2 ▸ pow_pos (norm_pos_iff.2 z0) _)) w1).imp fun k e => w2 ▸ e⟩
  have : Finite (padicInertiaSubgroup p ⧸ N.subgroupOf (padicInertiaSubgroup p)) := Nat.finite_of_card_ne_zero f
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := padicInertiaSubgroup p ⧸ N.subgroupOf (padicInertiaSubgroup p)) p d
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  have s1 : σ.1 ^ p ∈ N := (QuotientGroup.eq_one_iff (N := N.subgroupOf (padicInertiaSubgroup p)) (σ ^ p)).1 (by rw [QuotientGroup.mk_pow]; exact orderOf_dvd_iff_pow_eq_one.1 hq.dvd)
  have s2 : σ.1 ∉ N := fun m => hp.out.ne_one (hq.symm.trans (orderOf_eq_one_iff.2 ((QuotientGroup.eq_one_iff (N := N.subgroupOf (padicInertiaSubgroup p)) σ).2 m)))
  let C : {n // ¬ p ∣ n} → Set (padicAbsGaloisGroup p) := fun n => {τ | σ.1⁻¹ * τ ∈ N} ∩ ⋂ y ∈ {y : SenTheoryCharts.Qb p | y ^ n.1 = p}, (MulAction.stabilizer (padicAbsGaloisGroup p) y : Set (padicAbsGaloisGroup p))
  have cl : ∀ n, IsClosed (C n) := fun n => ((N.isClosed_of_isOpen oN).preimage (continuous_const_mul _)).inter
    (isClosed_biInter fun y _ => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) y))
  have sb : ∀ a b c : {n // ¬ p ∣ n}, c.1 = b.1 * a.1 → C c ⊆ C a := fun a b c e τ m => ⟨m.1, Set.mem_iInter₂.2 fun y u => by
    obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (Nat.pos_of_ne_zero (l1_ne b.2))
    have : τ w = w := Set.mem_iInter₂.1 m.2 w (show _ = _ by rw [e, pow_mul]; exact u)
    show τ _ = _
    rw [map_pow, this]⟩
  have : Nonempty {n // ¬ p ∣ n} := ⟨⟨1, hp.out.not_dvd_one⟩⟩
  obtain ⟨τ, t⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C (fun a b => ⟨⟨b.1 * a.1, fun u => (hp.out.dvd_mul.1 u).elim b.2 a.2⟩, sb a b _ rfl, sb b a _ (mul_comm _ _)⟩)
    (fun ⟨n, d⟩ => by
      obtain ⟨a, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hp.out.coprime_iff_not_dvd.2 d).symm hp.out.one_lt
      refine ⟨σ.1 ^ (n * a), ?_, Set.mem_iInter₂.2 fun y (e : y ^ n = p) => ?_⟩
      · show _ ∈ N
        rw [← Nat.mod_add_div (n * a) p, ha.2, pow_add, pow_one, inv_mul_cancel_left, pow_mul]
        exact pow_mem s1 _
      · have y0 : y ≠ 0 := ne_zero_pow (l1_ne d) (e ▸ l1_p0)
        obtain ⟨ζ, z⟩ : ∃ ζ, σ.1 y = ζ * y := ⟨_, (div_mul_cancel₀ _ y0).symm⟩
        have z1 : ζ ^ n = 1 := mul_right_cancel₀ l1_p0 (by rw [one_mul, ← e, ← mul_pow, ← z, ← map_pow, e, map_natCast])
        have f : σ.1 ζ = ζ := padicInertiaSubgroup_fix_K0 σ ζ (IntermediateField.subset_adjoin ℚ_[p] (padicPrimeToPRootsOfUnity p) ⟨n, Nat.pos_of_ne_zero (l1_ne d), d, z1⟩)
        have g (i : ℕ) : (σ.1 ^ i) y = ζ ^ i * y := by
          induction i with
          | zero => simp
          | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, f, z, pow_succ, mul_assoc]
        show (σ.1 ^ (n * a)) y = y
        rw [g, pow_mul, z1, one_pow, one_mul]) (fun n => (cl n).isCompact) cl
  have tW : τ ∈ WildInertia₂ p := (mem_fixingSubgroup_iff _).2 fun y ⟨n, a, b⟩ => Set.mem_iInter₂.1 (Set.mem_iInter.1 t ⟨n, a⟩).2 y b
  exact s2 (by simpa using mul_mem (WN tW) (inv_mem (Set.mem_iInter.1 t ⟨1, hp.out.not_dvd_one⟩).1))

theorem ne_tame {z : SenTheoryCharts.Qb p} (z0 : z ≠ 0) {m : ℕ} (d : ¬ p ∣ m) {j : ℤ} (e : ‖z‖ ^ m = ‖(p : SenTheoryCharts.Qb p)‖ ^ j) :
    ∃ y, ‖z - y‖ < ‖z‖ ∧ ‖y‖ = ‖z‖ ∧ (∀ σ ∈ WildInertia₂ p, σ y = y) ∧ ∀ σ : padicAbsGaloisGroup p, σ z = z → σ y = y := by
  obtain ⟨w, c⟩ := IsAlgClosed.exists_pow_nat_eq (p : SenTheoryCharts.Qb p) (Nat.pos_of_ne_zero (l1_ne d))
  have w0 : w ^ j ≠ 0 := zpow_ne_zero _ (ne_zero_pow (l1_ne d) (c ▸ l1_p0))
  have c' : (w ^ j) ^ m = (p : SenTheoryCharts.Qb p) ^ j := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, c]
  have v : ‖w ^ j‖ = ‖z‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (l1_ne d)).1 (by rw [← norm_pow, c', e, norm_zpow])
  have n0 := norm_pos_iff.2 z0
  obtain ⟨ξ, ⟨n, a, b⟩, u⟩ := l1_lift (z / w ^ j) (by rw [norm_div, v, div_self n0.ne'])
  have u1 : ‖z - ξ * w ^ j‖ < ‖z‖ := by
    rw [show z - ξ * w ^ j = (z / w ^ j - ξ) * w ^ j by field_simp, norm_mul, v]
    exact mul_lt_of_lt_one_left n0 u
  have u2 : ‖ξ * w ^ j‖ = ‖z‖ := by rw [norm_mul, v, l1_n1 (z := ξ) (l1_ne a) (by rw [← norm_pow, b, norm_one]), one_mul]
  have k : ∀ σ : padicAbsGaloisGroup p, ‖σ (ξ * w ^ j) - ξ * w ^ j‖ < ‖ξ * w ^ j‖ → σ (ξ * w ^ j) = ξ * w ^ j := fun σ => l1_eq (n := n * m) (fun u => (hp.out.dvd_mul.1 u).elim a d) (by
    rw [← map_pow, mul_pow, pow_mul, b, pow_mul', c', one_pow, one_mul, map_pow, map_zpow₀, map_natCast])
  refine ⟨_, u1, u2, fun σ m => k σ ((l1_w σ).1 m _ (norm_pos_iff.1 (u2 ▸ n0))), fun σ m => k σ ?_⟩
  rw [u2, show σ (ξ * w ^ j) - ξ * w ^ j = (z - ξ * w ^ j) + σ (ξ * w ^ j - z) by rw [map_sub, m]; ring]
  exact ne_lt u1 (by rwa [l1_iso, norm_sub_rev])

theorem mem_of_fixed_by_fixingSubgroup (E : IntermediateField ℚ_[p] (SenTheoryCharts.Qb p)) {y : SenTheoryCharts.Qb p} (h : ∀ σ ∈ E.fixingSubgroup, σ y = y) : y ∈ E :=
  InfiniteGalois.fixedField_fixingSubgroup E ▸ (IntermediateField.mem_fixedField_iff _ _).2 h

theorem ne_unif (E : IntermediateField ℚ_[p] (SenTheoryCharts.Qb p)) [FiniteDimensional ℚ_[p] E] : ∃ π ∈ E, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ a ∈ E, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ‖π‖ ^ k := by
  have f := relIndex_ne_zero_of_isOpen_galois E.fixingSubgroup_isOpen ⊤
  set n := E.fixingSubgroup.relIndex ⊤
  have q := norm_prime_algClosure_pos (p := p)
  have k : ∀ a ∈ E, a ≠ 0 → ∃ k : ℤ, ‖a‖ ^ n = ‖(p : SenTheoryCharts.Qb p)‖ ^ k := fun a m a0 => by
    obtain ⟨w, w1, w2⟩ := exists_fixed_norm_eq_pow_relIndex ⊤ _ f (t := a) fun σ _ o => o ⟨a, m⟩
    exact (ne_disc (norm_pos_iff.1 (w2 ▸ pow_pos (norm_pos_iff.2 a0) _)) fun σ _ => w1 σ trivial).imp fun k e => w2 ▸ e
  let A : AddSubgroup ℤ :=
    { carrier := {k | ∃ a ∈ E, a ≠ 0 ∧ ‖a‖ ^ n = ‖(p : SenTheoryCharts.Qb p)‖ ^ k}
      add_mem' := fun ⟨a, a1, a2, a3⟩ ⟨b, b1, b2, b3⟩ => ⟨a * b, mul_mem a1 b1, mul_ne_zero a2 b2, by rw [norm_mul, mul_pow, a3, b3, zpow_add₀ q.ne']⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      neg_mem' := fun ⟨a, a1, a2, a3⟩ => ⟨a⁻¹, inv_mem a1, inv_ne_zero a2, by rw [norm_inv, inv_pow, a3, zpow_neg]⟩ }
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic A
  obtain ⟨π, m, π0, e⟩ : g ∈ A := hg ▸ AddSubgroup.subset_closure rfl
  have al : ∀ a ∈ E, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ‖π‖ ^ k := fun a m a0 => by
    obtain ⟨j, u⟩ := k a m a0
    obtain ⟨i, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hg.le (show j ∈ A from ⟨a, m, a0, u⟩))
    exact ⟨i, (pow_left_inj₀ (norm_nonneg _) (by positivity) f).1 (by rw [u, ← zpow_natCast, ← zpow_mul, mul_comm i, zpow_mul, zpow_natCast, e, ← zpow_mul, smul_eq_mul, mul_comm])⟩
  have π1 := norm_pos_iff.2 π0
  obtain l | l | l := lt_trichotomy ‖π‖ 1
  · exact ⟨π, m, π1, l, al⟩
  · obtain ⟨i, u⟩ := al p (natCast_mem _ _) l1_p0
    rw [l, one_zpow] at u
    exact absurd u norm_natCast_p_lt_one.ne
  · exact ⟨π⁻¹, inv_mem m, by rwa [norm_inv, inv_pos], by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ l, fun a m a0 => (al a m a0).elim fun i u => ⟨-i, by rw [u, norm_inv, inv_zpow', neg_neg]⟩⟩

theorem ne_a1 (E : IntermediateField ℚ_[p] (SenTheoryCharts.Qb p)) [FiniteDimensional ℚ_[p] E] : ∃ π ∈ E, ∃ r m : ℕ, ¬ p ∣ m ∧ ‖π‖ ^ (p ^ r * m) = ‖(p : SenTheoryCharts.Qb p)‖ ∧ E.fixingSubgroup.relIndex (WildInertia₂ p) ≤ p ^ r := by
  obtain ⟨π, m, π0, π1, al⟩ := ne_unif E
  obtain ⟨k, e⟩ := al p (natCast_mem _ _) l1_p0
  have k0 : 0 < k := (zpow_lt_one_iff_right_of_lt_one₀ π0 π1).1 (e ▸ norm_natCast_p_lt_one)
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le k0.le
  obtain ⟨r, s, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) p hp.out.ne_one
  rw [zpow_natCast] at e
  refine ⟨π, m, r, s, d, e.symm, ?_⟩
  let F := E ⊓ IntermediateField.fixedField (WildInertia₂ p)
  have : FiniteDimensional ℚ_[p] F := Module.Finite.of_injective (IntermediateField.inclusion (inf_le_left : F ≤ E)).toLinearMap (IntermediateField.inclusion_injective (inf_le_left : F ≤ E))
  let Φ : (Fin (p ^ r) → F) →ₗ[ℚ_[p]] E := ∑ i : Fin (p ^ r), LinearMap.mulRight ℚ_[p] (⟨π, m⟩ ^ i.1 : E) ∘ₗ (IntermediateField.inclusion (inf_le_left : F ≤ E)).toLinearMap ∘ₗ LinearMap.proj i
  have P0 : 0 < p ^ r := pow_pos hp.out.pos r
  have su : Function.Surjective Φ := LinearMap.range_eq_top.1 (by_contra fun n => by
    obtain ⟨a, a1, a2⟩ := riesz_lemma (F := LinearMap.range Φ) (Submodule.closed_of_finiteDimensional _) (by simpa [Submodule.eq_top_iff'] using n) (r := (‖π‖ + 1) / 2) (by linarith)
    have a0 : a.1 ≠ 0 := fun o => a1 (by rw [show a = 0 from Subtype.ext o]; exact zero_mem _)
    obtain ⟨j, u⟩ := al a a.2 a0
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j (by positivity : ((p ^ r : ℕ) : ℤ) ≠ 0))
    have il : i < p ^ r := by have := Int.emod_lt_of_pos j (by exact_mod_cast P0 : (0 : ℤ) < (p ^ r : ℕ)); omega
    have pi : π ^ i ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 π0)
    obtain ⟨y, y1, -, y2, y3⟩ := ne_tame (div_ne_zero a0 pi) d (j := j / (p ^ r : ℕ)) (by
      rw [norm_div, norm_pow, u, e, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ π0.ne', ← zpow_mul, ← zpow_mul, ← hi, Int.emod_def]
      congr 1
      push_cast
      ring)
    have yF : y ∈ F := ⟨mem_of_fixed_by_fixingSubgroup E fun σ o => y3 σ (o ⟨_, div_mem a.2 (pow_mem m i)⟩), (IntermediateField.mem_fixedField_iff _ _).2 y2⟩
    have v : (Φ (Pi.single ⟨i, il⟩ ⟨y, yF⟩)).1 = y * π ^ i := by
      simp only [Φ, LinearMap.sum_apply]
      rw [Finset.sum_eq_single ⟨i, il⟩ (fun b _ o => by simp [o]) (by simp)]
      simp
    have l : ‖a.1 - y * π ^ i‖ < ‖a.1‖ := by
      rw [show a.1 - y * π ^ i = (a.1 / π ^ i - y) * π ^ i by field_simp, norm_mul]
      rwa [norm_div, lt_div_iff₀ (norm_pos_iff.2 pi)] at y1
    have h := a2 _ ⟨Pi.single ⟨i, il⟩ ⟨y, yF⟩, rfl⟩
    change _ * ‖a.1‖ ≤ ‖a.1 - (Φ _).1‖ at h
    rw [v] at h
    have n0 := norm_pos_iff.2 a0
    obtain ⟨j', u'⟩ := al (a.1 - y * π ^ i) (sub_mem a.2 (mul_mem yF.1 (pow_mem m i))) (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h))
    rw [u', u, zpow_lt_zpow_iff_right_of_lt_one₀ π0 π1] at l
    have := zpow_le_zpow_right_of_le_one₀ π0 π1.le (show j + 1 ≤ j' from l)
    rw [zpow_add_one₀ π0.ne', ← u, ← u'] at this
    nlinarith)
  have h1 := LinearMap.finrank_le_finrank_of_surjective su
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.finrank_eq_fixingSubgroup_index, ← Subgroup.relIndex_mul_index (IntermediateField.fixingSubgroup_le (inf_le_left : F ≤ E))] at h1
  refine (Subgroup.relIndex_le_of_le_right ((IntermediateField.le_iff_le _ _).1 (inf_le_right : F ≤ _)) (relIndex_ne_zero_of_isOpen_galois E.fixingSubgroup_isOpen _)).trans (Nat.le_of_mul_le_mul_right h1 (Nat.pos_of_ne_zero ?_))
  simpa using relIndex_ne_zero_of_isOpen_galois F.fixingSubgroup_isOpen ⊤

theorem ne_E {S B : Subgroup (padicAbsGaloisGroup p)} (c : IsClosed (S : Set (padicAbsGaloisGroup p))) (b : B ≤ WildInertia₂ p) (i : S.relIndex B = 0) (R : ℕ) :
    ∃ (H : OpenSubgroup (padicAbsGaloisGroup p)) (π : SenTheoryCharts.Qb p) (r m : ℕ), (∀ σ ∈ S, σ π = π) ∧ (∀ σ ∈ H, σ π = π) ∧ ¬ p ∣ m ∧ ‖π‖ ^ (p ^ r * m) = ‖(p : SenTheoryCharts.Qb p)‖ ∧ H.toSubgroup.relIndex (WildInertia₂ p) ≤ p ^ r ∧ R < p ^ r := by
  have : ∃ E : IntermediateField ℚ_[p] (SenTheoryCharts.Qb p), FiniteDimensional ℚ_[p] E ∧ E ≤ .fixedField S ∧ R < E.fixingSubgroup.relIndex B := by
    by_contra! n
    obtain ⟨_, ⟨E, ⟨f, l⟩, rfl⟩, mx⟩ := Set.Finite.exists_maximal (s := (fun E : IntermediateField ℚ_[p] (SenTheoryCharts.Qb p) => E.fixingSubgroup.relIndex B) '' {E | FiniteDimensional ℚ_[p] E ∧ E ≤ .fixedField S})
      ((Set.finite_le_nat R).subset (by rintro _ ⟨E, o, rfl⟩; exact n E o.1 o.2)) ⟨_, ⊥, ⟨inferInstance, bot_le⟩, rfl⟩
    refine relIndex_ne_zero_of_isOpen_galois E.fixingSubgroup_isOpen B ?_
    rw [← Subgroup.inf_relIndex_right]
    refine Subgroup.relIndex_eq_zero_of_le_left (fun σ m => ?_) i
    refine (InfiniteGalois.fixingSubgroup_fixedField ⟨S, c⟩).le fun y => ?_
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y.1)
    let E' := E ⊔ IntermediateField.adjoin ℚ_[p] {y.1}
    have le : E'.fixingSubgroup ≤ E.fixingSubgroup := IntermediateField.fixingSubgroup_le le_sup_left
    have f' := relIndex_ne_zero_of_isOpen_galois E'.fixingSubgroup_isOpen B
    have h1 := mx ⟨E', ⟨inferInstance, sup_le l (IntermediateField.adjoin_simple_le_iff.2 y.2)⟩, rfl⟩ (Subgroup.relIndex_le_of_le_left le f')
    have h2 := Subgroup.relIndex_mul_relIndex _ _ _ (inf_le_inf_right B le) (inf_le_right : _ ≤ B)
    rw [Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_right] at h2
    have h3 : (E'.fixingSubgroup ⊓ B).relIndex (E.fixingSubgroup ⊓ B) = 1 := by
      have := relIndex_ne_zero_of_isOpen_galois E.fixingSubgroup_isOpen B
      refine mul_right_cancel₀ this (le_antisymm (by rw [h2, one_mul]; exact h1) (Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero fun o => f' (by rw [← h2, o, zero_mul]))))
    exact (Subgroup.relIndex_eq_one.1 h3 m).1 ⟨y.1, le_sup_right (a := E) (IntermediateField.mem_adjoin_simple_self _ _)⟩
  obtain ⟨E, f, l, k⟩ := this
  obtain ⟨π, m, r, s, d, e, u⟩ := ne_a1 E
  exact ⟨⟨_, E.fixingSubgroup_isOpen⟩, π, r, s, (IntermediateField.mem_fixedField_iff _ _).1 (l m), fun σ o => o ⟨π, m⟩, d, e, u,
    k.trans_le ((Subgroup.relIndex_le_of_le_right b (relIndex_ne_zero_of_isOpen_galois E.fixingSubgroup_isOpen _)).trans u)⟩
end ProPGrothendieck.CurvesOverTowers
