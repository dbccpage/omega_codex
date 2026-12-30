import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Main.Part02

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Ball
open IntermediateField Multiplicative ProPGrothendieck ProPGrothendieck.CurveTowers ProPGrothendieck.MotivicMarkedExtensions.T1
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP RotatesByRootOfOrder IsCircleWithCoordinate FixedClassesDetectConjugation InertialCentralizingMaps continuous_hom_eq_one_on_kn isOpenNormalOfPrimePowerIndex_subgroupOf isFixedClass_restrict_subgroup)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt mem_level_iff_pow_dvd isOpen_level_of_continuous)
open ProPGrothendieck.CurveTowers.T.B (exists_continuous_monoidHom_of_additiveOn additiveOn_of_continuous_monoidHom conj_action_pow_apply abv_sub_one_le_of_abv_pow_pow_sub_one_le)

variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {N : Subfield X.T.KK} {Φ : RingAut X.T.KK}
  {c : MulAut X.P}

variable (X N Φ c) in
structure Circle where
  (ζ ϱ : ℕ → PadicAlgCl p)
  (b c₀ c₁ : PadicAlgCl p)
  (M u ν n C : ℕ)
  (H H₀ : OpenSubgroup X.P)
  w : AbsoluteValue X.T.KK ℝ
  D : Derivation (PadicAlgCl p) X.T.KK X.T.KK
  (S ξ : X.T.KK)
  I : Subgroup X.P
  t : I
  τ : X.P →* Multiplicative ℤ_[p]
  E : X.P → ℤ_[p]
  e : ℕ → X.P → ℤ_[p]
  roots : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
  tame : IsTameInertialTrivialOnProP X N Φ c
  genus : 2 * X.g - 2 = M * p ^ u
  inertia : I = X.TowerInertiaSet w
  kernel_le : ProPQuotientKernel p H₀.toSubgroup.normalCore ≤ H
  stable : ∀ d ∈ H₀, c d ∈ H₀
  coordinate : IsCircleWithCoordinate X w D N Φ H₀ S b (ν * M)
  continuous : Continuous τ
  generator : τ t = ofAdd 1
  not_dvd : ¬ p ∣ n
  radius_lt_one : ‖ϱ 0‖ < 1
  le_radius_pow : (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ ^ (p ^ 3 * (n + 1))
  radius_pow : ∀ k, ϱ (k + 1) ^ p = ϱ k
  kummer : ∀ k, ∃ y, F.Km X.T ζ (τ.comp (⊤ : Subgroup _).subtype) k y ∧
    w (y ^ p ^ k - 1 - ϱ 0 • S) < ‖ϱ 0‖
  index_eq : ∀ k, (H.toSubgroup ⊓ LevelSubgroupAt τ k).index = ν * (H.toSubgroup ⊓ LevelSubgroupAt τ k).relIndex I
  continuousOn_e : ∀ k, ContinuousOn (e k) (LevelSubgroupAt τ k)
  e_mul : ∀ k, ∀ x ∈ LevelSubgroupAt τ k, ∀ y ∈ LevelSubgroupAt τ k, e k (x * y) = e k x + e k y
  e_eq_sum : ∀ k, ∀ d ∈ LevelSubgroupAt τ (k + 1),
    e k d = ∑ i ∈ Finset.range p, e (k + 1) ((t.1 ^ (i * p ^ k))⁻¹ * d * t.1 ^ (i * p ^ k))
  form_e : ClassHasFormWithBound X w D ζ ⊤ (e 0) ((c₁ * ϱ 0 ^ (n + 1)) • S ^ n) (‖ϱ 0‖ ^ (n + 1))
  norm_c₁ : ‖c₁‖ = 1
  detects : FixedClassesDetectConjugation c τ I H
  fixed : IsFixedClass c H E
  norm_c₀_le : ‖c₀‖ ≤ 1
  le_norm_c₀ : (p : ℝ)⁻¹ ≤ ‖c₀‖ ^ 8
  ratio : RotatesByRootOfOrder X Φ (c₀ / b) 1
  form_E : ClassHasFormWithBound X w D ζ H E (c₀ • ξ) ‖c₀‖
  lead : w (ξ ^ p ^ C - (S ^ (2 * X.g - 2) - 1) ^ p ^ C) < 1

theorem nonempty_circle {ζ : ℕ → PadicAlgCl p} {H : OpenSubgroup X.P} {M u : ℕ}
    (roots : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (tame : IsTameInertialTrivialOnProP X N Φ c)
    (genus : 2 * X.g - 2 = M * p ^ u) (h : B.Mb' X ζ N Φ c H M) : Nonempty (Circle X N Φ c) := by
  obtain ⟨w, D, ϱ, S, τ, I, b, c₀, c₁, ν, n, C, E, ξ, H₀, inertia, kernel_le, stable, coordinate,
    continuous, not_dvd, radius_lt_one, le_radius_pow, levels, ⟨t, ht, e, ⟨generator, he⟩, form_e⟩,
    norm_c₁, detects, fixed, norm_c₀_le, le_norm_c₀, ratio, form_E, lead⟩ := h
  exact ⟨{
    ζ, ϱ, b, c₀, c₁, M, u, ν, n, C, H, H₀, w, D, S, ξ, I, τ, E, roots, tame, genus, inertia,
    kernel_le, stable, coordinate, continuous, generator, not_dvd, radius_lt_one, le_radius_pow,
    form_e, norm_c₁, detects, fixed, norm_c₀_le, le_norm_c₀, ratio, form_E, lead
    t := ⟨t, ht⟩
    e := fun k d => e k ⟨d, trivial⟩
    radius_pow := fun k => (levels k).1
    kummer := fun k => (levels k).2.1
    index_eq := fun k => (levels k).2.2
    continuousOn_e := fun k => (he k).1.comp (continuous_id.subtype_mk _).continuousOn fun _ => id
    e_mul := fun k x hx y hy => (he k).2.1 ⟨x, trivial⟩ hx ⟨y, trivial⟩ hy
    e_eq_sum := fun k d hd => (he k).2.2 ⟨d, trivial⟩ hd }⟩

theorem norm_pos_of_inv_le_pow {a : PadicAlgCl p} {k : ℕ} (hk : k ≠ 0) (h : (p : ℝ)⁻¹ ≤ ‖a‖ ^ k) :
    0 < ‖a‖ := by
  refine norm_pos_iff.2 fun ha => ?_
  rw [ha, norm_zero, zero_pow hk] at h
  exact h.not_gt (inv_pos.2 (Nat.cast_pos.2 hp.out.pos))

namespace Circle
variable (Z : Circle X N Φ c)

theorem nonarchimedean : IsNonarchimedean Z.w := Z.coordinate.1.1.1

theorem abs_const (a : PadicAlgCl p) : Z.w (algebraMap _ _ a) = ‖a‖ := Z.coordinate.1.1.2 a

theorem abs_S : Z.w Z.S = 1 := by simpa using Z.coordinate.1.2 0

theorem not_dvd_order : ¬ p ∣ Z.ν * Z.M := Z.coordinate.2.2.1

theorem order_ne_zero : Z.ν * Z.M ≠ 0 := fun h => Z.not_dvd_order (h ▸ dvd_zero _)

theorem b_ne_zero : Z.b ≠ 0 := fun h => by
  obtain ⟨b', ω, -, hω, hb⟩ := Z.coordinate.2.2.2.2.1
  simp [h, R.r2_n1 Z.order_ne_zero hω.pow_eq_one] at hb

theorem norm_c₀_pos : 0 < ‖Z.c₀‖ := norm_pos_of_inv_le_pow (by norm_num) Z.le_norm_c₀

theorem le_radius_pow_sq : (p : ℝ)⁻¹ ≤ ‖Z.ϱ 0‖ ^ p ^ 2 :=
  Z.le_radius_pow.trans <| pow_le_pow_of_le_one (norm_nonneg _) Z.radius_lt_one.le <|
    (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ 2)).trans (Nat.le_mul_of_pos_right _ Z.n.succ_pos)

theorem radius_pos : 0 < ‖Z.ϱ 0‖ :=
  norm_pos_of_inv_le_pow (pow_ne_zero 2 hp.out.ne_zero) Z.le_radius_pow_sq

theorem lt_radius : (p : ℝ)⁻¹ < ‖Z.ϱ 0‖ :=
  Z.le_radius_pow_sq.trans_lt <|
    pow_lt_self_of_lt_one₀ Z.radius_pos Z.radius_lt_one (Nat.one_lt_pow two_ne_zero hp.out.one_lt)

theorem lt_radius_pow : (p : ℝ)⁻¹ < ‖Z.ϱ 0‖ ^ (p * (p + Z.n)) := by
  refine Z.le_radius_pow.trans_lt (pow_lt_pow_right_of_lt_one₀ Z.radius_pos Z.radius_lt_one ?_)
  rw [pow_succ', mul_assoc]
  refine Nat.mul_lt_mul_of_pos_left ?_ hp.out.pos
  nlinarith [Nat.le_mul_of_pos_left Z.n (pow_pos hp.out.pos 2), hp.out.two_le]

theorem norm_radius_pow (k : ℕ) : ‖Z.ϱ k‖ ^ p ^ k = ‖Z.ϱ 0‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← norm_pow, Z.radius_pow, ih]

theorem abs_root_sub_one_le {k : ℕ} {y : X.T.KK}
    (h : Z.w (y ^ p ^ k - 1 - Z.ϱ 0 • Z.S) < ‖Z.ϱ 0‖) : Z.w (y - 1) ≤ ‖Z.ϱ k‖ := by
  refine abv_sub_one_le_of_abv_pow_pow_sub_one_le (p := p) (k := k) Z.nonarchimedean (norm_nonneg _) ?_ ?_ ?_ <;>
    rw [Z.norm_radius_pow]
  · exact Z.radius_lt_one.le
  · exact (L.absoluteValue_p_eq_inv Z.abs_const).trans_le Z.lt_radius.le
  rw [← sub_add_cancel (_ - 1) (Z.ϱ 0 • Z.S)]
  refine (Z.nonarchimedean _ _).trans (max_le h.le ?_)
  rw [Algebra.smul_def, map_mul, Z.abs_const, Z.abs_S, mul_one]

theorem lead_of_near {ξ : X.T.KK} (h : Z.w (ξ - Z.ξ) < 1) :
    Z.w (ξ ^ p ^ Z.C - (Z.S ^ Z.M - 1) ^ p ^ (Z.u + Z.C)) < 1 := by
  have na := Z.nonarchimedean
  have hS : Z.w (Z.S ^ Z.M - 1) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (na _ _).trans (by simp [Z.abs_S])
  have hpow (k : ℕ) : Z.w ((Z.S ^ Z.M - 1) ^ k) ≤ 1 :=
    (map_pow ..).trans_le (pow_le_one₀ (Z.w.nonneg _) hS)
  have frobenius :=
    B.abv_add_one_pow_prime_pow_sub_lt_one na ((L.absoluteValue_p_eq_inv Z.abs_const).trans_lt (Z.lt_radius.trans Z.radius_lt_one)) hS Z.u
  rw [sub_add_cancel, ← pow_mul, ← Z.genus] at frobenius
  have lead : Z.w (Z.ξ ^ p ^ Z.C - (Z.S ^ Z.M - 1) ^ p ^ (Z.u + Z.C)) < 1 := by
    rw [← sub_add_sub_cancel, pow_add, pow_mul]
    exact (na _ _).trans_lt (max_lt Z.lead (L.abv_pow_sub_pow_lt_one₂ na (hpow _) frobenius _))
  have hξ : Z.w Z.ξ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (Z.w.nonneg _) (pow_ne_zero Z.C hp.out.ne_zero), ← map_pow,
      ← sub_add_cancel (Z.ξ ^ p ^ Z.C) _]
    exact (na _ _).trans (max_le lead.le (hpow _))
  rw [← sub_add_sub_cancel _ (Z.ξ ^ p ^ Z.C)]
  exact (na _ _).trans_lt (max_lt (L.abv_pow_sub_pow_lt_one₂ na hξ h _) lead)

def kernel : Subgroup X.P := ProPQuotientKernel p Z.H₀.toSubgroup.normalCore

def level (k : ℕ) : OpenSubgroup X.P := ⟨LevelSubgroupAt Z.τ k, isOpen_level_of_continuous Z.continuous⟩

def cover (k : ℕ) : OpenSubgroup X.P := Z.H ⊓ Z.level k

theorem mem_level {k : ℕ} {d : X.P} (h : Z.τ d = 1) : d ∈ Z.level k := mem_level_iff_pow_dvd.2 (by simp [h])

theorem level_antitone : Antitone Z.level := fun _ _ h _ hd =>
  mem_level_iff_pow_dvd.2 ((pow_dvd_pow _ h).trans (mem_level_iff_pow_dvd.1 hd))

theorem conj_mem_level {k : ℕ} {d : X.P} (h : d ∈ Z.level k) (g : X.P) : g⁻¹ * d * g ∈ Z.level k :=
  Subgroup.Normal.conj_mem' (H := LevelSubgroupAt Z.τ k) inferInstance d h g

theorem kernel_le_level (k : ℕ) : Z.kernel ≤ Z.level k := fun d hd =>
  have : Z.H₀.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  Z.mem_level <| continuous_hom_eq_one_on_kn
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Z.H₀.normalCore_isClosed Z.H₀.isClosed))
    (Z.τ.comp (Subgroup.subtype _)) (Z.continuous.comp continuous_subtype_val)
    ⟨d, Subgroup.map_subtype_le _ hd⟩ hd

theorem kernel_le_cover (k : ℕ) : Z.kernel ≤ Z.cover k := le_inf Z.kernel_le (Z.kernel_le_level k)

theorem τ_apply (d : X.P) : Z.τ (c d) = Z.τ d := by
  simpa [mul_inv_eq_one] using continuous_hom_eq_one_on_kn isOpen_univ (Z.τ.comp (⊤ : Subgroup _).subtype)
    (Z.continuous.comp continuous_subtype_val) ⟨_, trivial⟩ (Z.tame.2.2.2 d)

theorem level_stable {k : ℕ} {d : X.P} (h : d ∈ Z.level k) : c d ∈ Z.level k :=
  mem_level_iff_pow_dvd.2 (Z.τ_apply d ▸ mem_level_iff_pow_dvd.1 h)

theorem cover_stable (k : ℕ) : ∀ d ∈ Z.cover k, c d ∈ Z.cover k := fun d h =>
  ⟨(Z.fixed.2 d h.1).1, Z.level_stable h.2⟩

theorem fixed_of_level {k : ℕ} {E : X.P → ℤ_[p]} (hE : ContinuousOn E (LevelSubgroupAt Z.τ k))
    (hmul : ∀ x ∈ LevelSubgroupAt Z.τ k, ∀ y ∈ LevelSubgroupAt Z.τ k, E (x * y) = E x + E y) : IsFixedClass c (Z.level k) E := by
  refine ⟨hE, fun a ha => ⟨Z.level_stable ha, ?_, hmul a ha⟩⟩
  obtain ⟨f, hf, hfE⟩ := exists_continuous_monoidHom_of_additiveOn ⟨hE, hmul⟩
  have hkernel := (Top.r_b_st p X ⊤).2.1 (Z.level k) le_top
    (isOpenNormalOfPrimePowerIndex_subgroupOf (O := LevelSubgroupAt Z.τ k) (isOpen_level_of_continuous Z.continuous) fun _ _ => ⟨k, mem_level_iff_pow_dvd.2 (by simp)⟩)
  have h := continuous_hom_eq_one_on_kn (isOpen_level_of_continuous Z.continuous) f hf (⟨_, Z.level_stable ha⟩ * ⟨a, ha⟩⁻¹)
    (hkernel.ge (Z.tame.2.2.2 a))
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact (hfE _).symm.trans ((congrArg toAdd h).trans (hfE _))

theorem fixed_e (k : ℕ) : IsFixedClass c (Z.level k) (Z.e k) :=
  Z.fixed_of_level (Z.continuousOn_e k) (Z.e_mul k)

theorem fixed_conj_e (k : ℕ) (g : X.P) : IsFixedClass c (Z.level k) fun d => Z.e k (g⁻¹ * d * g) := by
  refine Z.fixed_of_level ((Z.continuousOn_e k).comp (Continuous.continuousOn (by fun_prop))
    fun _ hd => Z.conj_mem_level hd g) fun x hx y hy => ?_
  rw [← Z.e_mul k _ (Z.conj_mem_level hx g) _ (Z.conj_mem_level hy g)]
  exact congrArg _ (by group)

include Z in
theorem deck_apply (d : X.P) (a : X.T.KK) : X.T.af (c d) (Φ a) = Φ (X.T.af d a) :=
  (RingEquiv.congr_fun (Z.tame.2.1.2.2.1 d) a).symm

theorem smul_mem : Z.b • Z.S ∈ N := Z.coordinate.2.2.2.1

theorem deck_smul (d : X.P) : X.T.af d (Z.b • Z.S) = Z.b • Z.S :=
  (tower_mem_fixedField_iff _ _ _).1 (Z.tame.1.2.2.1.le (subset_adjoin _ _ Z.smul_mem)) d trivial

theorem abs_deck {d : X.P} (hd : d ∈ Z.I) (a : X.T.KK) : Z.w (X.T.af d a) = Z.w a := by
  obtain ⟨-, -, -, -, h, -⟩ := Top.main_lemma49 p X Z.w Z.S Z.coordinate.1
  exact h (Z.inertia.le hd) a

theorem exists_isometry : ∃ g, Z.τ g = 1 ∧ ∀ a, Z.w (X.T.af g (Φ a)) = Z.w a := by
  obtain ⟨I, hI, closed, -, -, conjugate, -⟩ := Top.main_lemma49 p X Z.w Z.S Z.coordinate.1
  rw [hI, ← Z.inertia] at closed
  have base : ∀ a ∈ fx (PadicAlgCl p) X.T.af ⊤, Z.w (Φ.symm a) = Z.w a := by
    refine Φ.surjective.forall.2 fun a ha => ?_
    rw [Φ.symm_apply_apply, Z.coordinate.2.2.2.2.2.1 a]
    exact (tower_mem_fixedField_iff _ _ _).2 fun d _ =>
      Φ.injective ((Z.deck_apply d a).symm.trans ((tower_mem_fixedField_iff _ _ _).1 ha _ trivial))
  obtain ⟨d, hd⟩ := conjugate (Z.w.comp (f := Φ.symm.toRingHom) Φ.symm.injective) base
    ⟨fun x y => (congrArg Z.w (map_add Φ.symm x y)).trans_le (Z.nonarchimedean _ _),
      fun a => (base _ (IntermediateField.algebraMap_mem _ a)).trans (Z.abs_const a)⟩
  obtain ⟨i, hi, hτ⟩ : (Z.τ d).toAdd ∈ (toAdd ∘ Z.τ) '' Z.I :=
    PadicInt.denseRange_natCast.induction_on (p := (· ∈ (toAdd ∘ Z.τ) '' Z.I)) _
      (closed.isCompact.image (continuous_toAdd.comp Z.continuous)).isClosed
      fun k => ⟨Z.t.1 ^ k, pow_mem Z.t.2 k, by simp [Z.generator]⟩
  refine ⟨i⁻¹ * d, by rw [map_mul, map_inv, toAdd.injective hτ, inv_mul_cancel], fun a => ?_⟩
  rw [map_mul, RingAut.mul_apply, Z.abs_deck (inv_mem hi), ← hd]
  exact congrArg Z.w (Φ.symm_apply_apply a)

theorem conj_mem_inertia {g : X.P} (hg : ∀ a, Z.w (X.T.af g (Φ a)) = Z.w a) (d : Z.I) :
    g * c d * g⁻¹ ∈ Z.I := by
  refine Z.inertia.ge ((X.T.af g).surjective.forall.2 (Φ.surjective.forall.2 fun a ha => ?_))
  rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, RingAut.mul_apply,
    Z.deck_apply, ← map_sub, ← map_sub, hg]
  exact Z.inertia.le d.2 a (hg a ▸ ha)

end Circle
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Ball
