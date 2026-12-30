import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.CharacterRootsTransfer

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsInertiaFrame)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition LiesOverDiscBoundary)
open AbsoluteGrothendieck.L0 (Qb)

variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p} {w : AbsoluteValue X.T.KK ℝ}

theorem is_mv (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (nv : NormalizedValueCondition p w)
    {O : OpenSubgroup X.P} {e e₂ : O.toSubgroup →* Multiplicative ℤ_[p]} (c₂ : Continuous e₂) (M : ℕ)
    {δ ρ : ℝ} {ξ : X.T.KK}
    (hA : ∀ a ∈ fx (Qb p) X.T.af O.toSubgroup, w (p ^ M * X.D a) ≤ δ * w a)
    (h : IsLeadApproximation X.T w X.D ζ e ξ ρ) (hs : δ < ρ) : IsLeadApproximation X.T w X.D ζ (e * e₂ ^ p ^ M) ξ ρ := by
  refine ⟨h.1.mul (c₂.pow _), ?_⟩
  filter_upwards [h.2, eventually_ge_atTop M] with m hm hM y' hy'
  obtain ⟨y, hy⟩ := H.exists_kummer_root_of_isPrimitiveRoot (O := O) z h.1 m
  obtain ⟨y₂, hy₂⟩ := H.exists_kummer_root_of_isPrimitiveRoot (O := O) z c₂ m
  have hk := isKummerRoot_mul z hy (isKummerRoot_pow z hy₂ (p ^ M))
  have hq : ∀ a ∈ fx (Qb p) X.T.af O.toSubgroup, a ≠ 0 → w (p ^ M * X.D a / a) ≤ δ :=
    fun a ha a0 => by
      rw [map_div₀, div_le_iff₀ (w.pos a0)]; exact hA a ha
  have hf : y' / (y * y₂ ^ p ^ M) ∈ fx (Qb p) X.T.af O.toSubgroup :=
    (tower_mem_fixedField_iff X.T _ _).2 fun d o => by
      have n : algebraMap (Qb p) X.T.KK (ζ m ^ ((e * e₂ ^ p ^ M) ⟨d, o⟩).toAdd.appr m) ≠ 0 :=
        (map_ne_zero (algebraMap (Qb p) X.T.KK)).2
          (pow_ne_zero _ ((z m).1.ne_zero (pow_ne_zero _ hp.out.ne_zero)))
      rw [map_div₀, hy'.2 ⟨d, o⟩, hk.2 ⟨d, o⟩, Algebra.smul_def, Algebra.smul_def,
        mul_div_mul_left _ _ n]
  have hF : y₂ ^ p ^ m ∈ fx (Qb p) X.T.af O.toSubgroup := (tower_mem_fixedField_iff X.T _ _).2 fun d o => by
    rw [map_pow, hy₂.2 ⟨d, o⟩, smul_pow, ← pow_mul, mul_comm, pow_mul, (z m).1.pow_eq_one,
      one_pow, one_smul]
  have f0 : y' / (y * y₂ ^ p ^ M) ≠ 0 := div_ne_zero hy'.1 hk.1
  have e1 : X.D y' / y' = X.D y / y + ((p ^ M : ℕ) : X.T.KK) * (X.D y₂ / y₂)
      + X.D (y' / (y * y₂ ^ p ^ M)) / (y' / (y * y₂ ^ p ^ M)) := by
    have e0 : y' = (y * y₂ ^ p ^ M) * (y' / (y * y₂ ^ p ^ M)) := (mul_div_cancel₀ _ hk.1).symm
    conv_lhs => rw [e0]
    rw [derivation_mul_div_mul_eq_add X.D hk.1 f0, derivation_mul_div_mul_eq_add X.D hy.1 (pow_ne_zero _ hy₂.1), g2_dp X.D hy₂.1]
  have e2 := g2_dp X.D hy₂.1 (p ^ m)
  have key : p ^ m * X.D y' / y' - ξ = (p ^ m * X.D y / y - ξ)
      + (p ^ M * X.D (y₂ ^ p ^ m) / y₂ ^ p ^ m
        + p ^ (m - M) * (p ^ M * X.D (y' / (y * y₂ ^ p ^ M)) / (y' / (y * y₂ ^ p ^ M)))) := by
    rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc, e1, e2]
    push_cast
    rw [← pow_sub_mul_pow (p : X.T.KK) hM]; ring
  rw [key]
  refine (nv.1 _ _).trans_lt (max_lt (hm y hy) ((nv.1 _ _).trans_lt (max_lt ?_ ?_)))
  · exact (hq _ hF (pow_ne_zero _ hy₂.1)).trans_lt hs
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left (w.nonneg _)
      (pow_le_one₀ (w.nonneg _) (H.val_prime_pos_and_lt_one nv).2.le)).trans_lt ((hq _ hf f0).trans_lt hs)

theorem conj_mem_of_classesDivisibleByPow {P : Type} [Group P] [TopologicalSpace P] {c : MulAut P} {S O U : Subgroup P}
    {Λ : Submodule ℤ_[p] (O → ℤ_[p])} {j : ℕ} (dj : ClassesDivisibleByPow Λ j U) (la : T1.G.IsStableClassLattice c S Λ)
    (kp : StabilisesSubgroupJointly c S O) : ∀ h ∈ S, ∀ d ∈ U, h * d * h⁻¹ ∈ U := by
  intro h hh d hd
  obtain ⟨m, hm⟩ := (dj d).1 hd
  refine (dj _).2 ⟨(kp d m).2 h hh, fun E hE => ?_⟩
  exact hm _ ((la E hE).2.2 (fun y => ⟨h * y.1 * h⁻¹, (kp y.1 y.2).2 h hh⟩)
    (Or.inr ⟨h, hh, fun y => rfl⟩))

theorem is_of (sm : H.InertiaFieldSmooth) (ig : FreeQuotientInertiaStatement) (sz : DerivationSlowGrowth) : DivisionMakesLatticeIsotropic := by
  intro p _ X ζ z c J S O Λ τ ε hε cJ JI kJ ts on la ij rk τc τΛ
  obtain ⟨y0, g0⟩ := mk_g1 (X := X)
  have hΛ : Λ ≤ GoodReductionTowerFrames.HomClassModule p := fun E hE => Submodule.subset_span ⟨(la E hE).1, (la E hE).2.1⟩
  obtain ⟨j, hj, hj0⟩ := ((sz p X X.v y0 O Λ g0 hΛ rk (ε / 2) (half_pos hε)).and
    (eventually_ne_atTop 0)).exists
  obtain ⟨S', hS', O', g, gJ, N, dj, fm, kn, nτ, hE⟩ :=
    ig p X c J S O Λ τ j hj0 cJ kJ ts on la ij rk τc τΛ
  have le : O'.toSubgroup ≤ O.toSubgroup := fun d hd => ((dj d).1 hd).1
  obtain ⟨-, -, -, -, ID, -⟩ := sm p X X.v y0 g0
  refine ⟨S', hS', O', le, g, gJ, N, fm, kn, nτ, fun e he => ?_⟩
  obtain ⟨e', ke', hd⟩ := hE _ he
  refine ⟨e', ke', fun s ξ ρ hρ hL => ?_⟩
  obtain ⟨ys, gs⟩ := exists_element_for_conjugate_value (X := X) s
  have c0 : Continuous (e.comp (Subgroup.inclusion le)) :=
    hL.1.comp (continuous_subtype_val.subtype_mk _)
  have h0 : IsLeadApproximation X.T (cv X s) X.D ζ (e.comp (Subgroup.inclusion le)) ξ ρ :=
    leafData_restrict_open_subgroup z O.isOpen' sm gs O'.isOpen' (fun a => ⟨le a.2, rfl⟩) hL
  obtain ⟨f, cf, hf⟩ := g2_div (e := e' * (e.comp (Subgroup.inclusion le))⁻¹)
    (ke'.2.1.mul c0.inv) ((Module.finrank ℤ_[p] Λ - 1) * j) (fun d => by
      have h5 := hd d (le d.2)
      have e5 : ((e' * (e.comp (Subgroup.inclusion le))⁻¹) d).toAdd
          = (e' d).toAdd - (toAdd ∘ e) ⟨d, le d.2⟩ := by
        simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, toAdd_mul, toAdd_inv, sub_eq_add_neg]
        rfl
      rw [e5]; exact h5)
  have he' : e' = e.comp (Subgroup.inclusion le) * f ^ p ^ ((Module.finrank ℤ_[p] Λ - 1) * j) := by
    rw [hf]; ext d; simp
  rw [he']
  refine is_mv z gs.1 cf _ (δ := ε / 2) (fun a ha => ?_) h0 (by linarith)
  obtain ⟨d, dJ, hS⟩ := on.2 s⁻¹ (Subgroup.mem_top _)
  have es : s = d⁻¹ * (s⁻¹ * d⁻¹)⁻¹ := by group
  have hDe : ∀ b, X.v (X.T.af d⁻¹ b) = X.v b := ID (JI (J.inv_mem dJ))
  have hcv : ∀ b, cv X s b = X.v (X.T.af (s⁻¹ * d⁻¹)⁻¹ b) := fun b => by
    rw [conjValuation_apply]; conv_lhs => rw [es]
    rw [towerAction_mul_apply, hDe]
  have hfx : X.T.af (s⁻¹ * d⁻¹)⁻¹ a ∈ fx (Qb p) X.T.af O'.toSubgroup :=
    (tower_mem_fixedField_iff X.T _ _).2 fun o ho => by
      have h1 := conj_mem_of_classesDivisibleByPow dj la ts.2.2.1 _ hS o ho
      have h2 := (tower_mem_fixedField_iff X.T _ _).1 ha _ h1
      rw [← towerAction_mul_apply]
      have e3 : o * (s⁻¹ * d⁻¹)⁻¹ = (s⁻¹ * d⁻¹)⁻¹ * ((s⁻¹ * d⁻¹) * o * (s⁻¹ * d⁻¹)⁻¹) := by group
      rw [e3, towerAction_mul_apply, h2]
  have h3 := hj _ dj _ hfx
  rw [hcv, hcv, map_mul, map_pow, map_natCast, ← H.derivation_action_comm₂]
  exact h3
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
