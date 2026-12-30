import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.WeightsPermuted

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Module Polynomial
open scoped commutatorElement
section
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]
theorem k1_sc {a b f : End K W} (h : f * b = a * f) (q : K[X]) : f * aeval b q = aeval a q * f := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, map_add, mul_add, add_mul, hq, hr]
  | monomial k c =>
    have : ∀ k : ℕ, f * b ^ k = a ^ k * f := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]
    rw [aeval_monomial, aeval_monomial, ← mul_assoc, ← Algebra.commutes, mul_assoc, this, ← mul_assoc]
theorem k1_ev [IsAlgClosed K] [FiniteDimensional K W] {g f : End K W} {l : K} (l0 : l ≠ 0) (f0 : f ≠ 0) (h : g * f = l • (f * g)) : ∃ c c', g.HasEigenvalue c ∧ g.HasEigenvalue c' ∧ c = l * c' := by
  have : Nontrivial W := by
    by_contra n
    rw [not_nontrivial_iff_subsingleton] at n
    exact f0 (LinearMap.ext fun v => Subsingleton.elim _ _)
  have e := k1_sc (a := g) (b := l • g) (f := f) (by rw [mul_smul_comm, h]) (minpoly K g)
  rw [minpoly.aeval, zero_mul] at e
  have nu : ¬ IsUnit (aeval (l • g) (minpoly K g)) := fun u => f0 (u.mul_left_eq_zero.1 e)
  have s := spectrum.map_polynomial_aeval_of_nonempty (l • g) (minpoly K g) (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K _)
  obtain ⟨x, hx, ex⟩ := s.le ((spectrum.zero_mem_iff K).2 nu)
  rw [show l • g = (Units.mk0 l l0) • g from rfl, spectrum.unit_smul_eq_smul] at hx
  obtain ⟨c', hc', rfl⟩ := hx
  exact ⟨_, c', End.hasEigenvalue_of_isRoot ex, .of_mem_spectrum hc', rfl⟩
end
theorem norm_ratio_sub_one_lt_one {p : ℕ} [Fact p.Prime] {c c' l : ℂ_[p]} (h : ‖c - 1‖ < 1) (h' : ‖c' - 1‖ < 1) (e : c = l * c') : ‖l - 1‖ < 1 := by
  have n1 : ‖c'‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := c' - 1) (y := 1) (by rw [norm_one]; exact h'.ne)
    rwa [sub_add_cancel, norm_one, max_eq_right h'.le] at this
  have c0 : c' ≠ 0 := fun z => by simp [z] at n1
  have : l - 1 = ((c - 1) - (c' - 1)) / c' := by rw [e]; field_simp; ring
  rw [this, norm_div, n1, div_one]
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h (by rwa [norm_neg]))
def k1A {K N W : Type} [Field K] [Group N] [AddCommGroup W] [Module K W] (τ : N →* End K W) : N →* End K (End K W) where
  toFun u := LinearMap.mulLeft K (τ u) ∘ₗ LinearMap.mulRight K (τ u⁻¹)
  map_one' := by ext f : 1; simp
  map_mul' u v := by ext f : 1; simp [mul_assoc]
theorem end_conj_action_apply {K N W : Type} [Field K] [Group N] [AddCommGroup W] [Module K W] (τ : N →* End K W) (u : N) (f : End K W) : k1A τ u f = τ u * f * τ u⁻¹ := by simp [k1A, mul_assoc]
theorem k1_holds : K1 := by
  intro p n _
  obtain ⟨m, m0, hm⟩ := ProPGrothendieck.CurveTowers.smoothVectorsLemma_of ProPGrothendieck.IR.projectivePGroupCommutingPowers_holds p (n * n)
  refine ⟨m * n.factorial, mul_ne_zero m0 n.factorial_ne_zero, ?_⟩
  intro N W _ _ _ _ τ U C s π πC hn hU ev hC idm cs cen u
  have ti : ∀ x : N, τ x * τ x⁻¹ = 1 := fun x => by rw [← map_mul, mul_inv_cancel, map_one]
  have ti' : ∀ x : N, τ x⁻¹ * τ x = 1 := fun x => by rw [← map_mul, inv_mul_cancel, map_one]
  have cmA : ∀ (x : N) (f : End ℂ_[p] W), Commute f (τ x) ↔ k1A τ x f = f := fun x f => by
    rw [end_conj_action_apply]
    refine ⟨fun h => by rw [← h.eq, mul_assoc, ti, mul_one], fun h => ?_⟩
    show f * τ x = τ x * f
    conv_lhs => rw [← h]
    rw [mul_assoc, ti', mul_one]
  have AC : ∀ (z : N), ∀ f ∈ C, k1A τ z f ∈ C := fun z f fC => by rw [end_conj_action_apply]; exact (hC f fC z).1
  have evA : ∀ x l, (k1A τ x).HasEigenvalue l → ‖l - 1‖ < 1 := fun x l hl => by
    obtain ⟨f, hf⟩ := hl.exists_hasEigenvector
    have e := hf.apply_eq_smul
    rw [end_conj_action_apply] at e
    have e2 : τ x * f = l • (f * τ x) := by rw [← smul_mul_assoc, ← e, mul_assoc, ti', mul_one]
    have l0 : l ≠ 0 := fun z => hf.2 (by
      rw [z, zero_smul] at e2
      have := congrArg (τ x⁻¹ * ·) e2
      simpa [← mul_assoc, ti'] using this)
    obtain ⟨c, c', h1, h2, e3⟩ := k1_ev l0 hf.2 e2
    exact norm_ratio_sub_one_lt_one (ev x c h1) (ev x c' h2) e3
  have fixC : ∀ f ∈ C, ∀ x ∈ ⁅Subgroup.closure (Set.range fun u : N => u ^ m), Subgroup.closure (Set.range fun u : N => u ^ m)⁆, k1A τ x f = f := fun f fC =>
    hm N (End ℂ_[p] W) (k1A τ) U f (by rw [Module.finrank_linearMap]; exact Nat.mul_le_mul hn hn) hU (fun x hx => (cmA x f).1 ((hC f fC x).2 hx)) evA _ rfl
  have xP : s ^ (m * n.factorial) ∈ Subgroup.closure (Set.range fun u : N => u ^ m) := Subgroup.subset_closure ⟨s ^ n.factorial, (pow_mul' s m n.factorial).symm⟩
  have uP : u ^ m ∈ Subgroup.closure (Set.range fun u : N => u ^ m) := Subgroup.subset_closure ⟨u, rfl⟩
  have yP : ∀ k : ℤ, (u ^ m) ^ k ∈ Subgroup.closure (Set.range fun u : N => u ^ m) := fun k => Subgroup.zpow_mem _ uP k
  have stab : ∀ z ∈ Subgroup.closure (Set.range fun u : N => u ^ m), ∀ f ∈ C, Commute f (τ (s ^ (m * n.factorial))) → Commute (k1A τ z f) (τ (s ^ (m * n.factorial))) := fun z zP f fC h => by
    rw [cmA] at h ⊢
    have e : s ^ (m * n.factorial) * z = ⁅s ^ (m * n.factorial), z⁆ * (z * s ^ (m * n.factorial)) := by simp [commutatorElement_def, mul_assoc]
    rw [← End.mul_apply, ← map_mul, e, map_mul, map_mul, End.mul_apply, End.mul_apply, h]
    exact fixC _ (AC z f fC) _ (Subgroup.commutator_mem_commutator xP zP)
  have hc : ∀ i : ℤ, Commute π (τ ((u ^ m) ^ i) * π * τ ((u ^ m) ^ (-i))) := fun i => by
    have h1 := stab _ (yP i) π πC (by rw [map_pow]; exact cs.pow_right _)
    have h2 := AC ((u ^ m) ^ i) π πC
    rw [end_conj_action_apply, ← zpow_neg] at h1 h2
    exact (cen _ h2 h1).symm
  have := k1_per τ (u ^ m) idm hn hc
  rwa [← pow_mul] at this
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
