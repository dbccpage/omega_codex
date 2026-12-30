import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.OpenSubgroups
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.FixedFieldValuation.Discreteness
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.InertiaProjectiveLifting.Disc
variable {p}

theorem norm_add_lt_one_padicClosure {x y : Qb p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

theorem eq_one_of_pow_eq_one_of_norm_sub_one_lt_one {u : Qb p} {m : ℕ} (hm : ¬ p ∣ m) (hu : u ^ m = 1) (h1 : ‖u‖ = 1) (h : ‖u - 1‖ < 1) : u = 1 := by
  have key : ∀ n : ℕ, ‖u ^ n - 1‖ < 1 ∧ ‖∑ i ∈ Finset.range n, u ^ i - n‖ < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      constructor
      · have e : u ^ (n + 1) - 1 = u * (u ^ n - 1) + (u - 1) := by ring
        rw [e]
        exact norm_add_lt_one_padicClosure (by rw [norm_mul, h1, one_mul]; exact ih.1) h
      · have e : ∑ i ∈ Finset.range (n + 1), u ^ i - ((n + 1 : ℕ) : Qb p) =
            (∑ i ∈ Finset.range n, u ^ i - n) + (u ^ n - 1) := by
          rw [Finset.sum_range_succ]; push_cast; ring
        rw [e]
        exact norm_add_lt_one_padicClosure ih.2 ih.1
  by_contra hne
  have h0 : ∑ i ∈ Finset.range m, u ^ i = 0 := by
    have := geom_sum_mul u m
    rw [hu, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have h2 := (key m).2
  rw [h0, zero_sub, norm_neg] at h2
  have h3 := PadicAlgCl.norm_extends p (m : ℚ_[p])
  rw [map_natCast] at h3
  rw [h3] at h2
  exact hm (Padic.norm_natCast_lt_one_iff.1 h2)

theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one₁₀ {n : ℕ} : ∀ {ζ : Qb p}, ζ ^ p ^ n = 1 → ‖ζ - 1‖ < 1 := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero => intro ζ h; simp_all
  | succ n ih =>
    intro ζ h
    have h1 : ‖ζ‖ ^ p ^ (n + 1) = 1 := by rw [← norm_pow, h, norm_one]
    refine MultiplicativeFormalGroupLeaf₂.Res.frobenius_norm_sub_one_lt_one_of_pow_prime hp norm_natCast_prime_lt_one₃
      ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.ne_zero)).1 h1).le (ih ?_)
    rw [← pow_mul, ← pow_succ', h]

theorem mem_padicInertiaSubgroup_iff (σ : padicAbsGaloisGroup p) : σ ∈ padicInertiaSubgroup p ↔ ∀ z, ‖z‖ ≤ 1 → ‖σ z - z‖ < 1 := by
  constructor
  · intro hσ z hz
    have hs : ∀ y : Qb p, ‖y‖ < 1 → ‖σ y - y‖ < 1 := fun y hy =>
      (padicAlgebraicClosure_norm_sub_le_max _ _).trans_lt (max_lt (by rwa [isom_bar]) hy)
    rcases hz.lt_or_eq with h | h
    · exact hs z h
    · obtain ⟨a, ha, hza⟩ := exists_primeToPRootOfUnity_norm_sub_lt_one p z h
      have e : σ a = a := padicInertiaSubgroup_fix_K0 ⟨σ, hσ⟩ a (IntermediateField.subset_adjoin ℚ_[p] (padicPrimeToPRootsOfUnity p) ha)
      have := hs _ hza
      rwa [map_sub, e, sub_sub_sub_cancel_right] at this
  · intro h
    have hU : ∀ a ∈ padicPrimeToPRootsOfUnity p, σ a = a := by
      intro a ha
      have h1 := MultiplicativeFormalGroupLeaf₂.K0.norm_eq_one_of_mem_primeToPRootsOfUnity₂ ha
      have h0 : a ≠ 0 := by rintro rfl; simp at h1
      obtain ⟨m, -, hm, ham⟩ := ha
      refine (div_eq_one_iff_eq h0).1 (eq_one_of_pow_eq_one_of_norm_sub_one_lt_one hm ?_ ?_ ?_)
      · rw [div_pow, ← map_pow, ham, map_one, div_one]
      · rw [norm_div, isom_bar, h1, div_one]
      · rw [div_sub_one h0, norm_div, h1, div_one]
        exact h a h1.le
    have hle : maxUnramified p ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
      refine IntermediateField.adjoin_le_iff.2 fun a ha τ => ?_
      have : Subgroup.zpowers σ ≤ MulAction.stabilizer (padicAbsGaloisGroup p) a := Subgroup.zpowers_le_of_mem (hU a ha)
      exact this τ.2
    exact (IntermediateField.le_iff_le _ _).1 hle (Subgroup.mem_zpowers σ)

variable (p)
theorem ine_holds_inertia : PadicInertiaDescription p := by
  refine ⟨mem_padicInertiaSubgroup_iff, fun c => ?_⟩
  have hp : p.Prime := Fact.out
  obtain ⟨G, hG, hc⟩ := (openSubgroupsFiniteConstants_holds p).1 c
  by_contra hall
  push Not at hall
  obtain ⟨π, -, h0, h1, hπ⟩ := existsUniformizerFixedField_holds p (G.subgroupOf (padicInertiaSubgroup p)) (hG.preimage continuous_subtype_val)
  have hp0 : 0 < ‖(p : Qb p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp0 h1
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ (n + 1))
  have hq : 1 < p ^ (n + 1) := Nat.one_lt_pow (by omega) hp.one_lt
  have hb : ∀ μ ∈ primitiveRoots (p ^ (n + 1)) (Qb p), ‖1 - μ‖ ≤ ‖π‖ := by
    intro μ hμ
    rw [mem_primitiveRoots (by omega)] at hμ
    have hF : μ - 1 ∈ InertiaProjectiveLifting.InertiaFixedElements₂ p (G.subgroupOf (padicInertiaSubgroup p)) := by
      intro σ hσ
      have : Fact (1 < p ^ (n + 1)) := ⟨hq⟩
      rw [map_sub, map_one, padicCyclotomicChar_bar (n + 1) μ hμ.pow_eq_one, hall σ σ.2 ((hc _).1 hσ), Units.val_one, map_one,
        ZMod.val_one, pow_one]
    obtain ⟨j, hj⟩ := hπ _ hF (sub_ne_zero.2 (hμ.ne_one hq))
    have h2 := norm_sub_one_lt_one_of_pow_prime_pow_eq_one₁₀ hμ.pow_eq_one
    rw [norm_sub_rev, hj]
    rw [hj, zpow_lt_one_iff_right_of_lt_one₀ h0 h1] at h2
    simpa using zpow_le_zpow_right_of_le_one₀ h0 h1.le (show (1 : ℤ) ≤ j from h2)
  have e := Polynomial.eval_one_cyclotomic_prime_pow (R := Qb p) (p := p) n
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ, Polynomial.eval_prod] at e
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at e
  have h3 : ‖(p : Qb p)‖ ≤ ‖π‖ ^ Nat.totient (p ^ (n + 1)) := by
    rw [← e, norm_prod, ← hζ.card_primitiveRoots, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hb
  have h4 : n ≤ Nat.totient (p ^ (n + 1)) := by
    rw [Nat.totient_prime_pow_succ hp]
    have := Nat.lt_pow_self (n := n) hp.one_lt
    have h5 : 1 ≤ p - 1 := by have := hp.two_le; omega
    nlinarith
  exact absurd (h3.trans (pow_le_pow_of_le_one h0.le h1.le h4)) (not_le.2 hn)

end ProPGrothendieck
