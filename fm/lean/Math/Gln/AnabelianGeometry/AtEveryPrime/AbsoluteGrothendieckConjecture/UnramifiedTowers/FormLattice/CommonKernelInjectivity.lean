import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormLattice.CommonKernelInjectivity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightVectors

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F} {h : ℕ}
  {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]} {f : Fin h → V → ℂ_[p]} {k : Fin h → ℤ}

theorem exists_expansion_weight_one_of_ker_atEveryPrime (hT : TateTwistNoInvariantsAtEveryPrime p) (hp : 2 ≤ p) (hV : IsOpen (V : Set F))
    (hP : Pair p ρ V act ab) (hk : ∀ i, WtA p (acW p ρ V) act.G (k i) (f i))
    (hli : LinearIndependent ℂ_[p] f)
    (hspan : Submodule.span ℂ_[p] (Set.range f) = LinearMap.range (ht_L p V ab))
    {φ : V → ℂ_[p]} (hφ : φ ∈ HomsOfWeight₂ p ρ V 1) (hker : ∀ v : V, ab (v : F) = 0 → φ v = 0) :
    ∃ c : Fin h → ℂ_[p], φ = ∑ i, c i • f i ∧ ∀ i, k i = 0 → c i = 0 := by
  obtain ⟨H, hHo, hH0, hEig⟩ := hφ
  obtain ⟨l, hl⟩ := ht_factor hV hP.2.2.1 hP.2.2.2.1 hEig.1 hker
  have hmem : φ ∈ Submodule.span ℂ_[p] (Set.range f) := by
    rw [hspan]; exact ⟨l, funext fun v => (hl v).symm⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
  refine ⟨c, hc.symm, fun i hi => ?_⟩
  have hH'o : IsOpen ((H ⊓ act.G : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hHo.inter act.G_open
  have hW : WtA p (acW p ρ V) (H ⊓ act.G) 1 (∑ i, c i • f i) := by
    rw [hc]
    exact weightVector_of_eigenvector p ρ (inf_le_left.trans hH0) (fun σ hσ => hP.2.1 σ (Subgroup.mem_inf.mp hσ).2)
      ⟨hEig.1, fun σ hσ => hEig.2 σ (Subgroup.mem_inf.mp hσ).1⟩
  exact weight_zero_coeff_eq_zero_of_weight_one_atEveryPrime p hT hp (acW p ρ V) hH'o f k (fun j => weightVector_mono_subgroup p inf_le_right (hk j)) hli c
    hW i hi

theorem eq_zero_of_weight_one_components_zero_atEveryPrime (hT : TateTwistNoInvariantsAtEveryPrime p) (hp : 2 ≤ p) (hV : IsOpen (V : Set F))
    (hP : Pair p ρ V act ab) {Φ : Set (V → ℂ_[p])} (hΦ : Φ ⊆ HomsOfWeight₂ p ρ V 1)
    (hF : ∀ v : V, ab (v : F) = 0 ↔ ∀ φ ∈ Φ, φ v = 0)
    (hk : ∀ i, WtA p (acW p ρ V) act.G (k i) (f i))
    (hk01 : ∀ i, k i = 0 ∨ k i = 1) (hli : LinearIndependent ℂ_[p] f)
    (hspan : Submodule.span ℂ_[p] (Set.range f) = LinearMap.range (ht_L p V ab))
    {g : Fin h → Fin h → ℂ_[p]} (hfg : ∀ i, f i = ht_L p V ab (g i)) (a : padicRationalSpace p h)
    (ha : ∀ i, k i = 1 → ht_C (g i) a = 0) : a = 0 := by
  have hint : ∀ v : V, (∀ i, k i = 1 → ht_L p V ab (g i) v = 0) → ab (v : F) = 0 := by
    intro v hv
    refine (hF v).mpr fun φ hφ => ?_
    obtain ⟨c, rfl, hc0⟩ := exists_expansion_weight_one_of_ker_atEveryPrime hT hp hV hP hk hli hspan (hΦ hφ) fun u hu => (hF u).mp hu φ hφ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hk01 i with h0 | h1
    · rw [hc0 i h0, zero_mul]
    · rw [hfg i, hv i h1, mul_zero]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ j, ‖a j‖) hp1
  have hb : ∀ j, ‖(p : ℚ_[p]) ^ N * a j‖ ≤ 1 := by
    intro j
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    have := (Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (Finset.mem_univ j)).trans hN.le
    calc ((p : ℝ) ^ N)⁻¹ * ‖a j‖ ≤ ((p : ℝ) ^ N)⁻¹ * (p : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨v, hv, hab⟩ := hP.2.2.2.1 (fun j => ⟨(p : ℚ_[p]) ^ N * a j, hb j⟩)
  have hcast : (fun j => ((ab v j : ℤ_[p]) : ℚ_[p])) = ((p : ℚ_[p]) ^ N) • a := by
    funext j; rw [hab]; rfl
  have h0 := hint ⟨v, hv⟩ fun i hi => by
    rw [← ht_C_cast]
    change ht_C (g i) (fun j => ((ab v j : ℤ_[p]) : ℚ_[p])) = 0
    rw [hcast, ht_C_smul, ha i hi, mul_zero]
  funext j
  have := congrFun h0 j
  change ab v j = 0 at this
  rw [hab] at this
  have h2 : (p : ℚ_[p]) ^ N * a j = 0 := congrArg Subtype.val this
  exact (mul_eq_zero.mp h2).resolve_left
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice
