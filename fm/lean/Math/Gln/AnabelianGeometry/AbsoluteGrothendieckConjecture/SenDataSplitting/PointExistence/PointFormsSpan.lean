import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.LinearForms

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem point_forms_span_and_separate (hD : Dim_Cut p) {X : Ctx p} {M : Mod X} (z : Pt M) :
    (∀ c' : Fin M.h → ℂ_[p], M.FormHasWeight 1 c' → c' ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
    ∀ b : M.B, (∀ j, form (z.c j) b = 0) → b = 0 := by
  obtain ⟨c, _, hc2, hc3, hc4⟩ := hD X M
  have hle : Submodule.span ℂ_[p] (Set.range z.c) ≤ Submodule.span ℂ_[p] (Set.range c) :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hc3 _ (z.c_wt j))
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card z.c_ind, finrank_span_eq_card hc2])
  refine ⟨fun c' hc' => by rw [heq]; exact hc3 c' hc', fun b hb => hc4 b fun k => ?_⟩
  have hk : c k ∈ Submodule.span ℂ_[p] (Set.range z.c) := by
    rw [heq]; exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp hk
  rw [← hμ, ← linearForm_toV_eq_form, linearForm_sum_smul]
  simp only [linearForm_toV_eq_form, hb, mul_zero, Finset.sum_const_zero]

theorem eq_zero_of_linearForm_eq_zero {n : ℕ} (l : Fin n → Fin h → ℂ_[p])
    (hb : ∀ b : Fin h → ℤ_[p], (∀ j, form (l j) b = 0) → b = 0)
    (a : padicRationalSpace p h) (ha : ∀ j, ht_C (l j) a = 0) : a = 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ i, ‖a i‖) hp1
  have hi : ∀ i, ‖(p : ℚ_[p]) ^ N * a i‖ ≤ 1 := by
    intro i
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    have h1 : ‖a i‖ ≤ ∑ i, ‖a i‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg (a i)) (Finset.mem_univ i)
    have h2 : (0 : ℝ) < (p : ℝ) ^ N := by positivity
    rw [inv_mul_le_iff₀ h2, mul_one]
    linarith
  set b : Fin h → ℤ_[p] := fun i => ⟨(p : ℚ_[p]) ^ N * a i, hi i⟩
  have hab : toV p b = ((p : ℚ_[p]) ^ N) • a := by funext i; rfl
  have hb0 := hb b fun j => by rw [← linearForm_toV_eq_form, hab, ht_C_smul, ha j, mul_zero]
  have hpN : ((p : ℚ_[p]) ^ N) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  funext i
  have hi' : (p : ℚ_[p]) ^ N * a i = 0 := by
    have := congrFun hab i
    rw [hb0] at this
    simpa [toV] using this.symm
  exact (mul_eq_zero.mp hi').resolve_left hpN

theorem form_mem_weight_one_of_equivariant {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)}
    {ρ : H0 →* MulAut F} {V : Subgroup F} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}
    (hP : Pair p ρ V act ab) (f : padicRationalSpace p h →+ ℂ_[p]) (hf : Continuous f)
    (hfe : ∀ σ ∈ act.G, ∀ a, f (act σ a) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • f a) :
    (fun v : V => form (fun i => f (Pi.single i 1)) (ab v)) ∈ HomsOfWeight₂ p ρ V 1 := by
  have e : (fun v : V => form (fun i => f (Pi.single i 1)) (ab v)) =
      fun v : V => f (toV p (ab v)) :=
    funext fun v => by rw [apply_eq_linearForm_single f hf, linearForm_toV_eq_form]
  have e2 : (fun v : V => form (fun i => f (Pi.single i 1)) (ab v)) =
      ht_L p V ab (fun i => f (Pi.single i 1)) := funext fun v => by
    rw [ht_L_apply, form]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (rankOneBaseCp p).ι (ab (v : F) k) = GaussFieldAbelConverse.zc p (ab (v : F) k) from AbsoluteGrothendieck.FreeProPHodgeTateWeights.padicIntToCp_eq_algebraMap p _]
    ring
  refine ⟨act.G, act.G_open, hP.1, by rw [e2]; exact ht_L_hom hP.2.2.1 _, fun σ hσ u hu => ?_⟩
  rw [e]
  have ht : toV p (ab (ρ σ (u : F))) = act σ (toV p (ab u)) :=
    funext fun i => hP.2.2.2.2 σ hσ u u.2 i
  show f (toV p (ab (ρ σ (u : F)))) = _ * (_ • f (toV p (ab u)))
  rw [ht, hfe σ hσ, zpow_one]

end
end AbsoluteGrothendieck.W71.Ex
