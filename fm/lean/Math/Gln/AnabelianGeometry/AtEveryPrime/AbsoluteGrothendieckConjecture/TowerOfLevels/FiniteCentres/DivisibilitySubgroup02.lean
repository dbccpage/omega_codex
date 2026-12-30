import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.DivisibilitySubgroup02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.BlockCompatibility


namespace AbsoluteGrothendieck.LevelTower.Fi
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Dc
variable {X : CtxAtEveryPrime p}

def isPadicOneParameterSubgroupAtEveryPrime (G : ℤ_[p] → X.F) : Prop := Continuous G ∧ ∀ a b, G (a + b) = G a * G b

theorem finiteCentre_nat_atEveryPrime {G : ℤ_[p] → X.F} (hG : isPadicOneParameterSubgroupAtEveryPrime G) (a : ℤ_[p]) (n : ℕ) : G (n * a) = G a ^ n := by
  induction n with
  | zero =>
    have := hG.2 0 0
    rw [add_zero] at this
    simpa using this
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hG.2, ih, pow_succ]

theorem finiteCentre_pow_atEveryPrime {G : ℤ_[p] → X.F} (hG : isPadicOneParameterSubgroupAtEveryPrime G) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {a : ℤ_[p]}
    (ha : G a ∈ V) (b : ℤ_[p]) : G (b * a) ∈ V := by
  refine PadicInt.denseRange_natCast.induction_on b ?_ fun n => ?_
  · exact (V.isClosed_of_isOpen hV).preimage (hG.1.comp (continuous_id.mul continuous_const))
  · rw [finiteCentre_nat_atEveryPrime hG]
    exact pow_mem ha n

theorem finiteCentre_pow_hom_atEveryPrime {G : ℤ_[p] → X.F} (hG : isPadicOneParameterSubgroupAtEveryPrime G) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {a : ℤ_[p]}
    (ha : G a ∈ V) {l : X.F → ℤ_[p]} (hl : IsHom p V l) (b : ℤ_[p]) : l (G (b * a)) = b * l (G a) := by
  refine PadicInt.denseRange_natCast.induction_on b ?_ fun n => ?_
  · exact isClosed_eq (hl.1.comp_continuous (hG.1.comp (continuous_id.mul continuous_const))
      fun b => finiteCentre_pow_atEveryPrime hG hV ha b) (continuous_id.mul continuous_const)
  · rw [finiteCentre_nat_atEveryPrime hG, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_pow₂ p hl ha]

theorem finiteCentre_cross_atEveryPrime {G : ℤ_[p] → X.F} (hG : isPadicOneParameterSubgroupAtEveryPrime G) (M : L0.ModAtEveryPrime X) {a b : ℤ_[p]} (ha : G a ∈ M.V) (hb : G b ∈ M.V)
    (i : Fin M.h) : b * M.ab (G a) i = a * M.ab (G b) i := by
  rw [← finiteCentre_pow_hom_atEveryPrime hG M.ex.1 ha (genusZero_isHom_ab_coord_atEveryPrime M i), ← finiteCentre_pow_hom_atEveryPrime hG M.ex.1 hb (genusZero_isHom_ab_coord_atEveryPrime M i), mul_comm]

theorem cross_form_atEveryPrime {G : ℤ_[p] → X.F} (hG : isPadicOneParameterSubgroupAtEveryPrime G) (M : L0.ModAtEveryPrime X) {a b : ℤ_[p]} (ha : G a ∈ M.V)
    (hb : G b ∈ M.V) (c : Fin M.h → ℂ_[p]) :
    GaussFieldAbelConverse.zc p b * form c (M.ab (G a)) = GaussFieldAbelConverse.zc p a * form c (M.ab (G b)) := by
  simp only [form, Finset.mul_sum, ← mul_assoc, ← map_mul, finiteCentre_cross_atEveryPrime hG M ha hb]

theorem finiteCentre_ex_atEveryPrime (X : CtxAtEveryPrime p) : ∃ e : Fin X.n → ℤ_[p] → X.F, (∀ c t, isPadicOneParameterSubgroupAtEveryPrime fun b => t * e c b * t⁻¹) ∧
    ∀ c t d, d ∈ Cyc (t * X.x c * t⁻¹) → ∃ b, d = t * e c b * t⁻¹ := by
  choose e he h1 _ using X.hyp.2.2
  have hc : ∀ c t, Continuous fun b : ℤ_[p] => t * e c (Multiplicative.ofAdd b) * t⁻¹ := fun c t =>
    (continuous_const.mul ((he c).comp continuous_ofAdd)).mul continuous_const
  refine ⟨fun c b => e c (Multiplicative.ofAdd b), fun c t => ⟨hc c t, fun a b => by
    simp [ofAdd_add, mul_assoc]⟩, fun c t d hd => ?_⟩
  have hcl : IsClosed (Set.range fun b : ℤ_[p] => t * e c (Multiplicative.ofAdd b) * t⁻¹) :=
    (isCompact_range (hc c t)).isClosed
  obtain ⟨b, hb⟩ := closure_minimal (t := Set.range fun b : ℤ_[p] => t * e c (Multiplicative.ofAdd b) * t⁻¹)
    (by
      rintro _ ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      simp only [conj_zpow, ← h1, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]) hcl hd
  exact ⟨b, hb.symm⟩

theorem finiteCentre_cos_atEveryPrime {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    ∃ S : Set X.F, S.Finite ∧ ∀ t, ∃ t0 ∈ S, ∃ v ∈ V, t = v * t0 := by
  have : Finite (X.F ⧸ V) := V.quotient_finite_of_isOpen hV
  refine ⟨Set.range fun q : X.F ⧸ V => (q.out)⁻¹, Set.finite_range _, fun t => ?_⟩
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul V t⁻¹
  exact ⟨_, ⟨(t⁻¹ : X.F), rfl⟩, v, v.2, by simp [hv]⟩

theorem finiteCentre_mv_atEveryPrime (M : L0.ModAtEveryPrime X) {v : X.F} (hv : v ∈ M.V) (t g : X.F) :
    (v * t * g * (v * t)⁻¹ ∈ M.V ↔ t * g * t⁻¹ ∈ M.V) ∧
      (t * g * t⁻¹ ∈ M.V → M.ab (v * t * g * (v * t)⁻¹) = M.ab (t * g * t⁻¹)) := by
  have e : v * t * g * (v * t)⁻¹ = v * (t * g * t⁻¹) * v⁻¹ := by simp [mul_assoc]
  rw [e]
  exact ⟨by rw [Subgroup.mul_mem_cancel_right _ (inv_mem hv), Subgroup.mul_mem_cancel_left _ hv],
    fun h => mod_ab_conj_of_mem_atEveryPrime M hv h⟩

theorem finiteCentre_del_atEveryPrime (e : Fin X.n → ℤ_[p] → X.F) (M : L0.ModAtEveryPrime X) : ∃ δ : ℝ, 0 < δ ∧ ∀ c t,
    (∃ b, t * e c b * t⁻¹ ∈ M.V ∧ M.ab (t * e c b * t⁻¹) ≠ 0) →
      ∃ b i, t * e c b * t⁻¹ ∈ M.V ∧ δ ≤ ‖M.ab (t * e c b * t⁻¹) i‖ := by
  obtain ⟨S, hS, hs⟩ := finiteCentre_cos_atEveryPrime M.ex.1
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c, ∀ t ∈ S, (∃ b, t * e c b * t⁻¹ ∈ M.V ∧ M.ab (t * e c b * t⁻¹) ≠ 0) →
      ∃ b i, t * e c b * t⁻¹ ∈ M.V ∧ δ ≤ ‖M.ab (t * e c b * t⁻¹) i‖ := by
    refine eventually_all.2 fun c => (eventually_all_finite hS).2 fun t _ => ?_
    by_cases h : ∃ b, t * e c b * t⁻¹ ∈ M.V ∧ M.ab (t * e c b * t⁻¹) ≠ 0
    · obtain ⟨b, hb, h0⟩ := h
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
      exact ((eventually_le_nhds (norm_pos_iff.2 hi)).filter_mono nhdsWithin_le_nhds).mono
        fun δ hδ _ => ⟨b, i, hb, hδ⟩
    · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨δ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨δ, h2, fun c t ⟨b, hb, h0⟩ => ?_⟩
  obtain ⟨t0, ht0, v, hv, rfl⟩ := hs t
  have hb' := (finiteCentre_mv_atEveryPrime M hv t0 _).1.1 hb
  obtain ⟨b', i, h3, h4⟩ := h1 c t0 ht0 ⟨b, hb', by rwa [(finiteCentre_mv_atEveryPrime M hv t0 _).2 hb'] at h0⟩
  exact ⟨b', i, (finiteCentre_mv_atEveryPrime M hv t0 _).1.2 h3, by rwa [(finiteCentre_mv_atEveryPrime M hv t0 _).2 h3]⟩

theorem exists_open_subgroup_dvd_ab_coord_atEveryPrime (M : L0.ModAtEveryPrime X) (i : Fin M.h) {α : ℤ_[p]} (hα : α ≠ 0) : ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧
    ∀ v ∈ W, α ∣ M.ab v i := by
  have hl := genusZero_isHom_ab_coord_atEveryPrime M i
  let W : Subgroup X.F :=
    { carrier := {v | v ∈ M.V ∧ ‖M.ab v i‖ ≤ ‖α‖}
      one_mem' := ⟨one_mem _, by simp [mod_ab_one_eq_zero_atEveryPrime]⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [mod_ab_mul_of_mem_atEveryPrime M ha.1 hb.1]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        rw [show M.ab a⁻¹ i = _ from AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_inv₃ p hl ha.1, norm_neg]
        exact ha.2⟩ }
  refine ⟨W, ?_, fun v hv => finiteCentre_dvd hα hv.2⟩
  · have := hl.1.isOpen_inter_preimage M.ex.1
      (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (norm_ne_zero_iff.2 hα))
    convert this using 1
    ext v
    simp [W]

end

end AbsoluteGrothendieck.LevelTower.Fi
