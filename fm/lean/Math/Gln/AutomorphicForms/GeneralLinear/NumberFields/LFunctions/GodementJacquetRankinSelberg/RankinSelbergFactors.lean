import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.LocalComponentStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.EqualityOfIntegrals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.UnconditionalFactors

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.Main.Top
namespace RankinSelbergComponentFactors
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {n j : ℕ} {μ : Measure (v.adicCompletion K)} {ψ : AddChar (v.adicCompletion K) ℂ}

theorem ker {D} (hD : IsDif D) (y : v.adicCompletion K) : (∀ x, ‖x‖ ≤ 1 → psi (ev v (x * y)) = 1) ↔ ‖y‖ ≤ ‖pv v D.val‖ := by
  have c := EpsilonFactors₂.Loc.chr (v := v) hD
  refine ⟨fun h => not_lt.1 fun h' => ?_, fun h x hx => c.one _ ((norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hx).trans h))⟩
  obtain ⟨x, a, b⟩ := c.non y h'
  exact b (mul_comm x y ▸ h x a)
theorem standard (v : Pl K) : ∃ μ ψ, IsStandard (v := v) μ ψ := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨_, ⟨μ, _⟩, h⟩ := s_GodementJacquet_St_lcF K v
  obtain ⟨h0, hs, -⟩ := h μ ‹_›
  have c := EpsilonFactors₂.Loc.chr (v := v) hD
  have e : {x : v.adicCompletion K | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by ext; simp
  have b : 0 < μ.real {x | ‖x‖ ≤ 1} := by
    rw [e]; exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ one_pos).ne' (isCompact_closedBall _ _).measure_lt_top.ne
  have r := Real.sqrt_pos.2 c.pos
  refine ⟨ENNReal.ofReal (μ.real {x | ‖x‖ ≤ 1} * √‖pv v D.val‖)⁻¹ • μ, ⟨fun x => psi (ev v x), c.one 0 (by simp), c.add⟩, fun _ => rfl,
    Units.mk0 _ (norm_pos_iff.1 c.pos), .smul _ (ENNReal.ofReal_pos.2 (inv_pos.2 (mul_pos b r))).ne' ENNReal.ofReal_ne_top, ?_, fun _ => (adelic_analysis_additive_character K).2.1 _, ker hD, fun a => ?_⟩
  · by_contra! h
    refine (Metric.measure_ball_pos μ 0 one_pos).ne' (measure_mono_null (fun x hx => by_contra fun x0 => ?_) h0)
    exact (h (Units.mk0 x x0)).not_gt (mem_ball_zero_iff.1 hx)
  · have a0 := norm_pos_iff.2 a.ne_zero
    have := congrArg (fun m : Measure _ => m.real {x | ‖x‖ ≤ 1}) (hs _ (inv_ne_zero a.ne_zero))
    rw [map_measureReal_apply (measurable_const_mul _) (e ▸ measurableSet_closedBall)] at this
    simp only [Set.preimage_setOf_eq, norm_mul, norm_inv, inv_mul_le_one₀ a0, inv_inv, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal a0.le] at this
    rw [measureReal_ennreal_smul_apply, this, ENNReal.toReal_ofReal (by positivity), Units.val_mk0]
    field_simp
theorem over_eq {δ} (hψ : ∀ x, ψ x = psi (ev v x)) (S : WeightedShifting.IsSelfDual μ ψ δ) {D} (hD : IsDif D) : overSelfDual μ D n = 1 := by
  have k (y : v.adicCompletion K) : ‖y‖ ≤ ‖δ.val‖ ↔ ‖y‖ ≤ ‖pv v D.val‖ := by rw [← S.ker, ← ker hD]; simp only [hψ]
  have := S.ball 1
  rw [Units.val_one, norm_one] at this
  rw [overSelfDual, this, le_antisymm ((k _).2 le_rfl) ((k _).1 le_rfl), div_mul_cancel₀ _ (Real.sqrt_pos.2 (norm_pos_iff.2 δ.ne_zero)).ne', one_pow]

variable {β : Multiset ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem quot {Φ} {c W : GLv v n → ℂ} {F} (h : WeightedShifting.Equal μ Φ c j W) (hF : IsQuotient μ β Φ c F) : IsRankinQuotient μ β j W F := ⟨hF.1, by
  filter_upwards [h, (eventually_ge_atTop (((n : ℝ) + 1) / 2)).comap re] with s a b
  refine ⟨a.2.1, ?_⟩
  rw [(hF.2 s b).2, ← a.2.2]
  congr 2 with x
  exact (congrArg (· * _) (mul_comm _ _)).trans (mul_assoc _ _ _)⟩
theorem uniq {W : GLv v n → ℂ} {F F'} (h : IsRankinQuotient μ β j W F) (h' : IsRankinQuotient μ β j W F') : F = F' := by
  obtain ⟨σ, hσ⟩ := eventually_atTop.1 (eventually_comap.1 (h.2.and h'.2))
  exact (s_laurent K v).same σ _ h.1 _ h'.1 fun s hs => (hσ _ hs.le s rfl).1.2.trans (hσ _ hs.le s rfl).2.2.symm
theorem factor [μ.IsAddHaarMeasure] {C : Set (GLv v n → ℂ)} (L : IsLFactor C β) {W : V → GLv v n → ℂ} (add : ∀ x y, W (x + y) = fun g => W x g + W y g)
    (smul : ∀ (a : ℂ) x, W (a • x) = fun g => a * W x g) (h1 : ∀ x, ∃ Φ, WeightedShifting.IsTest Φ ∧ ∃ c ∈ C, WeightedShifting.Equal μ Φ c j (W x))
    (h2 : ∀ Φ, WeightedShifting.IsTest Φ → ∀ c ∈ C, ∃ x, WeightedShifting.Equal μ Φ c j (W x)) : IsRankinFactor μ β j W := by
  obtain ⟨ex, sp⟩ := L.2 μ
  have e x : ∃ F, IsRankinQuotient μ β j (W x) F := by
    obtain ⟨Φ, a, c, b, h⟩ := h1 x
    exact (ex Φ a c b).imp fun _ => quot h
  have sm (a : ℂ) x F (h : IsRankinQuotient μ β j (W x) F) : IsRankinQuotient μ β j (W (a • x)) (a • F) := ⟨(laurent v).smul_mem a h.1, h.2.mono fun s hs => by
    simp only [smul, WeightedShifting.rankin, Function.comp_def, WeightedShifting.IntegralFamiliesAgree.weighted_mul, integral_const_mul] at hs ⊢
    exact ⟨hs.1.const_mul a, by rw [Pi.smul_apply, hs.2, smul_eq_mul, mul_left_comm]⟩⟩
  refine ⟨e, fun F hF => ?_⟩
  rw [← sp] at hF
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨Φ, a, c, b, h⟩ := h
    exact (h2 Φ a c b).imp fun _ h' => quot h' h
  | zero => obtain ⟨F, h⟩ := e 0; exact ⟨_, zero_smul ℂ F ▸ sm 0 0 F h⟩
  | smul a F _ h => obtain ⟨x, h⟩ := h; exact ⟨_, sm a x F h⟩
  | add F F' _ _ h h' =>
    obtain ⟨x, h⟩ := h
    obtain ⟨y, h'⟩ := h'
    refine ⟨x + y, (laurent v).add_mem h.1 h'.1, (h.2.and h'.2).mono fun s ⟨a, b⟩ => ?_⟩
    simp only [add, WeightedShifting.rankin, Function.comp_def, WeightedShifting.IntegralFamiliesAgree.weighted_add] at a b ⊢
    exact ⟨a.1.add b.1, by rw [Pi.add_apply, a.2, b.2, integral_add a.1 b.1, mul_add]⟩

theorem generic {f : Form K} {π : Representation ℂ (GLv v f.n) V} {i} (hψ : ∀ x, ψ x = psi (ev v x)) (c : IsComponent f π i) : ∃ Λ, WeightedShifting.IsModel π ψ Λ := by
  have bc x : ∃ φ : AdelicBoundedContinuous K f.n, ⇑φ = i x := by
    by_cases h : x = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨h, -⟩ := c.cl x h
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨.ofNormedAddCommGroup _ h.cont C hC, rfl⟩
  choose b hb using bc
  have cu x (h : x ≠ 0) : IsCuspidalFunction₂ (b x) := hb x ▸ (adelicAnalysis_cusp_holds K _ _).1 (c.cl x h).1
  have C := s_Rw_St_co1 K f.n 1
  obtain ⟨L, L1, hL⟩ := C.clm 0
  obtain ⟨x₀, hx⟩ := Model.exists_ne c.irr
  obtain ⟨z, hz⟩ := Function.ne_iff.1 ((s_Rw_St_co4 K f.n 1 (b x₀) one_ne_zero (cu _ hx)).2 fun e => (c.cl _ hx).1.ne (by rw [← hb, e]; rfl))
  obtain ⟨g, h₀, hg, rfl⟩ : ∃ g h, gv v g = 1 ∧ z = g * finitePlaceEmbedding v h :=
    ⟨z * (finitePlaceEmbedding v (gv v z))⁻¹, gv v z, by rw [map_mul, map_inv, ((adelicAnalysis_aux_three_holds K f.n).jF v _).2.1, mul_inv_cancel], by rw [inv_mul_cancel_right]⟩
  let Λ : Module.Dual ℂ V := ⟨⟨fun x => L (b x) g, fun x y => by rw [show b (x + y) = b x + b y by ext; simp [hb]]; simp⟩,
    fun a x => by dsimp only; rw [show b (a • x) = a • b x by ext; simp [hb]]; simp⟩
  have hΛ h x : Λ (π h x) = co 1 0 (b x) (g * finitePlaceEmbedding v h) := by
    rw [← C.rt, hb, ← funext (c.comm h x), ← hb, ← hL]; rfl
  have adm := ((free K).1.adm f v V π i c).1
  refine ⟨Λ, adm.1, adm.2, fun u x hu => ?_, fun x h => ?_, fun x => ⟨‖L (b x)‖, 0, fun h => ?_⟩⟩
  · by_cases x0 : x = 0
    · simp [x0]
    have un : SymmetricFunctions.Uni u := fun a b h => by simpa using hu a b h
    obtain ⟨u1, u2⟩ := Proofs₂.LocalZetaIntegral.unipotent_localEmbedding₂ (adelic_analysis_basis_statement K) v un
    rw [hΛ, Comp.comm hg, ((s_Rw_St_co2 K f.n 1 (b x) (cu x x0).1 0).2.1) _ _ ⟨u1, fun a b h e => (u1 a b (by omega)).trans (if_neg e)⟩, u2, map_one, one_mul, hψ, ← hL]
    simp [SymmetricFunctions.sup, WeightedShifting.above, Λ]
  · let N : Subrepresentation π := ⟨⨅ h, LinearMap.ker (Λ ∘ₗ π h), fun k y hy => (Submodule.mem_iInf _).2 fun h => by
      simpa using (Submodule.mem_iInf _).1 hy (h * k)⟩
    rcases c.irr.eq_bot_or_eq_top N with e | e
    · have : x ∈ N.toSubmodule := (Submodule.mem_iInf _).2 fun k => congrFun h k
      rwa [e] at this
    · have : x₀ ∈ N.toSubmodule := by rw [e]; trivial
      exact absurd ((hΛ h₀ x₀).symm.trans ((Submodule.mem_iInf _).1 this h₀)) hz
  · rw [WeightedShifting.coef, hΛ, ← hL, pow_zero, mul_one]
    exact BoundedContinuousFunction.norm_coe_le_norm _ _
end RankinSelbergComponentFactors
open RankinSelbergComponentFactors

theorem s_rankin (h2 : WeightedShifting.TestFunctionProperties) (h12 : WeightedShifting.St_result) (K : Type) [Field K] [NumberField K] : St_rankin K := fun [_] => by
  refine ⟨fun v => ⟨standard v, ?_⟩, ?_⟩
  · rintro μ ψ f V _ _ π i ⟨hψ, δ, S⟩ c
    refine ⟨generic hψ c, fun Λ j M hj => ?_⟩
    have := (s_GodementJacquet_St_lcF K v).1
    have := S.haar
    have T : WeightedShifting.Tests f.n μ ψ δ := h2 _ μ ψ δ f.n S f.pos
    have L := (free K).2.cusp f v V π i c
    constructor
    · obtain ⟨a, b⟩ := h12 _ μ ψ δ S f.n j (f.n - 2 - j) V π Λ (by omega) M
      refine RankinSelbergComponentFactors.factor ((L _).1.2 rfl) (fun x y => by ext; simp [WeightedShifting.coef]) (fun a x => by ext; simp [WeightedShifting.coef]) (fun x => ?_) fun Φ h c hc => (b Φ h c hc).imp fun _ h => h.1
      obtain ⟨Φ, h, c, hc, e⟩ := a x
      exact ⟨Φ, h, c, hc, e.1⟩
    · obtain ⟨a, b⟩ := h12 _ μ ψ δ S f.n (f.n - 2 - j) j V π Λ (by omega) M
      refine RankinSelbergComponentFactors.factor ((L _).2.2 rfl) (fun x y => ?_) (fun a x => ?_) (fun x => ?_) fun Φ h c hc => ?_
      · ext g; simp only [WeightedShifting.dualWhittaker, WeightedShifting.extend]; split_ifs <;> simp [WeightedShifting.inverted, WeightedShifting.coef]
      · ext g; simp only [WeightedShifting.dualWhittaker, WeightedShifting.extend]; split_ifs <;> simp [WeightedShifting.inverted, WeightedShifting.coef]
      · obtain ⟨Φ, h, c, hc, e⟩ := a x
        exact ⟨_, (T.inversion Φ h).1, _, by simp only [dualCoeffs, WeightedShifting.inverted, Set.mem_setOf_eq, inv_inv]; exact hc, e.2⟩
      · obtain ⟨t, e⟩ := T.inversion (fun x => Φ (-x)) ⟨h.1.comp_continuous continuous_neg, h.2.comp_homeomorph (Homeomorph.neg _)⟩
        obtain ⟨x, -, hx⟩ := b _ t _ hc
        refine ⟨x, ?_⟩
        convert hx using 1
        · ext; simp [e]
        · ext; simp [WeightedShifting.inverted]
  · rintro E v μ ψ f V _ _ π i Λ j j' D x F F' ⟨hψ, δ, S⟩ c M hj hD hF hF' s
    have := (s_GodementJacquet_St_lcF K v).1
    have := S.haar
    obtain ⟨Φ, h, c', hc, e, e'⟩ := (h12 _ μ ψ δ S f.n j j' V π Λ hj M).1 x
    obtain ⟨G, G', a, b, eq⟩ := (E f v V π i c (EpsilonFactors₂.epsilonExponentAndRootNumber v f).1 (EpsilonFactors₂.epsilonExponentAndRootNumber v f).2).2 rfl μ D hD Φ h c' hc
    rw [show WeightedShifting.transform μ ψ Φ = transform μ Φ by ext; simp only [WeightedShifting.transform, hψ]; rfl] at e'
    rw [uniq hF (quot e a), uniq hF' (quot e' b), eq, over_eq hψ S hD]; simp

end GeneralLinearForms.GodementJacquetLocalFactors
