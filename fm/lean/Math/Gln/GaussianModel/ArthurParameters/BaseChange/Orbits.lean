import Gln.GaussianModel.ArthurParameters.BaseChange.EqualTraces

set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option linter.unusedSectionVars false
namespace ArthurParameters.Change
open MeasureTheory Filter Topology Arithmetic
open scoped Pointwise
variable {A A' : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A] [MeasurableSpace A] [BorelSpace A] [LocallyCompactSpace A]
  [SecondCountableTopology A] [Group A'] [TopologicalSpace A'] [IsTopologicalGroup A'] {Λ' : Subgroup A'} [DiscreteTopology Λ'] {j : A →* A'}

theorem Level.proj_ne_zero {R H : Type} [Group R] [TopologicalSpace R] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (S : Level A R)
    (π : A →* H ≃ₗᵢ[ℂ] H) [IsCont π] {x} (ne : x ≠ 0) (near : ∀ k ∈ S.K, ‖π k x - x‖ ≤ ‖x‖ / 2) : proj π S.K x ≠ 0 := fun e => by
  have : SecondCountableTopology S.K := inferInstanceAs (SecondCountableTopology (S.K : Set A))
  let κ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts S.K)
  have : IsProbabilityMeasure κ := ⟨Measure.haarMeasure_self⟩
  have fix : ∫ k : S.K, π k x ∂κ ∈ fixed π S.K := fun k m => ((π k).toLinearIsometry.integral_comp_comm _).symm.trans
    (by simpa using integral_mul_left_eq_self (μ := κ) (π · x) ⟨k, m⟩)
  have a := norm_integral_le_of_norm_le_const (μ := κ) (.of_forall fun k => near k k.2)
  rw [integral_sub (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)) (integrable_const x)] at a
  have b := norm_sub_sq (𝕜 := ℂ) (∫ k : S.K, π k x ∂κ) x
  rw [(Submodule.starProjection_apply_eq_zero_iff _).1 e _ fix] at b
  simp only [integral_const, probReal_univ, one_smul, map_zero] at a b
  nlinarith [norm_pos_iff.2 ne, norm_nonneg (∫ k : S.K, π k x ∂κ - x), sq_nonneg ‖∫ k : S.K, π k x ∂κ‖]

def Orbit.IsCompact (O : Orbit j Λ') : Prop := ∃ Z : Set A, _root_.IsCompact Z ∧ ∀ x : A ⧸ O.Λ, ∃ z ∈ Z, ↑z = x

theorem Orbit.IsCompact.proper {O : Orbit j Λ'} (h : O.IsCompact) (f : A ⧸ O.Λ → ℝ) : Proper f := fun _ =>
  let ⟨Z, k, h⟩ := h; ⟨_, ⟨Z, 1, 0, k, fun _ => ⟨{((1 : A) : A ⧸ O.Λ)}, by simp, rfl⟩⟩, fun _ x _ => by simpa using h x⟩

theorem Orbit.IsCompact.not_null {O : Orbit j Λ'} [(lift O.μ).IsMulRightInvariant] (h : O.IsCompact) {φ} (s : IsSmooth (regular A O.μ) φ) (one : ∀ k, ‖φ k‖ = 1) :
    ¬IsNull φ := fun null => by
  obtain ⟨Z, k, h⟩ := h
  have := s.escapes null (fun k => (one k).le) (k.image QuotientGroup.continuous_mk)
  simp [Set.eq_univ_of_forall (s := QuotientGroup.mk '' Z) h, ← Lp.enorm_def, ← ofReal_norm, one] at this

open Classical in
theorem Orbit.exists_others (O : Orbit j Λ') [(lift O.μ).IsMulRightInvariant] (cont : Continuous j) (inj : Function.Injective j) (emb : O.emb.Injective)
    {Y : Set (A' ⧸ Λ')} (stable : ∀ g x, j g • x ∈ Y ↔ x ∈ Y) (sub : ∀ x, O.emb x ∈ Y) {s : Finset _} {Z} (k : _root_.IsCompact Z)
    (cover : ∀ y ∈ Y, y ∈ Set.range O.emb ∨ ∃ x ∈ s, ∃ z ∈ Z, j z • x = y) : ∃ (J : Type) (_ : Fintype J) (P : J → Orbit j Λ'), (∀ i, (P i).IsCompact) ∧
      Set.BijOn (fun p : Σ i, A ⧸ (Option.elim' O P i).Λ => (Option.elim' O P p.1).emb p.2) .univ Y := by
  have orbit (y) : ∃ P : Orbit j Λ', y ∈ Y → y ∉ Set.range O.emb → P.IsCompact ∧ P.emb.Injective ∧ ∀ g : A, P.emb g = j g • y := by
    by_cases h : y ∈ Y ∧ y ∉ Set.range O.emb
    swap; exact ⟨O, by tauto⟩
    let _ := MulAction.compHom (A' ⧸ Λ') j
    let Λ := MulAction.stabilizer A y
    have : DiscreteTopology Λ := .of_continuous_injective (f := fun g : Λ => (⟨y.out⁻¹ * (j g * y.out),
      QuotientGroup.eq.1 (y.out_eq'.trans ((MulAction.Quotient.mk_smul_out Λ' (j g) y).trans g.2).symm)⟩ : Λ')) (by fun_prop) fun _ => by simp [inj.eq_iff]
    let _ := _root_.borel (A ⧸ Λ)
    have : BorelSpace (A ⧸ Λ) := ⟨rfl⟩
    obtain ⟨W, k, onto⟩ : ∃ W : Set A, _root_.IsCompact W ∧ ∀ x : A ⧸ Λ, ∃ z ∈ W, ↑z = x := by
      refine ⟨_, k.mul (s.finite_toSet.image (Function.invFun (j · • y))).isCompact, QuotientGroup.forall_mk.2 fun g => ?_⟩
      obtain ⟨x, e⟩ | ⟨x, m, z, p, e⟩ := cover _ ((stable g y).2 h.1)
      · exact (h.2 ⟨g⁻¹ • x, by simp [O.emb_smul, e]⟩).elim
      refine ⟨_, Set.mul_mem_mul p ⟨x, m, rfl⟩, MulAction.injective_ofQuotientStabilizer A y ((mul_smul z _ y).trans (.trans (congrArg _ ?_) e))⟩
      exact Function.invFun_eq (f := (j · • y)) ⟨z⁻¹ * g, by simp [mul_smul, ← e]⟩
    obtain ⟨μ, _, _⟩ := exists_measure (Λ := Λ) (lift O.μ) (measurable_one.indicator k.inv.measurableSet)
      ((lintegral_indicator_one k.inv.measurableSet).trans_lt k.inv.measure_lt_top) fun g =>
        let ⟨z, m, e⟩ := onto (g⁻¹ : A); le_trans (by simp [m]) (ENNReal.le_tsum ⟨_, QuotientGroup.eq.1 e⟩)
    exact ⟨⟨Λ, μ, MulAction.ofQuotientStabilizer A y, MulAction.ofQuotientStabilizer_smul A y⟩, fun _ _ =>
      ⟨⟨W, k, onto⟩, MulAction.injective_ofQuotientStabilizer A y, fun _ => rfl⟩⟩
  choose P compact embs eq using orbit
  obtain ⟨t, ⟨good, all⟩, min⟩ := exists_minimal_of_wellFoundedLT (fun t : Finset _ => (∀ x ∈ t, x ∈ Y ∧ x ∉ Set.range O.emb) ∧
      ∀ y ∈ Y, y ∉ Set.range O.emb → ∃ x ∈ t, ∃ g, j g • x = y) ⟨{x ∈ s | x ∈ Y ∧ x ∉ Set.range O.emb}, fun _ m => (Finset.mem_filter.1 m).2, fun y m out => by
    obtain ⟨x, p, z, -, rfl⟩ := (cover y m).resolve_left out
    exact ⟨x, Finset.mem_filter.2 ⟨p, (stable ..).1 m, fun ⟨_, e⟩ => out ⟨_, e ▸ O.emb_smul ..⟩⟩, z, rfl⟩⟩
  replace eq (x : t) := eq x (good x x.2).1 (good x x.2).2
  have apart (x) (i : t) (y) : O.emb x ≠ (P i).emb y := fun e => (good i i.2).2 ⟨y.out⁻¹ • x, by rw [O.emb_smul, map_inv, inv_smul_eq_iff, ← eq, e, QuotientGroup.out_eq']⟩
  refine ⟨t, inferInstance, (P ·), fun x => compact x (good x x.2).1 (good x x.2).2, ?_, ?_, fun y m => ?_⟩
  · rintro ⟨_ | i, x⟩ -
    · exact sub x
    induction x using QuotientGroup.induction_on with | H g => exact Set.mem_of_eq_of_mem (eq i g) ((stable ..).2 (good i i.2).1)
  · rintro ⟨_ | i, x⟩ - ⟨_ | l, y⟩ - e
    · exact congrArg _ (emb e)
    · exact (apart _ _ _ e).elim
    · exact (apart _ _ _ e.symm).elim
    obtain rfl : i = l := Subtype.ext <| by_contra fun ne => t.notMem_erase l.1 <| min ⟨fun x m => good x (t.erase_subset _ m), fun z m out => by
      obtain ⟨z, m, g, rfl⟩ := all z m out
      obtain rfl | other := eq_or_ne z l
      swap; exact ⟨z, by simp [*], g, rfl⟩
      induction x using QuotientGroup.induction_on with | H a
      induction y using QuotientGroup.induction_on with | H b
      exact ⟨i, Finset.mem_erase.2 ⟨ne, i.2⟩, g * b⁻¹ * a, by simp [mul_smul, (eq i a).symm.trans (e.trans (eq l b))]⟩⟩ (t.erase_subset _) l.2
    exact congrArg _ (embs i (good i i.2).1 (good i i.2).2 e)
  obtain ⟨x, e⟩ | out := _root_.em (y ∈ Set.range O.emb)
  · exact ⟨⟨none, x⟩, trivial, e⟩
  obtain ⟨x, p, g, rfl⟩ := all y m out
  exact ⟨⟨some ⟨x, p⟩, g⟩, trivial, eq _ g⟩

end ArthurParameters.Change
