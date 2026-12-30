import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.ValuesAtPlaces

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.OM
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_fixedField_top_iff_mem_adjoin_generator {X : Ctx p} {A : Arith X} (T : Pre0 A) {τ : T.M ⊤} (h : (Qb p)⟮τ⟯ = ⊤) (z : T.KK) :
    z ∈ T.M ⊤ ↔ z ∈ IntermediateField.adjoin (Qb p) {(τ : T.KK)} := by
  constructor
  · intro hz
    have h1 := IntermediateField.adjoin_map (Qb p) ({τ} : Set (T.M ⊤)) (IsScalarTower.toAlgHom (Qb p) (T.M ⊤) T.KK)
    rw [h, Set.image_singleton] at h1
    have h2 : z ∈ (⊤ : IntermediateField (Qb p) (T.M ⊤)).map (IsScalarTower.toAlgHom (Qb p) (T.M ⊤) T.KK) :=
      ⟨⟨z, hz⟩, IntermediateField.mem_top, rfl⟩
    rw [h1] at h2
    exact h2
  · intro hz
    have h1 : IntermediateField.adjoin (Qb p) {(τ : T.KK)} ≤ (T.M ⊤).restrictScalars (Qb p) :=
      IntermediateField.adjoin_simple_le_iff.2 τ.2
    exact h1 hz

theorem line_coordinate_statement_of_galoisTheory (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (hL : GaussPointLambdaExists p) (hC : Cus_Cut p) : Crd_Cut p := by
  intro X A T _ _ hn hF hD
  classical
  have hg0 : gen (Qb p) (T.M ⊤) = 0 := (w63_G0 (Qb p) (T.M ⊤)).2 (exists_adjoin_eq_top_fixedField_of_degF hG hO hL hC T hn hF hD)
  have hB := cuspBasePlace_injective T.toPre0 hF (cusp_generator_ne_one_of_two_le A hC (by omega)) (hC X A ⊤ isOpen_coe_top_subgroup).1
  obtain ⟨c0, c1, c2, h01, h02, h12⟩ : ∃ c0 c1 c2 : Fin X.n, c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩
  obtain ⟨τ, htop, hu0, hV, h1, h2⟩ := exists_generator_pole_zero_one_at_three_places hg0 _ _ _ (hB.ne h01) (hB.ne h02) (hB.ne h12)
  obtain ⟨la, hla⟩ := exists_unit_pw_canonicalCuspGenerator hG hL hC T hF (by omega)
  have hfix : ∀ f : ArithSemidirectProduct₂ A, fullLevelFieldAction T.toPre0 hF f τ = τ := fun f =>
    ringEquiv_apply_eq_self_of_preserves_three_places htop hu0 hV h1 h2 _ (fun c => ⟨_, fullLevelFieldAction_cst T.toPre0 hF f c⟩) (fullLevelFieldAction_B T.toPre0 hF f c0)
      (fullLevelFieldAction_B T.toPre0 hF f c1) (fullLevelFieldAction_B T.toPre0 hF f c2)
  obtain ⟨a, ha⟩ : ∃ a : Fin X.n → Qb p, ∀ c, c ≠ c0 →
      (cuspBasePlace T.toPre0 hF c).1.valuation (τ - algebraMap (Qb p) (T.M ⊤) (a c)) < 1 :=
    ⟨fun c => valueAtPlace₄ (cuspBasePlace T.toPre0 hF c) τ, fun c hc => valuation_sub_placeValue_lt_one₄ _ (hV _ (hB.ne hc))⟩
  refine ⟨τ, fun c => if c = c0 then none else some (a c), cuspGroupPlace T.toPre0 hF, canonicalCuspGenerator hG T.toPre0 hF, la, ?_,
    mem_fixedField_top_iff_mem_adjoin_generator T.toPre0 htop, fun e => congrArg Subtype.val (hfix e.1), ?_, ?_, ⟨c0, if_pos rfl⟩, ⟨c1, ?_⟩,
    fun c => ⟨cuspGroupPlace_spec T.toPre0 hF c, canonicalCuspGenerator_gen hG T.toPre0 hF c, hla c, ?_⟩⟩
  · exact fun h => transcendental_of_adjoin_simple_eq_top htop ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom (Qb p) (T.M ⊤) T.KK)
      Subtype.val_injective).1 h)
  · intro σ c b hb
    beta_reduce at hb
    by_cases hc : c = c0
    · rw [if_pos hc] at hb; exact absurd hb (by simp)
    rw [if_neg hc] at hb
    obtain rfl := Option.some.inj hb
    have h3 := (valuation_lt_one_iff_valuation_map_lt_one (fullLevelFieldAction T.toPre0 hF (SemidirectProduct.inr σ)).toRingHom _ _
      (fun z => (fullLevelFieldAction_B T.toPre0 hF (SemidirectProduct.inr σ) c z).symm) _).1 (ha c hc)
    have h4 : (fullLevelFieldAction T.toPre0 hF (SemidirectProduct.inr σ)).toRingHom (τ - algebraMap (Qb p) (T.M ⊤) (a c)) =
        τ - algebraMap (Qb p) (T.M ⊤) ((σ : padicAbsGaloisGroup p) (a c)) := by
      show fullLevelFieldAction T.toPre0 hF (SemidirectProduct.inr σ) _ = _
      rw [map_sub, hfix, fullLevelFieldAction_cst]; rfl
    rw [h4] at h3
    exact const_eq_of_valuation_sub_lt_one₄ _ h3 (ha c hc)
  · intro c c' h
    by_cases hc : c = c0 <;> by_cases hc' : c' = c0
    · rw [hc, hc']
    · simp [hc, hc'] at h
    · simp [hc, hc'] at h
    · simp only [if_neg hc, if_neg hc', Option.some.injEq] at h
      obtain ⟨Z, hZ⟩ := exists_unique_simple_zero_sub_const htop (a c)
      exact hB ((hZ _ (ha c hc)).1.trans (hZ _ (h ▸ ha c' hc')).1.symm)
  · show (if c1 = c0 then none else some (a c1)) = some 0
    rw [if_neg h01.symm, const_eq_of_valuation_sub_lt_one₄ _ (ha c1 h01.symm) (b := 0) (by rw [map_zero, sub_zero]; exact h1)]
  · show T.Par ⊤ _ (unK (τ : T.KK) (if c = c0 then none else some (a c)))
    by_cases hc : c = c0
    · rw [if_pos hc, hc]
      exact par_of_isUnif_fixedFieldPlace T.toPre0 ⊤ _ hu0
    · rw [if_neg hc]
      obtain ⟨Z, hZ⟩ := exists_unique_simple_zero_sub_const htop (a c)
      exact par_of_isUnif_fixedFieldPlace T.toPre0 ⊤ _ (hZ _ (ha c hc)).2

end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
