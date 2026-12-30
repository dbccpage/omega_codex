import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.TelescopedSections
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.ThetaRatioRational

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem infinite_places_off_thetaVanishing (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (D : C.Dv) (x₁ x₂ x₃ : T.M)
    (h₁ : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + x₁) ≠ 0)
    (h₂ : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + x₂) ≠ 0)
    (h₃ : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + x₃) ≠ 0) :
    {V : C.CurvePlace₂ | D V = 0 ∧ V ∉ ThetaVanishingPlaces C T π x₁ ∧ V ∉ ThetaVanishingPlaces C T π x₂ ∧
      V ∉ ThetaVanishingPlaces C T π x₃}.Infinite := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hinf : Infinite C.CurvePlace₂ := (PadicSections.V.CBaseT_base Ω C.F hC.1).2.2.2.2.1
  obtain ⟨V₁, y₁, hV₁, n₁⟩ := h₁
  obtain ⟨V₂, y₂, hV₂, n₂⟩ := h₂
  obtain ⟨V₃, y₃, hV₃, n₃⟩ := h₃
  have hF : ((D.support : Set C.CurvePlace₂) ∪ ThetaVanishingPlaces C T π x₁ ∪ ThetaVanishingPlaces C T π x₂ ∪
      ThetaVanishingPlaces C T π x₃).Finite :=
    (((D.support.finite_toSet).union
      (thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ x₁ V₁ y₁ hV₁ n₁)).union
      (thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ x₂ V₂ y₂ hV₂ n₂)).union
      (thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ x₃ V₃ y₃ hV₃ n₃)
  refine hF.infinite_compl.mono ?_
  intro V hV
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, Finset.mem_coe, Finsupp.mem_support_iff,
    not_not] at hV
  exact ⟨hV.1.1.1, hV.1.1.2, hV.1.2, hV.2⟩

theorem exists_telescoped_section_succ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {a : T.M} (fa : T.IsFixedOverSubfield L a)
    {D : C.Dv} {e : T.M → C.F} {c : C.CurvePlace₂ → T.M → Ωˣ} (he : Kvc C T π a D e c)
    (heL : ∀ b, T.IsFixedOverSubfield L b → e b ∈ C.FunctionSubfieldOver L) (j : ℕ) {ej : T.M → C.F}
    (hej : Kvc C T π (j • a) (j • D) ej (c ^ j)) (hejL : ∀ b, T.IsFixedOverSubfield L b → ej b ∈ C.FunctionSubfieldOver L) :
    ∃ e' : T.M → C.F, Kvc C T π ((j + 1) • a) ((j + 1) • D) e' (c ^ (j + 1)) ∧
      ∀ b, T.IsFixedOverSubfield L b → e' b ∈ C.FunctionSubfieldOver L := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨e'', he''⟩ := thetaPullback_add_holds p K k Ω hp hU C hC h T hT π hπ (j • a) a (j • D) D ej e
    (c ^ j) c hej he
  rw [succ_nsmul, succ_nsmul, pow_succ]
  refine ⟨fun b => if T.IsFixedOverSubfield L b ∧ ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) = 0
    then 0 else e'' b, ?_, ?_⟩
  · intro V y b τ hV hτ hθ
    dsimp only
    rw [if_neg (fun hc => hθ (hc.2 V y hV))]
    exact he'' V y b τ hV hτ hθ
  intro b fb
  dsimp only
  split_ifs with hc
  · exact (C.FunctionSubfieldOver L).zero_mem
  have hex : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + b) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hc ⟨fb, hn⟩
  obtain ⟨V₀, y₀, hV₀, hθ₀⟩ := hex
  have hk0L : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  obtain ⟨b₁, hb₁k, hb₁⟩ := exists_rational_forall_theta_add_ne_zero p K k Ω hp hU C hC h T hT π hπ
    {y₀, y₀ + j • a, y₀ + (j • a + a)}
  have g1 : T.ϑ (y₀ + b₁) ≠ 0 := hb₁ _ (by simp)
  have g2 : T.ϑ (y₀ + (j • a + b₁)) ≠ 0 := by rw [← add_assoc]; exact hb₁ _ (by simp)
  have g3 : T.ϑ (y₀ + (j • a + a + b₁)) ≠ 0 := by rw [← add_assoc]; exact hb₁ _ (by simp)
  have fb₁ : T.IsFixedOverSubfield L b₁ := fixed_of_fixed_baseField hk0L hb₁k
  have fja : T.IsFixedOverSubfield L (j • a) := fixedPoint_nsmul T L a j fa
  have fA : T.IsFixedOverSubfield L (j • a + a) := fixed_point_add fja fa
  have hrep : ∀ V : C.CurvePlace₂, ∃ y, π V = ZarhinThetaJacobians.cl T y := fun V => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
    exact ⟨y, hy.symm⟩
  have hD0 : ∀ V : C.CurvePlace₂, D V = 0 → (j • D + D) V = 0 ∧ (j • D) V = 0 := by
    intro V hV
    simp [Finsupp.add_apply, Finsupp.smul_apply, hV]
  have i1 : e'' b₁ = ej b₁ * e (j • a + b₁) := by
    refine eq_of_values_eq_on_infinite p K k Ω hp hU C hC
      (infinite_places_off_thetaVanishing p K k Ω hp hU C hC h T hT π hπ D b₁ (j • a + b₁) (j • a + a + b₁)
        ⟨V₀, y₀, hV₀, g1⟩ ⟨V₀, y₀, hV₀, g2⟩ ⟨V₀, y₀, hV₀, g3⟩) ?_
    rintro V ⟨hDV, nb1, nb2, nb3⟩
    obtain ⟨y, hy⟩ := hrep V
    have z1 : T.ϑ (y + b₁) ≠ 0 := fun hz => nb1 ⟨y, hy, hz⟩
    have z2 : T.ϑ (y + (j • a + b₁)) ≠ 0 := fun hz => nb2 ⟨y, hy, hz⟩
    have k1 := value_eq_mul_theta_ratio p K k Ω hp hU C hC T π he'' (hD0 V hDV).1 hy z1
    have k2 := value_eq_mul_theta_ratio p K k Ω hp hU C hC T π hej (hD0 V hDV).2 hy z1
    have k3 := value_eq_mul_theta_ratio p K k Ω hp hU C hC T π he hDV hy z2
    refine ⟨k1.1, V.1.mul_mem _ _ k2.1 k3.1, ?_⟩
    rw [value_mul_of_regular p K k Ω hp hU C hC V k2.1 k3.1, k1.2, k2.2, k3.2]
    have t1 : y + (j • a + a) + b₁ = y + a + (j • a + b₁) := by abel
    have t2 : y + j • a + b₁ = y + (j • a + b₁) := add_assoc _ _ _
    rw [t1, t2, Pi.mul_apply, Pi.mul_apply, Units.val_mul]
    field_simp

  obtain ⟨φ, hφ⟩ := exists_placeValue_eq_thetaRatio p K k Ω hp hU C hC h T hT π hπ (j • a + a + b) b₁ b (j • a + a + b₁)
    (by abel) ⟨V₀, y₀, hV₀, mul_ne_zero hθ₀ g3⟩
  have φL : φ ∈ C.FunctionSubfieldOver L := mem_functionsOver_of_theta_ratio p K k Ω hp hU C hC h T hT π hπ hL (j • a + a) b b₁ fA fb fb₁ φ
    ⟨V₀, y₀, hV₀, mul_ne_zero hθ₀ g3⟩ hφ
  have i2 : e'' b = e'' b₁ * φ := by
    refine eq_of_values_eq_on_infinite p K k Ω hp hU C hC
      (infinite_places_off_thetaVanishing p K k Ω hp hU C hC h T hT π hπ D b b₁ (j • a + a + b₁)
        ⟨V₀, y₀, hV₀, hθ₀⟩ ⟨V₀, y₀, hV₀, g1⟩ ⟨V₀, y₀, hV₀, g3⟩) ?_
    rintro V ⟨hDV, nb1, nb2, nb3⟩
    obtain ⟨y, hy⟩ := hrep V
    have z1 : T.ϑ (y + b) ≠ 0 := fun hz => nb1 ⟨y, hy, hz⟩
    have z2 : T.ϑ (y + b₁) ≠ 0 := fun hz => nb2 ⟨y, hy, hz⟩
    have z3 : T.ϑ (y + (j • a + a + b₁)) ≠ 0 := fun hz => nb3 ⟨y, hy, hz⟩
    have k1 := value_eq_mul_theta_ratio p K k Ω hp hU C hC T π he'' (hD0 V hDV).1 hy z1
    have k2 := value_eq_mul_theta_ratio p K k Ω hp hU C hC T π he'' (hD0 V hDV).1 hy z2
    have k3 := hφ V y hy (mul_ne_zero z1 z3)
    refine ⟨k1.1, V.1.mul_mem _ _ k2.1 k3.1, ?_⟩
    rw [value_mul_of_regular p K k Ω hp hU C hC V k2.1 k3.1, k1.2, k2.2, k3.2]
    have t1 : y + (j • a + a) + b = y + (j • a + a + b) := add_assoc _ _ _
    have t2 : y + (j • a + a) + b₁ = y + (j • a + a + b₁) := add_assoc _ _ _
    rw [t1, t2]
    field_simp
  rw [i2, i1]
  exact (C.FunctionSubfieldOver L).mul_mem ((C.FunctionSubfieldOver L).mul_mem (hejL b₁ fb₁) (heL _ (fixed_point_add fja fb₁))) φL

theorem exists_rational_sections_nsmul (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {a : T.M} (fa : T.IsFixedOverSubfield L a)
    {D : C.Dv} {e : T.M → C.F} {c : C.CurvePlace₂ → T.M → Ωˣ} (he : Kvc C T π a D e c)
    (heL : ∀ b, T.IsFixedOverSubfield L b → e b ∈ C.FunctionSubfieldOver L) (j : ℕ) (hj : 1 ≤ j) :
    ∃ e' : T.M → C.F, Kvc C T π (j • a) (j • D) e' (c ^ j) ∧ ∀ b, T.IsFixedOverSubfield L b → e' b ∈ C.FunctionSubfieldOver L := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨e, by rw [one_nsmul, one_nsmul, pow_one]; exact he, heL⟩
  | succ j _ ih =>
    obtain ⟨ej, hej, hejL⟩ := ih
    exact exists_telescoped_section_succ p K k Ω hp hU C hC h T hT π hπ hL fa he heL j hej hejL

theorem telescopedSectionsRational_holds : TelescopedSectionsRational := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hG L hL hG2 a D e₁ e₂ c₁ c₂ hgen fa hk₁ hk₂ hFL
  obtain ⟨e₁', h₁, h₁L⟩ := exists_rational_sections_nsmul p K k Ω hp hU C₁ hS.1 h T hT S.π₁ hS.2.2.1 hL fa hk₁
    (fun b hb => (hFL b hb).1) p hp.one_lt.le
  obtain ⟨e₂', h₂, h₂L⟩ := exists_rational_sections_nsmul p K k Ω hp hU C₂ hS.2.1 h T hT S.π₂ hS.2.2.2.1 hL fa hk₂
    (fun b hb => (hFL b hb).2) p hp.one_lt.le
  exact ⟨e₁', e₂', h₁, h₂, fun b hb => ⟨h₁L b hb, h₂L b hb⟩⟩

end PadicSections.G.Mv
