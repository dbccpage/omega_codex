import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.Tower

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0
noncomputable section

section V
variable {L K : Type} [Field L] [Field K] (f : L →+* K) (O : ValuationSubring K)

theorem valuation_map_le_iff_comap_valuation_le (a b : L) :
    O.valuation (f a) ≤ O.valuation (f b) ↔ (O.comap f).valuation a ≤ (O.comap f).valuation b := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, map_eq_zero]
  · have hb' : f b ≠ 0 := by simpa using hb
    have h1 : 0 < O.valuation (f b) := by
      rw [zero_lt_iff, Ne, Valuation.zero_iff]; exact hb'
    have h2 : 0 < (O.comap f).valuation b := by
      rw [zero_lt_iff, Ne, Valuation.zero_iff]; exact hb
    rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
      map_div₀]

theorem valuation_map_lt_one_iff_comap_valuation_lt_one (a : L) : O.valuation (f a) < 1 ↔ (O.comap f).valuation a < 1 := by
  have := valuation_map_le_iff_comap_valuation_le f O 1 a
  rw [map_one, map_one, map_one] at this
  rw [← not_le, ← not_le, this]
end V

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F}
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [IsGalois M Ω] {π : (Ω ≃ₐ[M] Ω) →* F}
  {s : G1 →* RingAut Ω} {S : Finset (Place (Qb p) M)}
  (hp : p ≠ 2) (hF : ProP p F) (hA : CurveSurfaceGroup.Act p ρ1 ρ) (hs : CurveSurfaceGroup.Sec p M s) (hc : CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1)
  (hG : CurveSurfaceGroup.Grp p S π)

theorem M_iff (z : kernelFixedField π) :
    z ∈ (kernelFieldTower hp hF hA hs hc hG).M ⊤ ↔ ∃ m : M, algebraMap M (kernelFixedField π) m = z := by
  constructor
  · intro hz
    have h1 : (z : Ω) ∈ (⊥ : IntermediateField M Ω) := by
      rw [InfiniteGalois.mem_bot_iff_fixed]
      intro γ
      have := congrArg Subtype.val (hz (π γ) ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩)
      have e2 := kernelFieldTower_a hp hF hA hs hc hG (π γ) z
      rw [e2, inl_val hs hc hG] at this
      rw [← apply_eq_of_mem_kernelFixedField_of_map_eq π (kernelQuotientLift_pi hG.2.1 (π γ)) z.2]
      exact this
    obtain ⟨m, hm⟩ := IntermediateField.mem_bot.1 h1
    exact ⟨m, Subtype.ext hm⟩
  · rintro ⟨m, rfl⟩ d _
    rw [kernelFieldTower_a hp hF hA hs hc hG d]
    apply Subtype.ext
    exact (inl_val hs hc hG d (algebraMap M _ m)).trans (AlgEquiv.commutes _ m)

def kernelTowerBaseMap : M →ₗ[RatFunc (Qb p)] (kernelFieldTower hp hF hA hs hc hG).M ⊤ where
  toFun m := ⟨algebraMap M (kernelFixedField π) m, (M_iff hp hF hA hs hc hG _).2 ⟨m, rfl⟩⟩
  map_add' a b := Subtype.ext (map_add _ a b)
  map_smul' c m := by
    apply Subtype.ext
    show algebraMap M (kernelFixedField π) (c • m) = algebraMap (RatFunc (Qb p)) (kernelFixedField π) c * algebraMap M (kernelFixedField π) m
    rw [Algebra.smul_def, map_mul]
    rfl

theorem finrank_kernelFieldTower_top : Module.finrank (RatFunc (Qb p)) ((kernelFieldTower hp hF hA hs hc hG).M ⊤) =
    Module.finrank (RatFunc (Qb p)) M := by
  have hb : Function.Bijective (kernelTowerBaseMap hp hF hA hs hc hG) := by
    refine ⟨fun a b h => (algebraMap M (kernelFixedField π)).injective (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨m, hm⟩ := (M_iff hp hF hA hs hc hG z.1).1 z.2
    exact ⟨m, Subtype.ext hm⟩
  exact (LinearEquiv.ofBijective _ hb).finrank_eq.symm

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
