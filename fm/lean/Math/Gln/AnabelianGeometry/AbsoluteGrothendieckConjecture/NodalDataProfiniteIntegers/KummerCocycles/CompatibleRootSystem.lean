import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.UniformiserRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.RatioExponents

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]

theorem exists_compatibleRootsModUnits_in_tower (π : GaM M →* F) (hc : Continuous π) (V : Place (Qb p) M) {O : ValuationSubring (AlgebraicClosure M)}
    (hO : O.comap (algebraMap M (AlgebraicClosure M)) = V.1) {t : M} (ht : IsUnif V t) {γ : GaM M}
    (hγ : stabilisesValuationRing O γ) (hf : ProfinitePowInjective (π γ)) :
    ∃ r : ℕ+ → AlgebraicClosure M, (∀ (m : ℕ+) (δ : GaM M), π δ = 1 → δ (r m) = r m) ∧
      compatibleRootsModUnits p O (algebraMap M (AlgebraicClosure M) t) r := by
  have hk := algebraMap_const_mem_of_comap_eq₂ V hO
  obtain ⟨ρ, h1, h2⟩ := exists_compatible_roots (algebraMap M (AlgebraicClosure M) t)
  have hT0 : ρ 1 ≠ 0 := h1 ▸ (map_ne_zero _).2 ht.1
  have h3 : ∀ m : ℕ+, ρ m ^ (m : ℕ) = ρ 1 := fun m => by rw [← h2 1 m, one_mul]
  have hA : ∀ m : ℕ+, ∃ r : AlgebraicClosure M, r ≠ 0 ∧ (∀ δ : GaM M, π δ = 1 → δ r = r) ∧
      congruentToConstant O (r / ρ m) (1 : Qb p) := by
    intro m
    obtain ⟨r, hr0, hrf, hrv⟩ := exists_fixed_root_valuation_pow_eq π hc V hO ht hγ hf m
    have hu : O.valuation ((r / ρ m) ^ (m : ℕ)) = 1 := by
      rw [div_pow, h3, map_div₀, map_pow, hrv, ← h1, div_self ((Valuation.ne_zero_iff _).2 hT0)]
    obtain ⟨c, hc0, hcu⟩ := exists_ne_zero_congruentToConstant V hO (valuation_eq_one_of_pow₂ m.pos.ne' hu)
    refine ⟨r / algebraMap (Qb p) _ c, div_ne_zero hr0 ((map_ne_zero _).2 hc0), fun δ hδ => ?_, ?_⟩
    · rw [map_div₀, hrf δ hδ, galois_fixes_const]
    · have := congruentToConstant_div hk hc0 hcu (eq_cst c)
      rwa [div_self hc0, div_right_comm] at this
  choose r r0 r1 r2 using hA
  refine ⟨r, r1, fun m => ⟨r0 m, ?_, fun m' => ?_⟩⟩
  · have := congruentToConstant_pow hk (r2 m) m
    rwa [one_pow, div_pow, h3, h1] at this
  · have := congruentToConstant_div hk one_ne_zero (congruentToConstant_pow hk (r2 (m * m')) m') (r2 m)
    have h4 : ρ m ≠ 0 := fun h0 => hT0 (by rw [← h3 m, h0, zero_pow m.pos.ne'])
    rwa [one_pow, div_one, div_pow, h2, div_div_div_cancel_right₀ h4] at this

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
