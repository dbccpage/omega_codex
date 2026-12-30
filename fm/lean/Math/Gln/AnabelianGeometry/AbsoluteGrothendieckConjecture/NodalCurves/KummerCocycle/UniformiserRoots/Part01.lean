import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.Congruences

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

omit [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] in
theorem galois_fixes_const (δ : GaM M) (c : Qb p) :
    δ (algebraMap (Qb p) (AlgebraicClosure M) c) = algebraMap (Qb p) (AlgebraicClosure M) c := by
  rw [IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M), AlgEquiv.commutes]

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem exists_normalised_uniformiser_root (hP : ProP p F) (π : GaM M →* F) (hc : Continuous π) (hs : Function.Surjective π)
    (V : Place (Qb p) M) {O : ValuationSubring (AlgebraicClosure M)}
    (hO : O.comap (algebraMap M (AlgebraicClosure M)) = V.1) {t : M} (ht : IsUnif V t) {γ : GaM M}
    (hγ : stabilisesValuationRing O γ) (m : ℕ) {N : Subgroup F} (hNo : IsOpen (N : Set F)) (hNn : N.Normal)
    (hγN : π γ ^ (p ^ m) ∉ N) :
    ∃ r : AlgebraicClosure M, r ≠ 0 ∧ (∀ δ : GaM M, π δ = 1 → δ r = r) ∧
      congruentToConstant O (r ^ (p ^ m) / algebraMap M (AlgebraicClosure M) t) (1 : Qb p) := by
  have hp : p.Prime := Fact.out
  have hk := algebraMap_const_mem_of_comap_eq₂ V hO
  obtain ⟨r, hr0, hrf, hrv⟩ := exists_valuation_pow_eq_uniformiser hP π hc hs V hO ht hγ m hNo hNn hγN
  set T := algebraMap M (AlgebraicClosure M) t
  have hT0 : T ≠ 0 := (map_ne_zero _).2 ht.1
  have hu : O.valuation (r ^ (p ^ m) / T) = 1 := by
    rw [map_div₀, map_pow, hrv, div_self ((Valuation.ne_zero_iff _).2 hT0)]
  obtain ⟨c, hc0, hcu⟩ := exists_ne_zero_congruentToConstant V hO hu
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.pos m)
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_pos hp.pos m).ne'] at hc'
    exact hc0 hc'.symm
  refine ⟨r / algebraMap (Qb p) _ c', div_ne_zero hr0 ((map_ne_zero _).2 hc'0), fun δ hδ => ?_, ?_⟩
  · rw [map_div₀, hrf δ hδ, galois_fixes_const]
  · have e : (r / algebraMap (Qb p) _ c') ^ (p ^ m) / T = (r ^ (p ^ m) / T) / algebraMap (Qb p) _ c := by
      rw [div_pow, ← map_pow, hc']
      ring
    rw [e]
    have := congruentToConstant_div hk hc0 hcu (eq_cst c)
    rwa [div_self hc0] at this

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
