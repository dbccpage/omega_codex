import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.UniformiserRoots.Part01

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

def isUniformiserRootUpToUnit (π : GaM M →* F) (O : ValuationSubring (AlgebraicClosure M)) (t : M) (m : ℕ)
    (x : AlgebraicClosure M) : Prop :=
  x ≠ 0 ∧ (∀ δ : GaM M, π δ = 1 → δ x = x) ∧
    congruentToConstant O (x ^ (p ^ m) / algebraMap M (AlgebraicClosure M) t) (1 : Qb p)

theorem uniformiserRoot_succ_step (hP : ProP p F) (π : GaM M →* F) (hc : Continuous π) (hs : Function.Surjective π)
    (V : Place (Qb p) M) {O : ValuationSubring (AlgebraicClosure M)}
    (hO : O.comap (algebraMap M (AlgebraicClosure M)) = V.1) {t : M} (ht : IsUnif V t) {γ : GaM M}
    (hγ : stabilisesValuationRing O γ) (hnt : ∀ m : ℕ, π γ ^ (p ^ m) ≠ 1) (m : ℕ) (x : AlgebraicClosure M)
    (hx : isUniformiserRootUpToUnit (p := p) π O t m x) :
    ∃ y, isUniformiserRootUpToUnit (p := p) π O t (m + 1) y ∧ congruentToConstant O (y ^ p / x) (1 : Qb p) := by
  have hp : p.Prime := Fact.out
  have hk := algebraMap_const_mem_of_comap_eq₂ V hO
  obtain ⟨hx0, hxf, hx1⟩ := hx
  obtain ⟨N, hNo, hNn, hγN⟩ := exists_open_normal_not_mem (hnt (m + 1))
  obtain ⟨y0, hy00, hy0f, hy01⟩ := exists_normalised_uniformiser_root hP π hc hs V hO ht hγ (m + 1) hNo hNn hγN
  set T := algebraMap M (AlgebraicClosure M) t
  have hT0 : T ≠ 0 := (map_ne_zero _).2 ht.1
  set q := y0 ^ p / x
  have hq : congruentToConstant O (q ^ (p ^ m)) (1 : Qb p) := by
    have e : q ^ (p ^ m) = (y0 ^ (p ^ (m + 1)) / T) / (x ^ (p ^ m) / T) := by
      simp only [q]
      rw [div_div_div_cancel_right₀ hT0, div_pow, ← pow_mul, pow_succ']
    rw [e]
    have := congruentToConstant_div hk one_ne_zero hy01 hx1
    rwa [div_one] at this
  obtain ⟨c, hcn, hcq⟩ := exists_rootOfUnity_congruent_of_pow V hO (pow_ne_zero _ hp.ne_zero) hq
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.ne_zero)] at hcn
    exact zero_ne_one hcn
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ hp.pos
  have hη0 : η ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hη
    exact inv_ne_zero hc0 hη.symm
  set A := algebraMap (Qb p) (AlgebraicClosure M) η
  refine ⟨y0 * A, ⟨mul_ne_zero hy00 ((map_ne_zero _).2 hη0), fun δ hδ => ?_, ?_⟩, ?_⟩
  · rw [map_mul, hy0f δ hδ, galois_fixes_const]
  · have h1 : η ^ (p ^ (m + 1)) = 1 := by
      rw [pow_succ', pow_mul, hη, inv_pow, hcn, inv_one]
    have e : (y0 * A) ^ (p ^ (m + 1)) / T = (y0 ^ (p ^ (m + 1)) / T) * algebraMap (Qb p) _ (η ^ (p ^ (m + 1))) := by
      rw [map_pow]
      ring
    rw [e, h1, map_one, mul_one]
    exact hy01
  · have e : (y0 * A) ^ p / x = q * algebraMap (Qb p) _ c⁻¹ := by
      rw [← hη, map_pow]
      simp only [q, A]
      ring
    rw [e]
    have := congruentToConstant_mul hk hcq (eq_cst (L := AlgebraicClosure M) (O := O) c⁻¹)
    rwa [mul_inv_cancel₀ hc0] at this

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
