import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Basic
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

namespace FiniteVectorTypes
open Polynomial
section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem quot {C : Type} [CommRing C] [Algebra ℂ C] (I : Ideal C) {a b : C} (c : ℂ) (ha : ∃ p ≠ 0, aeval (R := ℂ) a p ∈ I) (hb : ∃ p ≠ 0, aeval (R := ℂ) b p ∈ I) :
    ∃ p ≠ 0, aeval (R := ℂ) (a + c • b) p ∈ I := by
  have h : ∀ (x : C) (p : ℂ[X]), aeval x p ∈ I ↔ aeval (Ideal.Quotient.mkₐ ℂ I x) p = 0 := fun x p => by
    rw [aeval_algHom_apply]; exact Ideal.Quotient.eq_zero_iff_mem.symm
  simp only [h, map_add, map_smul] at *
  exact ((IsAlgebraic.isIntegral ha).add ((IsAlgebraic.isIntegral hb).smul c)).isAlgebraic
open scoped IsMulCommutative in
theorem poly_add {A B : Module.End ℂ V} (h : Commute A B) (c : ℂ) {v : V} (ha : ∃ p ≠ 0, aeval (R := ℂ) A p v = 0) (hb : ∃ p ≠ 0, aeval (R := ℂ) B p v = 0) :
    ∃ p ≠ 0, aeval (R := ℂ) (A + c • B) p v = 0 := by
  let C := Algebra.adjoin ℂ {A, B}
  have : IsMulCommutative C := Algebra.isMulCommutative_adjoin ℂ (Set.pairwise_pair.2 fun _ => ⟨h, h.symm⟩)
  have t : ∀ (x : C) (p : ℂ[X]), aeval x p ∈ Ideal.torsionOf C V v ↔ aeval x.1 p v = 0 := fun x p => by
    rw [Ideal.mem_torsionOf_iff, show aeval x.1 p = (aeval x p).1 from aeval_algHom_apply C.val x p]; rfl
  have := quot (Ideal.torsionOf C V v) (a := ⟨A, Algebra.subset_adjoin (by simp)⟩) (b := ⟨B, Algebra.subset_adjoin (by simp)⟩) c
  simp only [t] at this
  exact this ha hb
theorem poly_fin (W : Submodule ℂ V) [FiniteDimensional ℂ W] (f : ℕ → V) (h : ∀ m, f m ∈ W) :
    ∃ p ≠ (0 : ℂ[X]), (p.sum fun m c => c • f m) = 0 := by
  let T : ℂ[X] →ₗ[ℂ] W := Polynomial.lsum fun m => LinearMap.toSpanSingleton ℂ W ⟨f m, h m⟩
  have : LinearMap.ker T ≠ ⊥ := fun z => Polynomial.not_finite (R := ℂ) (Module.Finite.of_injective T (LinearMap.ker_eq_bot.1 z))
  obtain ⟨p, hp, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  exact ⟨p, n, by simpa [T, Polynomial.sum] using congrArg Subtype.val (LinearMap.mem_ker.1 hp)⟩
theorem range_fin {W Z : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ W]
    (f : V →ₗ[ℂ] W) (g : V →ₗ[ℂ] Z) (h : LinearMap.ker f ≤ LinearMap.ker g) : FiniteDimensional ℂ (LinearMap.range g) := by
  have : FiniteDimensional ℂ (V ⧸ LinearMap.ker f) := f.quotKerEquivRange.symm.finiteDimensional
  rw [← Submodule.range_liftQ _ g h]; infer_instance
theorem type {Γ : Type} [Monoid Γ] (π : Γ →* Module.End ℂ V) (v : V) [FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun κ => π κ v))] :
    ∃ (d : ℕ) (ρ : Γ →* Matrix (Fin d) (Fin d) ℂ), ∀ c : Γ →₀ ℂ, (c.sum fun κ a => a • ρ κ) = 0 → (c.sum fun κ a => a • π κ v) = 0 := by
  set W := Submodule.span ℂ (Set.range fun κ => π κ v)
  let π' := Representation.subrepresentation π W fun κ => Submodule.span_le.2 (by
    rintro _ ⟨κ', rfl⟩; exact Submodule.subset_span ⟨κ * κ', by simp⟩)
  let t := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ W)
  refine ⟨Module.finrank ℂ W, (t : _ →* _).comp π', fun c hc => ?_⟩
  have : (c.sum fun κ a => a • π' κ) = 0 := t.injective (by simpa [Finsupp.sum] using hc)
  have := congrArg (fun T : Module.End ℂ W => (T ⟨v, Submodule.subset_span ⟨1, by simp⟩⟩).1) this
  simpa [Finsupp.sum, π'] using this
end

variable (k n) in
def rep : unitary (Lie k n) →* Module.End ℂ (G k n → ℂ) where
  toFun κ := LinearMap.funLeft ℂ ℂ (· * maximalCompactInclusion κ)
  map_one' := LinearMap.ext fun φ => by change R (maximalCompactInclusion 1) φ = φ; rw [maximalCompactInclusion, map_one, map_one, R_one]
  map_mul' a b := LinearMap.ext fun φ => by change R _ φ = R _ (R _ φ); rw [R_R, maximalCompactInclusion_mul]
variable (k n) in
def alg := MonoidAlgebra.lift ℂ _ _ (rep k n)
theorem alg_apply (c) (φ : G k n → ℂ) : alg k n c φ = c.coeff.sum fun κ a => a • R (maximalCompactInclusion κ) φ := by
  simp only [alg, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]; rfl
variable {d : ℕ} (ρ : unitary (Lie k n) →* Matrix (Fin d) (Fin d) ℂ)
theorem hasUnitaryGroupType_iff (φ : G k n → ℂ) : HasUnitaryGroupType ρ φ ↔ ∀ c, MonoidAlgebra.lift ℂ _ _ ρ c = 0 → alg k n c φ = 0 := by
  simp only [alg_apply, MonoidAlgebra.lift_apply]
  exact ⟨fun h c => h c.coeff, fun h c => h ⟨c⟩⟩

theorem skew (h2 : St_gen k n) (h3 : St_lie k n) {X : Lie k n} (hX : star X = -X) : ∃ c, ∀ φ, IsSmoothWithLevel φ → HasUnitaryGroupType ρ φ → D X φ = alg k n c φ := by
  let F : MonoidAlgebra ℂ (unitary (Lie k n)) →ₗ[ℂ] {φ // IsSmoothWithLevel φ ∧ HasUnitaryGroupType ρ φ} × G k n → ℂ :=
    { toFun := fun c z => alg k n c z.1.1 z.2
      map_add' := fun a b => by simp only [map_add]; rfl
      map_smul' := fun a b => by simp only [map_smul]; rfl }
  have := range_fin (MonoidAlgebra.lift ℂ _ _ ρ).toLinearMap F fun c hc => funext fun z => congrFun ((hasUnitaryGroupType_iff ρ _).1 z.1.2.2 c hc) z.2
  have m : ∀ t : ℝ, (fun z : {φ // IsSmoothWithLevel φ ∧ HasUnitaryGroupType ρ φ} × G k n => z.1.1 (z.2 * ex (t • X))) ∈ LinearMap.range F := fun t => by
    obtain ⟨κ, h⟩ := (h2.2.1 (t • X)).2.2.2 (by rw [star_smul, hX, star_trivial, smul_neg])
    refine ⟨MonoidAlgebra.of ℂ _ κ, funext fun z => ?_⟩
    change alg k n _ z.1.1 z.2 = _
    rw [alg, MonoidAlgebra.lift_of, h]; rfl
  obtain ⟨c, hc⟩ := closedF (LinearMap.range F) (l := 𝓝[≠] (0 : ℝ)) (φ := fun z => D X z.1.1 z.2)
    (.of_forall fun t => Submodule.smul_of_tower_mem _ t⁻¹ (sub_mem (m (0 + t)) (m 0)))
    (tendsto_pi_nhds.2 fun z => ((h3.2.2.1 _ z.1.2.1).2.1 X z.2).tendsto_slope_zero)
  exact ⟨c, fun φ a b => funext fun g => (congrFun hc (⟨φ, a, b⟩, g)).symm⟩

theorem keep (h3 : St_lie k n) (c) {φ : G k n → ℂ} (a : IsSmoothWithLevel φ) (b : HasUnitaryGroupType ρ φ) : IsSmoothWithLevel (alg k n c φ) ∧ HasUnitaryGroupType ρ (alg k n c φ) := by
  obtain ⟨-, -, hc, P, -, hP, -⟩ := h3
  refine ⟨?_, (hasUnitaryGroupType_iff ρ _).2 fun c' h => ?_⟩
  · rw [alg_apply, ← hP]
    exact P.sum_mem fun κ _ => P.smul_mem _ ((hP _).2 ((hc φ a).2.2 _).1)
  · rw [← Module.End.mul_apply, ← map_mul]
    exact (hasUnitaryGroupType_iff ρ _).1 b _ (by rw [map_mul, h, zero_mul])

theorem exists_polynomial_compactLaplacian_eq_zero (h2 : St_gen k n) (h3 : St_lie k n) : ∃ p ≠ 0, ∀ φ, IsSmoothWithLevel φ → HasUnitaryGroupType ρ φ → pl (CompactLaplacian e) p φ = 0 := by
  choose c hc using fun i => skew ρ h2 h3 (X := e i - star (e i)) (by rw [star_sub, star_star, neg_sub])
  have h1 : ∀ φ, IsSmoothWithLevel φ → HasUnitaryGroupType ρ φ → CompactLaplacian e φ = alg k n (∑ i, c i * c i) φ := fun φ a b => by
    simp only [CompactLaplacian, map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hc i φ a b, hc i _ (keep ρ h3 _ a b).1 (keep ρ h3 _ a b).2]
  generalize ∑ i, c i * c i = C at h1
  refine ⟨_, (MonoidAlgebra.lift ℂ _ _ ρ C).charpoly_monic.ne_zero, fun φ a b => ?_⟩
  have hm : ∀ m, (CompactLaplacian e)^[m] φ = (alg k n C ^ m) φ := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', ← map_pow, h1 _ (keep ρ h3 _ a b).1 (keep ρ h3 _ a b).2]; rfl
  simp only [pl, hm]
  rw [← aeval_endomorphism, aeval_algHom_apply]
  exact (hasUnitaryGroupType_iff ρ _).1 b _ (by rw [← aeval_algHom_apply, Matrix.aeval_self_charpoly])
end FiniteVectorTypes

open FiniteVectorTypes in
theorem borelJacquet_finite_vector_types (hn : 0 < n) (he : IsCasimirFamily e) (h2 : St_gen k n) (h3 : St_lie k n) (h4 : St_env e) :
    St_fin e := by
  refine ⟨fun d ρ => exists_polynomial_compactLaplacian_eq_zero ρ h2 h3, fun φ hK => ?_⟩
  obtain ⟨m, ρ, t⟩ := @type _ _ _ _ _ (rep k n) φ hK
  refine ⟨⟨m, ρ, t⟩, fun c z => ?_⟩
  obtain ⟨p, hp, h⟩ := exists_polynomial_compactLaplacian_eq_zero (e := e) ρ h2 h3
  replace h := h φ c t
  obtain ⟨q, hq, h'⟩ := @poly_fin _ _ _ _ z (fun m => (CasimirOperator₃ e)^[m] φ) fun m => Submodule.subset_span ((h4 φ c).2.1 m)
  change pl (CasimirOperator₃ e) q φ = 0 at h'
  obtain ⟨-, -, -, P, d, hP, hd, -⟩ := h3
  have two : ∀ (a b : Fin r → Lie k n) (φ : P), ((∑ i, d (a i) * d (b i)) φ).1 = ∑ i, D (a i) (D (b i) φ.1) := fun a b φ => by
    simp only [LinearMap.sum_apply, Submodule.coe_sum, Module.End.mul_apply, hd]
  obtain ⟨O, hO⟩ : ∃ O : Module.End ℂ P, ∀ φ, (O φ).1 = CasimirOperator₃ e φ.1 := ⟨_, two _ _⟩
  have cm : ∀ X, Commute O (d X) := fun X => LinearMap.ext fun ψ => Subtype.ext (by
    simp only [Module.End.mul_apply, hO, hd]; exact ((h4 _ ((hP _).1 ψ.2)).2.2.1 X).1)
  obtain ⟨Λ, hΛ, cΛ⟩ : ∃ Λ : Module.End ℂ P, (∀ φ, (Λ φ).1 = CompactLaplacian e φ.1) ∧ Commute O Λ :=
    ⟨_, two _ _, Commute.sum_right _ _ _ fun i _ => (cm _).mul_right (cm _)⟩
  lift φ to P using (hP _).2 c
  rw [pl_coe_eq_aeval Λ hΛ] at h
  rw [pl_coe_eq_aeval O hO] at h'
  obtain ⟨s, hs, h⟩ := poly_add cΛ 2⁻¹ ⟨q, hq, Subtype.ext h'⟩ ⟨p, hp, Subtype.ext h⟩
  refine ⟨s, hs, ?_⟩
  rw [pl_coe_eq_aeval (O + (2⁻¹ : ℂ) • Λ) fun ψ => by rw [(h4 _ ((hP _).1 ψ.2)).1, ← hO, ← hΛ]; rfl, h]; rfl
end GeneralLinearForms.BorelJacquet
