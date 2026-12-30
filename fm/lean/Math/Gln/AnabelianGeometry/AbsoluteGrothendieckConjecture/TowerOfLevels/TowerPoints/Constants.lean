import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_ringHom_extension_of_algebraic₃ {K Ω R : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [CommRing R] [IsDomain R]
    (φ : R →+* K) (ψ : R →+* Ω) (h1 : Function.Injective φ) (h2 : Function.Injective ψ)
    (halg : ∀ z : K, ∃ Q : Polynomial R, Q ≠ 0 ∧ Q.eval₂ φ z = 0) : ∃ τ' : K →+* Ω, ∀ g, τ' (φ g) = ψ g := by
  let : Algebra R K := φ.toAlgebra
  let : Algebra R Ω := ψ.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective _ _).2 h1
  have : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 h2
  have : Algebra.IsAlgebraic R K := ⟨halg⟩
  let L : K →ₐ[R] Ω := IsAlgClosed.lift
  exact ⟨L.toRingHom, fun g => L.commutes g⟩

theorem tw_lift {K Ω S : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [CommRing S]
    (φ : S →+* K) (ψ : S →+* Ω) (hker : ∀ g, φ g = 0 ↔ ψ g = 0)
    (halg : ∀ z : K, ∃ Q : Polynomial S, Q.map φ ≠ 0 ∧ Q.eval₂ φ z = 0) :
    ∃ τ' : K →+* Ω, ∀ g, τ' (φ g) = ψ g := by
  let I : Ideal S := RingHom.ker φ
  have : I.IsPrime := RingHom.ker_isPrime φ
  let φ' : S ⧸ I →+* K := Ideal.Quotient.lift I φ fun g hg => hg
  let ψ' : S ⧸ I →+* Ω := Ideal.Quotient.lift I ψ fun g hg => (hker g).1 hg
  have h1 : Function.Injective φ' := RingHom.lift_injective_of_ker_le_ideal I _ fun g hg => hg
  have h2 : Function.Injective ψ' := RingHom.lift_injective_of_ker_le_ideal I _ fun g hg => (hker g).2 hg
  have hc : φ'.comp (Ideal.Quotient.mk I) = φ := RingHom.ext fun _ => rfl
  obtain ⟨τ', h⟩ := exists_ringHom_extension_of_algebraic₃ φ' ψ' h1 h2 fun z => by
    obtain ⟨Q, hQ, hz⟩ := halg z
    refine ⟨Q.map (Ideal.Quotient.mk I), fun h => hQ ?_, ?_⟩
    · rw [← hc, ← Polynomial.map_map, h, Polynomial.map_zero]
    · rw [Polynomial.eval₂_map, hc, hz]
  exact ⟨τ', fun g => h (Ideal.Quotient.mk I g)⟩

theorem tw_poly {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] (z : K) (hz : IsAlgebraic (RatFunc k) z) :
    ∃ Q : Polynomial (Polynomial k),
      Q.map (Polynomial.aeval (algebraMap (RatFunc k) K RatFunc.X)).toRingHom ≠ 0 ∧
      Q.eval₂ (Polynomial.aeval (algebraMap (RatFunc k) K RatFunc.X)).toRingHom z = 0 := by
  have he : (Polynomial.aeval (R := k) (algebraMap (RatFunc k) K RatFunc.X)).toRingHom =
      (algebraMap (RatFunc k) K).comp (algebraMap (Polynomial k) (RatFunc k)) := by
    refine Polynomial.ringHom_ext (fun c => ?_) (by simp)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C, RingHom.comp_apply]
    rw [RatFunc.algebraMap_C, IsScalarTower.algebraMap_apply k (RatFunc k) K]; rfl
  rw [he]
  let : Algebra (Polynomial k) K :=
    ((algebraMap (RatFunc k) K).comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra
  have : IsScalarTower (Polynomial k) (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨Q, hQ, h⟩ := (IsFractionRing.isAlgebraic_iff (Polynomial k) (RatFunc k) K).2 hz
  refine ⟨Q, ?_, h⟩
  rw [← Polynomial.map_map]
  exact (Polynomial.map_ne_zero_iff (algebraMap (RatFunc k) K).injective).2
    ((Polynomial.map_ne_zero_iff (IsFractionRing.injective (Polynomial k) (RatFunc k))).2 hQ)

theorem tw_range {C Ω : Type} [Field C] [IsAlgClosed C] [Field Ω] (io : C →+* Ω) (Q : Polynomial C) (hQ : Q ≠ 0)
    (t : Ω) (h : Q.eval₂ io t = 0) : ∃ c, io c = t := by
  let : Algebra C Ω := io.toAlgebra
  have hi : IsIntegral C t := IsAlgebraic.isIntegral ⟨Q, hQ, h⟩
  exact minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hi))

theorem tw_const {k K C Ω : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] [Field C] [IsAlgClosed C] [Algebra k C] [Field Ω] (io : C →+* Ω)
    (τ : K →+* Ω) (hτ : ∀ s, τ (algebraMap k K s) = io (algebraMap k C s)) (c : C)
    (hc : io c = τ (algebraMap (RatFunc k) K RatFunc.X)) (z : K) (hz : IsAlgebraic (RatFunc k) z) :
    ∃ c', io c' = τ z := by
  obtain ⟨Q, hQ, h⟩ := tw_poly z hz
  have he : io.comp (Polynomial.aeval (R := k) c).toRingHom =
      τ.comp (Polynomial.aeval (R := k) (algebraMap (RatFunc k) K RatFunc.X)).toRingHom :=
    Polynomial.ringHom_ext (fun s => by simp [hτ]) (by simp [hc])
  refine tw_range io (Q.map (Polynomial.aeval (R := k) c).toRingHom) (fun h0 => hQ ?_) _ ?_
  · have h1 := congrArg (Polynomial.map io) h0
    rw [Polynomial.map_map, he, ← Polynomial.map_map, Polynomial.map_zero] at h1
    exact (Polynomial.map_eq_zero_iff τ.injective).1 h1
  · rw [Polynomial.eval₂_map, he, ← Polynomial.hom_eval₂, h, map_zero]

end
end AbsoluteGrothendieck.LevelTower.Tw
