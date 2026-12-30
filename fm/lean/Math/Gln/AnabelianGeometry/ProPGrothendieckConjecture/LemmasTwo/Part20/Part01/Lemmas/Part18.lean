import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SemilinearExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.AlgebraicNumbersDense

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

theorem exists_ringAut_extension_fixing_finset {Ω C : Type} [Field Ω] [Field C] [IsAlgClosed C] (ι : Ω →+* C) (J : Finset C) :
    ∃ J₀ : Finset Ω, ∀ g : RingAut Ω, (∀ y ∈ J₀, g y = y) → ∃ τ : RingAut C, (∀ y, τ (ι y) = ι (g y)) ∧ ∀ z ∈ J, τ z = z := by
  classical
  let φ : MvPolynomial J Ω →+* C := MvPolynomial.eval₂Hom ι (fun z : J => z.1)
  obtain ⟨S, hS⟩ : (RingHom.ker φ).FG := IsNoetherian.noetherian _
  refine ⟨S.biUnion fun P => P.support.image fun m => P.coeff m, fun g hg => ?_⟩
  let G : MvPolynomial J Ω ≃+* MvPolynomial J Ω := MvPolynomial.mapEquiv J g
  have GP : ∀ P, G P = MvPolynomial.map (g : Ω →+* Ω) P := fun _ => rfl
  have fixS : ∀ P ∈ S, G P = P := fun P hP => by
    ext m
    rw [GP, CompatibilityTheory.MvPolynomial.coeff_map]
    by_cases h : m ∈ P.support
    · exact hg _ (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ h⟩)
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 h]
      exact map_zero _
  have hI : RingHom.ker φ = (RingHom.ker φ).map (G : MvPolynomial J Ω →+* MvPolynomial J Ω) := by
    rw [← hS, Ideal.map_span]
    congr 1
    ext P
    constructor
    · intro h
      exact ⟨P, h, fixS P h⟩
    · rintro ⟨P', h, rfl⟩
      exact (fixS P' h).symm ▸ h
  let q : (MvPolynomial J Ω ⧸ RingHom.ker φ) ≃+* (MvPolynomial J Ω ⧸ RingHom.ker φ) := Ideal.quotientEquiv _ _ G hI
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let a : FractionRing (MvPolynomial J Ω ⧸ RingHom.ker φ) →+* C := IsFractionRing.lift (RingHom.kerLift_injective φ)
  let _ : Algebra (FractionRing (MvPolynomial J Ω ⧸ RingHom.ker φ)) C := a.toAlgebra
  obtain ⟨τ, hτ⟩ := (AbsoluteGenusZero.ex_holds (FractionRing (MvPolynomial J Ω ⧸ RingHom.ker φ)) C (IsFractionRing.ringEquivOfRingEquiv q)).1
  have h1 : ∀ P, a (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker φ) P)) = φ P := fun P => by
    rw [IsFractionRing.lift_algebraMap]
    exact RingHom.kerLift_mk φ P
  have key : ∀ P : MvPolynomial J Ω, τ (φ P) = φ (G P) := fun P => by
    have h2 : τ (a (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker φ) P))) = a (IsFractionRing.ringEquivOfRingEquiv q (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker φ) P))) := hτ _
    rw [h1, IsFractionRing.ringEquivOfRingEquiv_algebraMap, Ideal.quotientEquiv_mk, h1] at h2
    exact h2
  refine ⟨τ, fun y => ?_, fun z hz => ?_⟩
  · simpa [φ, GP] using key (MvPolynomial.C y)
  · simpa [φ, GP] using key (MvPolynomial.X ⟨z, hz⟩)

theorem padicAbsGaloisGroup_ext_of_algebraic {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ι : Ω →+* Qb p) (σ τ : padicAbsGaloisGroup p) (h : ∀ y, σ (ι y) = τ (ι y)) : σ = τ := by
  refine AlgEquiv.ext fun a => ?_
  have i : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  obtain ⟨δ, d0, d⟩ := Metric.isOpen_iff.1 (((minpoly ℚ_[p] a).rootSet_finite (PadicAlgCl p)).sdiff (t := {a})).isClosed.isOpen_compl a (by simp)
  obtain ⟨b, b1, b2⟩ := HyperbolicCurves.exists_isAlgebraic_norm_sub_lt₄ a d0
  have k := IsKrasner.krasner (K := ℚ_[p]) (x := a) (y := b) (minpoly.irreducible i).separable (IsAlgClosed.splits _) (Algebra.IsIntegral.isIntegral b) fun a' h1 h2 =>
    b2.trans_le (not_lt.1 fun l => d (mem_ball_iff_norm'.2 l) ⟨(isConjRoot_iff_mem_minpoly_rootSet i).1 h1, h2.symm⟩)
  obtain ⟨y, rfl⟩ := HyperbolicCurves.mem_range_of_not_missesAlgebraicNumber (K := Ω) (fun ⟨_, _, c⟩ => c (IsAlgClosed.splits _)) ι b1
  let Q : IntermediateField ℚ_[p] (Qb p) := (AlgHom.equalizer (σ : Qb p →ₐ[ℚ_[p]] Qb p) (τ : Qb p →ₐ[ℚ_[p]] Qb p)).toIntermediateField fun x hx => by
    change σ x⁻¹ = τ x⁻¹
    rw [map_inv₀, map_inv₀, show σ x = τ x from hx]
  exact (IntermediateField.adjoin_simple_le_iff (K := Q)).2 (h y) k
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
