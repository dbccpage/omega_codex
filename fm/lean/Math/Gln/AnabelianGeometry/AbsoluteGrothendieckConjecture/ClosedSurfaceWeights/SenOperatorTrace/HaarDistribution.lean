import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def gt_delta (F : Type) [Group F] [TopologicalSpace F] : Dist p F where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem gt_delta_apply {F : Type} [Group F] [TopologicalSpace F] (f : LocallyConstant F ℂ_[p]) :
    gt_delta p F f = f 1 := rfl

theorem inPadicInt_intCast (n : ℤ) : InPadicInt p (n : ℂ_[p]) := ⟨n, by simp⟩

theorem inPadicInt_inv_two_mul (hp2 : p ≠ 2) {a : ℂ_[p]} (ha : InPadicInt p a) : InPadicInt p ((2 : ℂ_[p])⁻¹ * a) := by
  obtain ⟨x, rfl⟩ := ha
  have hcop : Nat.Coprime p 2 :=
    (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).2 hp2
  have hu : IsUnit (2 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    have h := (PadicInt.norm_natCast_eq_one_iff (p := p) (n := 2)).2 hcop
    exact_mod_cast h
  obtain ⟨u, hu⟩ := hu
  let ψ0 : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hψ : ∀ z, ψ0 z = algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]) := fun z => rfl
  refine ⟨((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * x, ?_⟩
  rw [← hψ, ← hψ, map_mul]
  congr 1
  have h1 : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * 2 = 1 := by rw [← hu]; exact u.inv_mul
  have h2 : ψ0 ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * 2 = 1 := by
    rw [← map_ofNat ψ0 2, ← map_mul, h1, map_one]
  exact (eq_inv_of_mul_eq_one_left h2).symm

theorem gt_haar (hLef : LefschetzTraceEqTwo p) : existsHaarDistribution p := by
  intro H0 F _ _ _ _ _ _ ρ hG
  have hTH := AbsoluteGrothendieck.SenOperatorClosedSurface.Final.surfaceSenOperatorExists_holds p
  obtain ⟨Q₀, hQ₀⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments.momentDistributionExists_of_senOperator p hTH H0 F ρ hG 0
  set D : ℂ_[p] := (Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : ℂ_[p]) - 2 with hD
  have hap : ∀ f, ((2 : ℂ_[p])⁻¹ • (Q₀ - D • gt_delta p F)) f = (2 : ℂ_[p])⁻¹ * (Q₀ f - D * f 1) := by
    intro f
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, gt_delta_apply,
      smul_eq_mul, smul_eq_mul]
  have h2 : (2 : ℂ_[p]) ≠ 0 := two_ne_zero
  refine ⟨(2 : ℂ_[p])⁻¹ • (Q₀ - D • gt_delta p F), ?_, ?_, fun V hV => ⟨?_, fun σ => ?_⟩⟩
  · intro N hn hN d f hf
    rw [hap, hQ₀ N hn hN d f hf]
    obtain ⟨hfd, -, -, -, hC⟩ := hTH H0 F ρ hG N hn hN
    obtain ⟨⟨c, hc⟩, huc, -⟩ := hC d
    unfold cosetMoment
    rw [pow_zero, one_mul, AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem.conjOp_eq p N d c hc huc]
    have hi : (N.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (AbsoluteGrothendieck.SecondMomentModules.index_ne_zero_of_isOpen₂ N hN)
    by_cases hd : d ∈ N
    · have hf1 : f 1 = 1 := (hf 1).1 (by
        show d⁻¹ * 1 ∈ N
        rw [mul_one]
        exact N.inv_mem hd)
      rw [AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments.surface_conjPullback_eq_one_of_mem p N d hd c hc, LinearMap.trace_one, hf1]
      have hrh := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.riemannHurwitzSurfaceGroup_holds p F hG.2.2.1 hG.2.2.2.1 N hn hN
      have hrh' : (Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p N) : ℂ_[p]) + 2 * N.index =
          2 + N.index * Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) := by exact_mod_cast hrh
      have hfN : (Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p N) : ℂ_[p]) = 2 + N.index * D := by
        rw [hD]
        linear_combination hrh'
      rw [hfN]
      field_simp
      ring
    · have hf1 : f 1 = 0 := (hf 1).2 (by
        show ¬ d⁻¹ * 1 ∈ N
        rw [mul_one]
        intro h
        exact hd (by simpa using N.inv_mem h))
      rw [hLef F hG.2.2.1 hG.2.2.2.1 N hn hN d c hd hc, hf1]
      field_simp
      ring
  · intro g0 f1 g1 hfg
    rw [hap, hap, AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments.inv_main p hTH H0 F ρ hG 0 Q₀ hQ₀ g0 f1 g1 hfg, hfg 1]
    simp
  · intro ψ hψ
    have hψ1 : ψ 1 = 1 := hψ.2.1
    have e : (V.index : ℂ_[p]) * ((2 : ℂ_[p])⁻¹ • (Q₀ - D • gt_delta p F)) ψ =
        (2 : ℂ_[p])⁻¹ * ((V.index : ℂ_[p]) * Q₀ ψ -
          (((((Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : ℤ) - 2) * V.index : ℤ)) : ℂ_[p])) := by
      rw [hap, hψ1, hD]
      push_cast
      ring
    rw [e]
    exact inPadicInt_inv_two_mul p hG.1 (inPadicInt_sub p (AbsoluteGrothendieck.SenOperatorClosedSurface.Final.surfaceCharacterTransformIntegral_holds p H0 F ρ hG 0 Q₀ hQ₀ V hV ψ hψ)
      (inPadicInt_intCast p _))
  · intro i n b ψ ψ' hk hψ hψn hb hbχ hψ'
    rw [hap, hap, AbsoluteGrothendieck.SenOperatorClosedSurface.Final.surfaceCyclotomicEquivariance_holds p H0 F ρ hG 0 Q₀ hQ₀ σ V hV i n b ψ ψ' hk hψ hψn hb hbχ hψ']
    have hpw : (ψ ^ b) 1 = ψ 1 ^ b := rfl
    rw [hψ' 1, map_one, hpw, hψ.2.1, one_pow]

theorem galois_senOperatorTraceEqOne_of_lefschetzTraceEqTwo (hLef : LefschetzTraceEqTwo p) (hBT : firstMomentSubHaarOrderOne p) : GaloisSenOperatorTraceEqOne p :=
  galois_senOperatorTraceEqOne_of_firstMomentSubHaarOrderOne p (gt_haar p hLef) hBT

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
