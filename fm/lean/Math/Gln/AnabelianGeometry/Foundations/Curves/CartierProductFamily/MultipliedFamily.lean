import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.Finiteness
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GenericPoint

noncomputable section

open Classical

namespace PadicSections.G.GenericPrimePowerMultiple

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem kc_nsmul_of_kc_nsmul_map (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf)
    (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hπ : Mor k C T π)
    (n : ℕ) (hn : 1 ≤ n) (a : T.M) (D : C.Dv) (hK : HasThetaPullbackDatum C T (fun V => n • π V) a D) :
    HasThetaPullbackDatum C T π (n • a) D := by
  obtain ⟨D', -, e, he⟩ := hKta p K k Ω hp hUm C hC h T hT π hπ (n • a)
  have hK' : HasThetaPullbackDatum C T π (n • a) D' := ⟨e, he.1⟩
  have hkc := divisorClassAlongMultiple_of_parts hKta hKtb hKtc hKtd hKtf p K k Ω hp hUm C hC h T hT π hπ n (n • a) a D'
    hn hK' (by rw [sub_self]; exact T.Λ.zero_mem)
  have hmor := morphismAlongMultiple_holds p K k Ω hp hUm C hC h T hT π hπ n
  have h1 := ((hKtb p K k Ω hp hUm C hC h T hT _ hmor a D hK).2 D').mp hkc
  refine ((hKtb p K k Ω hp hUm C hC h T hT π hπ (n • a) D' hK').2 D).mpr ?_
  have := neg_mem h1
  rwa [neg_sub] at this

theorem gen_pow (hPp : MultiplicationByIntegerProperty) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω)
    (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (a : T.M) (ha : T.Gen h (k0 K k Ω) a) (c : ℕ) :
    T.Gen h (k0 K k Ω) (p ^ c • a) := by
  induction c with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ', mul_smul]
    exact PadicSections.G.DegreeGenericProof.degreeGenericPoint_of hPp p K k Ω hp hUm h T hT _ ih

theorem fu (hPp : MultiplicationByIntegerProperty) (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf) :
    ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U → ∀ c : ℕ,
    Fam p h (k0 K k Ω) Δ₁ Δ₂ T (fun V => p ^ c • π₁ V) (fun V => p ^ c • π₂ V)
      (fun a D => U (p ^ c • a) D) := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT h8 hz C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hm1 hm2 U hU c a D hGa hK
  have hn : 1 ≤ p ^ c := Nat.one_le_pow _ _ hp.pos
  have hG' := gen_pow hPp p K k Ω hp hUm h T hT a hGa c
  have hK' : K2 T π₁ π₂ (p ^ c • a) D :=
    ⟨kc_nsmul_of_kc_nsmul_map hKta hKtb hKtc hKtd hKtf p K k Ω hp hUm C₁ h1 h T hT π₁ hm1 _ hn a D.1 hK.1,
     kc_nsmul_of_kc_nsmul_map hKta hKtb hKtc hKtd hKtf p K k Ω hp hUm C₂ h2 h T hT π₂ hm2 _ hn a D.2 hK.2⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := hU (p ^ c • a) D hG' hK'
  refine ⟨c1, fun y hy => ?_, c3, fun σ hσ t ht => ?_, fun t ht => ?_⟩
  · show U (p ^ c • (a + y)) D = U (p ^ c • a) D
    rw [smul_add]
    exact c2 _ (T.Λ.nsmul_mem hy _)
  · have := c4 σ hσ t ht
    rwa [smul_comm σ (p ^ c) a] at this
  · have ht' : t ∈ U (p • (p ^ c • a)) (p • D) := by
      rwa [smul_comm p (p ^ c) a]
    exact c5 t ht'

end PadicSections.G.GenericPrimePowerMultiple
