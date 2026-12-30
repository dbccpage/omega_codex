import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.LogarithmicDerivative.Eigenvalue.Characters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative.EigenvalueCharacters

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem charTwistQuotientHom_eq_self_of_trivial (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0) {k : ℕ}
    (hk : ∀ a ∈ S.lat k, ζ a = 0) {x : S.Ainf} (hx : x ∈ S.A k ⊤) :
    charTwistQuotientHom S ζ hζ x = x := by
  have hle : S.A k ⊤ ≤ RingHom.eqLocus (charTwistQuotientHom S ζ hζ) (RingHom.id S.Ainf) := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨a, ha, f, -, rfl⟩
    show charTwistQuotientHom S ζ hζ (S.mono a f) = S.mono a f
    rw [charTwistQuotientHom_mono, additiveCharValue_eq_one ζ (hk a ha), map_one, one_mul]
  exact hle hx

theorem charTwistQuotientHom_mem_A (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0) {k : ℕ}
    {x : S.Ainf} (hx : x ∈ S.A k ⊤) : charTwistQuotientHom S ζ hζ x ∈ S.A k ⊤ := by
  have hle : S.A k ⊤ ≤ (S.A k ⊤).comap (charTwistQuotientHom S ζ hζ) := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨a, ha, f, hf, rfl⟩
    show charTwistQuotientHom S ζ hζ (S.mono a f) ∈ S.A k ⊤
    rw [charTwistQuotientHom_mono]
    exact mono_mem_A_of_mem_lat_of_mem_OP ha (Subring.mul_mem _ (C_mem_restricted_top S _) hf)
  exact hle hx

theorem tw_agree (ζ ζ' : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0)
    (hζ' : ∀ t ∈ S.T, ζ' t = 0) {k : ℕ} (h : ∀ a ∈ S.lat k, ζ a = ζ' a) {x : S.Ainf}
    (hx : x ∈ S.A k ⊤) : charTwistQuotientHom S ζ hζ x = charTwistQuotientHom S ζ' hζ' x := by
  have hle : S.A k ⊤ ≤ RingHom.eqLocus (charTwistQuotientHom S ζ hζ) (charTwistQuotientHom S ζ' hζ') := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨a, ha, f, -, rfl⟩
    show charTwistQuotientHom S ζ hζ (S.mono a f) = charTwistQuotientHom S ζ' hζ' (S.mono a f)
    rw [charTwistQuotientHom_mono, charTwistQuotientHom_mono]
    simp only [additiveCharValue, h a ha]
  exact hle hx

theorem add_triv (ζ ζ' : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0)
    (hζ' : ∀ t ∈ S.T, ζ' t = 0) : ∀ t ∈ S.T, (ζ + ζ') t = 0 := by
  intro t ht
  rw [AddMonoidHom.add_apply, hζ t ht, hζ' t ht, add_zero]

theorem charTwistQuotientHom_comp (ζ ζ' : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0)
    (hζ' : ∀ t ∈ S.T, ζ' t = 0) (x : S.Ainf) :
    charTwistQuotientHom S ζ hζ (charTwistQuotientHom S ζ' hζ' x) =
      charTwistQuotientHom S (ζ + ζ') (add_triv S ζ ζ' hζ hζ') x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [charTwistQuotientHom_mk, charTwistQuotientHom_mk, charTwistQuotientHom_mk]
  congr 1
  apply AddMonoidAlgebra.coeff_injective
  ext a
  rw [charTwistAlgHom_coeff, charTwistAlgHom_coeff, charTwistAlgHom_coeff, ← mul_assoc, ← map_mul]
  congr 2
  try simp [additiveCharValue]

theorem charTwistQuotientHom_mono_zero_C (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0) (c : Cp) :
    charTwistQuotientHom S ζ hζ (S.mono 0 (C c)) = S.mono 0 (C c) := by
  rw [charTwistQuotientHom_mono, additiveCharValue_zero, map_one, one_mul]

theorem tw_mono_one (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0)
    (a : padicRationalSpace p S.h) :
    charTwistQuotientHom S ζ hζ (S.mono a 1) = S.mono 0 (C (additiveCharValue ζ a)) * S.mono a 1 := by
  rw [charTwistQuotientHom_mono, mono_C_mul_mono]

variable {S} {L : LeafData S} (Y : leafFunctionData S L)

theorem mvPowerSeries_pderiv_C_mul₂ (v : Cp) (f : S.PS) :
    MvPowerSeries.pderiv (R := Cp) (0 : Fin S.g) (C v * f) = C v * MvPowerSeries.pderiv (R := Cp) 0 f := by
  rw [← MvPowerSeries.smul_eq_C_mul, Derivation.map_smul, MvPowerSeries.smul_eq_C_mul]

theorem dA_charTwistQuotientHom (ζ : padicRationalSpace p S.h →+ Additive Cpˣ) (hζ : ∀ t ∈ S.T, ζ t = 0) (n : ℕ)
    (x : S.Ainf) : Y.dA n (charTwistQuotientHom S ζ hζ x) = charTwistQuotientHom S ζ hζ (Y.dA n x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single a f =>
    show Y.dA n (charTwistQuotientHom S ζ hζ (S.mono a f)) = charTwistQuotientHom S ζ hζ (Y.dA n (S.mono a f))
    rw [charTwistQuotientHom_mono, Y.levelDeriv_monomial, Y.levelDeriv_monomial, charTwistQuotientHom_mono, mvPowerSeries_pderiv_C_mul₂]
    congr 1
    ring

theorem be_apply_zero : S.be 0 = 0 := by
  simp [W4Base.be]

theorem dA_mono_zero_C (n : ℕ) (c : Cp) : Y.dA n (S.mono 0 (C c)) = 0 := by
  rw [Y.levelDeriv_monomial, be_apply_zero, MvPowerSeries.pderiv_C, map_zero, zero_mul, zero_add, mul_zero,
    mono_zero_fn]

theorem dA_mono_zero_C_mul (n : ℕ) (c : Cp) (z : S.Ainf) :
    Y.dA n (S.mono 0 (C c) * z) = S.mono 0 (C c) * Y.dA n z := by
  rw [dA_mul_leibniz, dA_mono_zero_C, zero_mul, zero_add]

theorem dA_add_level (m M : ℕ) (z : S.Ainf) :
    Y.dA (m + M) z = S.mono 0 (C ((p : Cp) ^ M)) * Y.dA m z := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, mul_zero]
  | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]
  | single a f =>
    show Y.dA (m + M) (S.mono a f) = S.mono 0 (C ((p : Cp) ^ M)) * Y.dA m (S.mono a f)
    rw [Y.levelDeriv_monomial, Y.levelDeriv_monomial, mono_C_mul_mono, ← mul_assoc, ← map_mul, pow_add,
      mul_comm ((p : Cp) ^ m)]

theorem dA_mono_one_eq_C_mul (n : ℕ) (a : padicRationalSpace p S.h) :
    Y.dA n (S.mono a 1) = S.mono 0 (C ((p : Cp) ^ n * S.be a)) * S.mono a 1 := by
  rw [Y.levelDeriv_monomial, MvPowerSeries.pderiv_one, add_zero, mul_one, mono_C_mul_mono, mul_one,
    map_mul]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative.EigenvalueCharacters
