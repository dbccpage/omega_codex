import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.UnitaryCentraliser
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.UnitaryOrbitalIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N} (q : HermitianMatrixFrame A)

theorem ep0 : IsUnitCircleSeparable 0 (1 : E[X]) :=
  ⟨monic_one, natDegree_one, separable_one, fun φ z h => by simp [IsRoot] at h⟩

theorem orbit_eq (γ : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) : {γ' : FiniteAdelicUnitaryGroup₂ E N | ∃ g ∈ FiniteAdelicUnitaryGroup₂ E N, γ'.1 = g⁻¹ * q.e (rat γ.1) * g} =
    {y | ∃ x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅, y = phi q (x⁻¹ * rationalUnitaryInclusion γ * x)} := by
  ext y
  constructor
  · rintro ⟨g, hg, e⟩
    refine ⟨(phi q).symm ⟨g, hg⟩, Subtype.ext ?_⟩
    have : (phi q ((phi q).symm ⟨g, hg⟩)).1 = g := congrArg Subtype.val ((phi q).apply_symm_apply ⟨g, hg⟩)
    rw [e, map_mul, map_mul, map_inv]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, this]
    rfl
  · rintro ⟨x, rfl⟩
    refine ⟨q.e x.1, (phi q x).2, ?_⟩
    rw [map_mul, map_mul, map_inv]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rfl

theorem main (h0 : LocalInputs₃) (horb : OrbitalIntegralCountingForm) (hmpr : VolumeMultiplicative) (heul : OrbitalEulerProduct₂) (hN : 0 < N) (hU : UnitaryLift.Unr E) (S : SoftAt A)
    (μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (hμ : μ.IsHaarMeasure) (hμr : μ.IsMulRightInvariant) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N)
    (γ : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) (hr : RE A γ.1) :
    discreteQuotientIntegral ((Subgroup.centralizer {γ}).map rationalUnitaryInclusion) μ (UnitaryOrbitIntegrand q γ W τ) =
      μ.real {g | q.e g.1 ∈ EverywhereIntegralSet E N} * mP N (minpoly E γ.1.val) *
        WeightedCompactClassCount W {γ' | ∃ g ∈ FiniteAdelicUnitaryGroup₂ E N, γ'.1 = g⁻¹ * q.e (rat γ.1) * g} 1 τ := by
  have : SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := S.2.2.2.1
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := S.2.2.2.2.2.2.2.2.1 μ hμ hμr
  have hEP := isUnitCircleSeparable_minpoly hN hr
  have hd := hr.1.2
  have hch := char_g0 q hd
  have hm := (hmpr E).1 N (g0 q γ.1) (hch.symm ▸ hEP)
  set Γ : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) := (Subgroup.centralizer {γ}).map (rationalUnitaryInclusion (E := E)) with hΓ
  have hf := Fi_injective q q.x₀
  have eTz := adelicNormOneTorus_frame_eq q γ hN hr
  have eT0 := adelicNormOneTorusCompact_eq_map_conjugatedFrame q γ hN hr
  have eTq : Tq (g0 q γ.1) = Γ.map (ConjugatedFrameEmbedding q q.x₀) := rationalTorus_eq_map_centralizer q γ S hN hr
  have hsup : Tq (g0 q γ.1) ⊔ AdelicNormOneTorusCompact (g0 q γ.1) = (Γ ⊔ T0' q γ).map (ConjugatedFrameEmbedding q q.x₀) := by rw [eTq, eT0, Subgroup.map_sup]
  have hinf : Tq (g0 q γ.1) ⊓ AdelicNormOneTorusCompact (g0 q γ.1) = (Γ ⊓ T0' q γ).map (ConjugatedFrameEmbedding q q.x₀) := by
    rw [eTq, eT0, Subgroup.map_inf _ _ _ hf]
  have hidx : (Tq (g0 q γ.1) ⊔ AdelicNormOneTorusCompact (g0 q γ.1)).relIndex (AdelicNormOneTorus (g0 q γ.1)) = (Γ ⊔ T0' q γ).relIndex (T1 (E := E) γ) := by
    rw [hsup, eTz, Subgroup.relIndex_map_map_of_injective _ _ hf]
  have hcard : Nat.card (Tq (g0 q γ.1) ⊓ AdelicNormOneTorusCompact (g0 q γ.1) : Subgroup _) = Nat.card (Γ ⊓ T0' q γ : Subgroup _) := by
    rw [hinf]; exact Nat.card_congr ((Γ ⊓ T0' q γ).equivMapOfInjective _ hf).toEquiv.symm
  have hfinite : Finite (Γ ⊓ T0' q γ : Subgroup _) := by
    have h := hm.2.2
    rw [hinf] at h
    exact Finite.of_equiv _ ((Γ ⊓ T0' q γ).equivMapOfInjective _ hf).toEquiv.symm
  have hΓT : Γ ≤ T1 (E := E) γ := by
    rintro _ ⟨b, hb, rfl⟩
    exact (mem_T1 γ).2 (Commute.map (show Commute b γ from Subgroup.mem_centralizer_singleton_iff.1 hb) rationalUnitaryInclusion)
  have hdisc : ∀ Q : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅), IsCompact Q → (Q ∩ Γ).Finite := fun Q hQ =>
    fin_of Γ (T0' q γ) (U1_open q S)
      (fun s hs hu => T0_of q γ 1 s (hΓT hs) (by simpa using hu)) hfinite Q hQ
  have hx : ∀ x, UnitaryOrbitIntegrand q γ W τ x ≠ 0 → (∀ t ∈ T1 (E := E) γ, x⁻¹ * t * x ∈ U1 q → t ∈ T0' q γ) ∧
      ((U1 q).map (MulAut.conj x).toMonoidHom).relIndex (T0' q γ) ≠ 0 := fun x _ =>
    ⟨fun t ht hu => T0_of q γ x t ht hu, by
      rw [idx_eq]; exact adelicCentraliserIndex_ne_zero h0.2.2.1 hN hEP _ (hasPolynomial_minpoly_orbitPoint q γ hd x)⟩
  have hff : {d : DoubleCoset.Quotient ((Subgroup.centralizer {rationalUnitaryInclusion (E := E) γ} : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) (U1 q) |
      UnitaryOrbitIntegrand q γ W τ d.out ≠ 0}.Finite := by
    have fin := (heul h0 E hU N W τ 0 1 (minpoly E γ.1.val) ep0 hEP.1 (by rw [one_mul]; exact hEP)).1
    rw [one_mul] at fin
    refine fin_match (hU1 q) hcj (fun x => UnitaryOrbitIntegrand q γ W τ x ≠ 0) _ fin fun d hd' => ?_
    have r := Ps_rel (φ := phi q) (γ := rationalUnitaryInclusion (E := E) γ) (U := U1 q) (s := cjA E N) d
    refine ⟨?_, ?_⟩
    · show (DoubleCosetConjugateClass (phi q) (rationalUnitaryInclusion (E := E) γ) (U1 q) (cjA E N) d).out.1.val.charpoly = _
      rw [rel_char r]; exact hasPolynomial_minpoly_orbitPoint q γ hd d.out
    · rw [testFunction_eq_of_conj_rel W τ r]; exact hd'
  have key := horb (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) μ Γ (Subgroup.centralizer {rationalUnitaryInclusion (E := E) γ}) (T0' q γ) (U1 q) (UnitaryOrbitIntegrand q γ W τ) (U1_open q S) (U1_cpt q S)
    hΓT (T0'_le q γ) (comm_T q γ hN hr) hdisc (hidx ▸ hm.2.1) hfinite (unitaryOrbitIntegrand_mul_left q γ W τ) (unitaryOrbitIntegrand_mul_right q γ W τ) hx hff
  have hsum := sum_match (φ := phi q) (γ := rationalUnitaryInclusion (E := E) γ) (U := U1 q) (s := cjA E N) (hU1 q) hcj
    (fun x => (((U1 q).map (MulAut.conj x).toMonoidHom).relIndex (T0' q γ) : ℂ) * UnitaryOrbitIntegrand q γ W τ x) (hh W τ) (hh_eq_of_cjA_rel W τ)
    (fun x => by
      show _ * _ = hh W τ (yx q γ x)
      rw [idx_eq, hh, Pi.one_apply, one_mul]
      rfl)
  have hmg : mP N (minpoly E γ.1.val) = (((Γ ⊔ T0' q γ).relIndex (T1 (E := E) γ) : ℂ) / Nat.card (Γ ⊓ T0' q γ : Subgroup _)) := by
    rw [← hch, ← hm.1, mG, hidx, hcard]
  have hset : {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 | q.e g.1 ∈ EverywhereIntegralSet E N} = (U1 q : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) := Set.ext fun _ => (mem_U1 q).symm
  rw [key, hset, hmg, WeightedCompactClassCount, orbit_eq]
  exact congrArg _ hsum
end UnitaryTraceFormula.UnitaryOrbitalIntegral
namespace UnitaryTraceFormula
theorem unitaryOrbitalFormula_holds : UnitaryOrbitalFormula := by
  intro h0 horb hmpr heul E _ _ _ N 𝔅 _ _ _ _ _ A q hN hU μ hμ hμr W τ γ hr
  have S : SoftAt A := h0.2.2.2.2.1 E 𝔅 N A hN
  refine ⟨UnitaryOrbitalIntegral.isUnitCircleSeparable_minpoly hN hr, ⟨UnitaryOrbitalIntegral.phi q (rationalUnitaryInclusion γ), rfl, UnitaryOrbitalIntegral.char_c q γ hr.1.2⟩, ?_⟩
  exact UnitaryOrbitalIntegral.main q h0 horb hmpr heul hN hU S μ hμ hμr W τ γ hr
end UnitaryTraceFormula
