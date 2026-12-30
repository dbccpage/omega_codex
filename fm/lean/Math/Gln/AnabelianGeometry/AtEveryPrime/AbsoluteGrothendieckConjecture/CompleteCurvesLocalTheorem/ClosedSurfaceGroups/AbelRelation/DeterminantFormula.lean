import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.DeterminantFormula
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.DeterminantCore
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelation.EigenbasisClasses

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.PointsSpecialisationsForms.Dx AbsoluteGrothendieck.PointsSpecialisationsForms.Hv Filter Topology Matrix AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 (CtxAtEveryPrime ModAtEveryPrime PtAtEveryPrime)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.PointsSpecialisationsForms (InCAtEveryPrime)
open AbsoluteGrothendieck.PointsSpecialisationsForms (GaussFieldCocycleHypothesesAtEveryPrime IsEulerPrimitiveFamily DerivationAgreementNormBound)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eigensectionDeterminantFormula_of_parts₂_atEveryPrime (hA : InCAtEveryPrime p → etaClassSumFormulaAtEveryPrime p) (hK : InCAtEveryPrime p → GaussFieldCocycleHypothesesAtEveryPrime p → detLeadingCoeffEquationsAtEveryPrime p) :
    InCAtEveryPrime p → GaussFieldCocycleHypothesesAtEveryPrime p → DerivationAgreementNormBound p → eigensectionDeterminantFormula₂AtEveryPrime p := by
  intro hC hG hDU X M z gg hG0 hgg XX hXX l ψ hψ k
  obtain ⟨⟨x, w, i0, hE, h0, -⟩, ⟨c0, hc0, hlow⟩, hβ, -, -, -, -, -, hP⟩ := hC.cl1 X M z
  have hinj : ∀ a b, z.β a = z.β b → a = b := fun a b hab => by
    have h1 := hlow (a + (-1 : ℤ_[p]) • b)
    rw [linear_beta_map_add hβ, linear_beta_map_smul hβ, hab, map_neg, map_neg, map_one, map_one, neg_one_mul, add_neg_cancel,
      norm_zero] at h1
    have h2 := norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hc0)
    rwa [neg_one_smul, add_neg_eq_zero] at h2
  have hfix : ∀ (σ : z.G.De) a, σ.1 (z.β a) = z.β a := fun σ a => σ.2.2 _ (sectionBlock_beta_mem_FF_atEveryPrime z a)
  let W : Subgroup z.G.De :=
    { carrier := {σ | ∀ i, Eqv z.β (x i) (σ.1 (x i))}
      one_mem' := fun i => ⟨0, by rw [hβ]; simp⟩
      mul_mem' := fun {σ τ} h1 h2 i => by
        obtain ⟨a, ha⟩ := h2 i
        refine eqv_trans_of_linear hβ (h1 i) ⟨a, ?_⟩
        change σ.1 (τ.1 (x i)) = _
        rw [ha, map_add, hfix]
      inv_mem' := fun {σ} h1 i => by
        obtain ⟨a, ha⟩ := h1 i
        refine eqv_symm_of_linear hβ ⟨a, ?_⟩
        refine σ.1.injective ?_
        rw [map_add, hfix, ha]
        congr 1
        exact (σ.1.apply_symm_apply _).symm }
  have hW : z.G.HoldsOnOpenGaussSubgroup (· ∈ W) := gaussField_ev_forall_fintype z.G fun i => by
    by_cases hi : i = i0
    · exact ev_true _ fun σ => ⟨0, by rw [hi, h0, hβ]; simp⟩
    · obtain ⟨L, x0, F, hL, -, h1, -⟩ := (hP _ (isClass_of_eigBasis_mem_erase_atEveryPrime hC z hE h0 (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩))).2.2.2.2
      obtain ⟨T, t1, t2⟩ := gaussField_ev_fixes_of_genOver z.G hL
      exact ⟨T, t1, fun σ hσ => (h1 σ).1 (t2 σ hσ)⟩
  obtain ⟨-, L1, x1, F1, hL1, -, hLW⟩ := hC.fld.1 _ z.G W hW
  have hle : z.G.FF ≤ L1 := fun a ha => hL1.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)
  let j : isometricAutFixing L1 → z.G.De := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hle ha)⟩
  have hjW : ∀ σ, j σ ∈ W := fun σ => (hLW _).1 σ.2.2
  obtain ⟨hPG, hPe⟩ := hA hC X M z x w i0 hE h0 XX hXX
  set P := classCocycleSumAtEveryPrime z x i0 with hPdef
  have hadd : ∀ σ ∈ W, ∀ τ ∈ W, P (σ * τ) = P σ + P τ := fun σ hσ τ hτ => by
    simp only [hPdef, classCocycleSumAtEveryPrime, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => hinj _ _ ?_
    rw [linear_beta_map_add hβ, sectionBlock_beta_period_eq_sub_atEveryPrime z (W.mul_mem hσ hτ i), sectionBlock_beta_period_eq_sub_atEveryPrime z (hσ i), ← hfix σ, sectionBlock_beta_period_eq_sub_atEveryPrime z (hτ i), map_sub]
    change σ.1 (τ.1 (x i)) - _ = _
    ring
  let π : (Fin M.h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 1 → ℤ_[p]) :=
    ⟨⟨fun a _ => l ⬝ᵥ a, fun a b => funext fun _ => dotProduct_add _ _ _⟩,
      fun t a => funext fun _ => dotProduct_smul t l a⟩
  obtain ⟨hQG, hQe⟩ := ((hC.hy _ _ z.G).2.1 P hPG).2.2.2.1 1 π
  have hHom : GaussFieldAbelConverse.Hom L1 fun σ => l ⬝ᵥ P (j σ) := by
    refine ⟨fun σ τ => ?_, fun n => ?_⟩
    · rw [← dotProduct_add, ← hadd _ (hjW σ) _ (hjW τ)]; rfl
    · obtain ⟨T, t1, t2⟩ := hQG.choose_spec.2.2 n
      refine ⟨T, fun s hs => ?_, fun σ τ hst => ?_⟩
      · obtain ⟨q, q0, q1, q2⟩ := t1 s hs
        exact ⟨q, q0, fun m => hle (q1 m), q2⟩
      · have h1 := t2 (j (τ⁻¹ * σ)) (fun s hs => by
          change τ.1.symm (σ.1 s) = s
          rw [hst s hs, RingEquiv.symm_apply_apply]) 0
        have h2 : j σ = j τ * j (τ⁻¹ * σ) := by
          change j σ = j (τ * (τ⁻¹ * σ))
          rw [mul_inv_cancel_left]
        change PadicInt.toZModPow n (l ⬝ᵥ P (j σ)) = PadicInt.toZModPow n (l ⬝ᵥ P (j τ))
        rw [h2, hadd _ (hjW _) _ (hjW _), dotProduct_add, map_add, add_eq_left, ← RingHom.mem_ker,
          PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
        exact h1
  obtain ⟨⟨D1, hD1⟩, hlast⟩ := (hC.hy _ 1 z.G).2.2 L1 x1 F1 hL1
  have he := (hlast j (fun σ => π (P σ)) (fun _ => rfl) (fun _ => hHom)).2 D1 hD1 0 k
  have hε : isCompatibleRootsOfUnity p fun n => z.G.io (eps p n) := ⟨by simp only [hC.ex.1.1, map_one],
    fun h => hC.ex.1.2.1 (z.G.io.injective (h.trans (map_one _).symm)), fun n => by rw [← map_pow, hC.ex.1.2.2]⟩
  choose c hc0' hcσ L x0 F hL D hD hcL hDc using fun ν : ℕ => hK hC hG X M z gg hG0 hgg x w i0 hE h0 (ψ ν)
    ⟨⟨ν, fun a => by rw [hψ, ← pow_mul, mul_comm, pow_mul, (isCompatibleRootsOfUnity_isPrimitiveRoot hε ν).pow_eq_one, one_pow]⟩,
      fun a ha => by rw [hinj a 0 (by rw [ha, hβ]; simp), AddChar.map_zero_eq_one]⟩
    (fun a => by rw [hψ, ← map_pow]; exact (z.G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)
  have hf : ∀ ν, c ν ^ p ^ ν ∈ L1 := fun ν => GaussFieldAbelConverse.Ch.mem_of_forall_isometricAutFixing_fixed (z.G.ext hL1) _ fun τ => by
    rw [map_pow]
    change (j τ).1 (c ν) ^ _ = _
    rw [hcσ ν _ (hjW τ), mul_pow, hψ, ← pow_mul, mul_comm _ (p ^ ν), pow_mul, (isCompatibleRootsOfUnity_isPrimitiveRoot hε ν).pow_eq_one,
      one_pow, one_mul]
  have hap : GaussFieldAbelConverse.Approx (z.G.ext hL1) (fun n => z.G.io (eps p n)) (fun σ => l ⬝ᵥ P (j σ)) fun ν => c ν ^ p ^ ν := by
    choose r hr using fun ν => exists_isCompatiblePowRoots (p := p) (c ν)
    have hrf : ∀ ν, isCompatiblePowRoots p (c ν ^ p ^ ν) fun n => r ν (n - ν) ^ p ^ (ν - n) := fun ν =>
      ⟨by simp [(hr ν).1], fun n => by
        rcases lt_or_ge n ν with h | h
        · simp only [show n + 1 - ν = n - ν by omega, show ν - n = ν - (n + 1) + 1 by omega, pow_succ, pow_mul]
        · simp only [show n + 1 - ν = n - ν + 1 by omega, show ν - n = 0 by omega, show ν - (n + 1) = 0 by omega,
            pow_zero, pow_one, (hr ν).2]⟩
    choose κ hκ using fun ν => exists_isKummerMap_of_isCompatiblePowRoots (z.G.ext hL1) hε (hf ν) (pow_ne_zero _ (hc0' ν)) (hrf ν)
    refine ⟨_, κ, fun ν => ⟨hf ν, pow_ne_zero _ (hc0' ν), hrf ν, hκ ν, fun σ => ?_⟩⟩
    have h1 := hκ ν σ ν
    simp only [Nat.sub_self, pow_zero, pow_one, (hr ν).1] at h1
    have h2 := (hcσ ν _ (hjW σ)).symm.trans h1
    rw [hψ] at h2
    haveI : NeZero (p ^ ν) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    exact ZMod.val_injective _ ((isCompatibleRootsOfUnity_isPrimitiveRoot hε ν).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (mul_right_cancel₀ (hc0' ν) h2))
  have lim := ((hG.eta p _ (z.G.ext hL1) _ z.G.rt (fun i σ => z.G.κ i (j σ)) D1
    ⟨hε, fun i => ⟨(z.G.kum i).1, fun σ n => (z.G.kum i).2 (j σ) n⟩⟩ hD1).1 _ hHom).2.1 _ hap k
  have e1 : z.G.θ k * ∑ i, z.G.zp (l i) * ∑ x ∈ XX, (z.m x : z.G.CC) * z.eta x i k =
      GaussFieldAbelConverse.eta (z.G.ext hL1) (fun n => z.G.io (eps p n)) D1 (fun σ => l ⬝ᵥ P (j σ)) k := by
    refine Eq.trans ?_ he
    rw [hQe, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hPe]; simp [π]
  rw [e1]
  refine lim.congr fun ν => ?_
  rw [(hDU _ z.G L1 (L ν) _ _ _ _ hL1 (hL ν) D1 (D ν) hD1 (hD ν)).1 k _ (hf ν) ((L ν).pow_mem (hcL ν) _),
    derivation_pow_of_eq_mul (hD ν k).2.2.1 (hcL ν) (v := -val z.β (ψ ν) (gg k)) (by rw [hDc]; ring),
    mul_div_cancel_right₀ _ (pow_ne_zero _ (hc0' ν))]
  push_cast
  ring

theorem eigensectionDeterminantFormula_holds₂_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) : eigensectionDeterminantFormula₂AtEveryPrime p :=
  eigensectionDeterminantFormula_of_parts₂_atEveryPrime etaClassSumFormula_holds₂_atEveryPrime (detLeadingCoeffEquations_of_twistRingHom_atEveryPrime (characterTwistRingHom_of_discFunctionProperties hC.fn)) hC hG derivationUniqueness_holds

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
