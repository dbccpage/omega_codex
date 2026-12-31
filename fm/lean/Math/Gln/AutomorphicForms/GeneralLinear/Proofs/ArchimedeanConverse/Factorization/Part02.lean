import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.Part03

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorizationSecondPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.FactorizationKernelMean
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem prod_mul_realEmbed_eq (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (τ : k →+* ℂ) (x₀ : GL (Fin n) (EE k)) (x : GL (Fin n) ℝ) :
    ∏ i, w i (A.gI i (x₀ * A.infinitePlaceEmbedding₃ τ x)) = w τ (A.gI τ x₀ * x) * ∏ i ∈ Finset.univ.erase τ, w i (A.gI i x₀) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ), map_mul, realComponent_realEmbed, if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [map_mul, realComponent_realEmbed, if_neg (Finset.ne_of_mem_erase hi), mul_one]

theorem prod_update_realComponent_eq (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (τ : k →+* ℂ) (v : GL (Fin n) ℝ → ℂ) (x₀ : GL (Fin n) (EE k)) :
    ∏ i, Function.update w τ v i (A.gI i x₀) = v (A.gI τ x₀) * ∏ i ∈ Finset.univ.erase τ, w i (A.gI i x₀) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

section
variable [IsTotallyReal k] [AdeleTopologyProperties k]

theorem exists_kernel_at_place (hker : RealPlaceWhittakerKernels) {A : UniformInfinitePlaces k ℝ (k →+* ℂ)} {S : Finset (Pl k)} {M a β ω r r' r₀ κ w} {Θ : G k (m + 1) → ℂ} (J : InductionStepProperty A (m + 1) r r')
    (hq : GlobalWhittakerConditions A S M a β ω r Θ) (hF : WhittakerFactorsAtInfinity A 1 Θ κ w) (hκ : κ 1 ≠ 0) (hw : ∀ i, w i 1 ≠ 0) (τ : k →+* ℂ) (hk : LocalWhittakerConditions r₀ (β τ) (w τ)) :
    ∃ κ₁ : GL (Fin (m + 1)) ℝ → ℂ, GlobalWhittakerConditions A S M a β ω r (cJ A τ κ₁ Θ) ∧ WhittakerFactorsAtInfinity A 1 (cJ A τ κ₁ Θ) κ (Function.update w τ (cvR (w τ) κ₁)) ∧ cvR (w τ) κ₁ 1 ≠ 0 ∧
      WCc 1 (cvR (w τ) κ₁) ∧ GG volume (MonoidHom.id _) (β τ) (cvR (w τ) κ₁) := by
  have Jq := J S M a β ω Θ hq
  obtain ⟨c1, c2, -, ⟨ω₁, c4⟩, c5⟩ := hk
  have hF2 : ∀ y x, glInfiniteComponent y = 1 → co (1 : k) 0 Θ (y * jE x) = κ y * ∏ i, w i (A.gI i x) := by
    have := hF.2
    rwa [Int.cast_one] at this
  set P : ℂ := ∏ i ∈ Finset.univ.erase τ, w i 1 with hP
  have P0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw i
  have c0 : κ 1 * P ≠ 0 := mul_ne_zero hκ P0
  have ev : ∀ x, co (1 : k) 0 Θ (1 * jA A τ x) = w τ x * (κ 1 * P) := fun x => by
    have h := hF2 1 (1 * A.infinitePlaceEmbedding₃ τ x) (map_one _)
    rw [prod_mul_realEmbed_eq] at h
    simp only [map_one, one_mul] at h
    show co (1 : k) 0 Θ (1 * jE (A.infinitePlaceEmbedding₃ τ x)) = _
    rw [one_mul, h, hP]; ring
  obtain ⟨C, hC⟩ := Jq.2.1 1
  have c3 : ∀ x, ‖w τ x‖ ≤ C / ‖κ 1 * P‖ * bn x ^ r' := fun x => by
    have h := hC τ x
    rw [ev, norm_mul] at h
    have hp := norm_pos_iff.2 c0
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    exact h
  have hη : 0 < ‖w τ 1‖ / 2 := by have := norm_pos_iff.2 (hw τ); linarith
  obtain ⟨δ, hδ, hn⟩ := exists_norm_sub_le_near_one c1 hη
  obtain ⟨b, κ₁, a', -, b0, bs, bi, b1, κm, κi, hcta, H⟩ := hker m 1 r' δ (Or.inl rfl) hδ
  have ha : a' 1 = 1 := by
    have := hcta.2.1
    rwa [if_pos rfl] at this
  have Jk := Jq.2.2 τ κ₁ κm κi
  obtain ⟨H1, H2, H3⟩ := H (w τ) _ ω₁ c1 c2 c3 c4
  refine ⟨κ₁, Jk.1, ⟨hF.1, fun y x hy => ?_⟩, ?_, ?_, H3 _ c5⟩
  · rw [Int.cast_one, Jk.2.1, prod_update_realComponent_eq, mul_comm (cvR _ _ _), ← mul_assoc, mul_comm]
    show _ = GeneralLinearIntegral volume (fun t => w τ (A.gI τ x * t) * κ₁ t) * _
    rw [← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const]
    congr 1
    funext t
    have e : y * jE x * jA A τ t = y * jE (x * A.infinitePlaceEmbedding₃ τ t) := by
      rw [map_mul, mul_assoc]; rfl
    rw [e, hF2 _ _ hy, prod_mul_realEmbed_eq]; ring
  · have h := H1 1
    rw [map_one, ha, one_mul] at h
    rw [h]
    intro h0
    have := mean c1 hη.le hn b0 bs bi b1
    rw [h0, zero_sub, norm_neg] at this
    linarith
  · have := H2
    rwa [Int.cast_one] at this

end

theorem main : ConverseTheoremPreliminaries.St_base → RealPlaceWhittakerKernels → StabilityUnderRealConvolution → FactorisableVectorOfFactorisation := by
  intro _ hker hJ k _ _ _ _ A m S M a β ω r r₀ κ w Θ hM ha hq hF hκ hW
  obtain ⟨r', J'⟩ := hJ k A (m + 1) r
  have J : InductionStepProperty A (m + 1) r r' := J'
  have ind : ∀ s : Finset (k →+* ℂ), ∃ (w' : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) (Θ' : G k (m + 1) → ℂ), GlobalWhittakerConditions A S M a β ω r Θ' ∧ WhittakerFactorsAtInfinity A 1 Θ' κ w' ∧ (∀ τ, w' τ 1 ≠ 0) ∧
      (∀ τ ∈ s, WCc 1 (w' τ) ∧ GG volume (MonoidHom.id _) (β τ) (w' τ)) ∧ ∀ τ ∉ s, w' τ = w τ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨w, Θ, hq, hF, fun τ => (hW τ).2, fun τ hτ => absurd hτ (Finset.notMem_empty _), fun _ _ => rfl⟩
    | insert τ₀ s hs ih =>
      obtain ⟨w', Θ', q1, q2, q3, q4, q5⟩ := ih
      have hk : LocalWhittakerConditions r₀ (β τ₀) (w' τ₀) := by rw [q5 τ₀ hs]; exact (hW τ₀).1
      obtain ⟨κ₁, p1, p2, p3, p4, p5⟩ := exists_kernel_at_place hker J q1 q2 hκ q3 τ₀ hk
      refine ⟨_, _, p1, p2, fun τ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
      · by_cases e : τ = τ₀
        · subst e; rw [Function.update_self]; exact p3
        · rw [Function.update_of_ne e]; exact q3 τ
      · by_cases e : τ = τ₀
        · subst e; rw [Function.update_self]; exact ⟨p4, p5⟩
        · rw [Function.update_of_ne e]; exact q4 τ ((Finset.mem_insert.1 hτ).resolve_left e)
      · rw [Finset.mem_insert, not_or] at hτ
        rw [Function.update_of_ne hτ.1]; exact q5 τ hτ.2
  obtain ⟨w', Θ', q1, q2, q3, q4, -⟩ := ind Finset.univ
  exact ⟨w', Θ', ⟨⟨r, q1.1⟩, q1.2.1, fun z => ⟨ω z, q1.2.2.1 z⟩, fun u hu => ⟨q1.2.2.2.1 u hu, ha u hu⟩, q1.2.2.2.2.1, hM, q1.2.2.2.2.2, q2, hκ,
    fun τ => q4 τ (Finset.mem_univ _)⟩, q3⟩

end GeneralLinearForms.Proofs₂.FactorizationSecondPart
