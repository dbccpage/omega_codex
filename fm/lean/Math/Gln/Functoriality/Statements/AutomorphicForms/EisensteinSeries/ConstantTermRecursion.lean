import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
namespace RecursionOfHeckeRecursion
theorem rec_lin {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Type} (tt : S → ℂ)
    (Φ : S → ℕ → E →ₗ[ℂ] ℂ) (D : ℕ) (hD : 0 < D) (κ : Fin D → ℂ) (A : Fin D → ℂ → E →L[ℂ] E)
    (hA : ∀ i, Differentiable ℂ (A i)) (R : ℝ)
    (hrec : ∀ s l w, Φ s (l + D) w = ∑ i : Fin D, κ i * Φ s (l + (i : ℕ)) (A i (tt s) w)) :
    ∃ (B : ℝ) (a : ℕ → Fin D → ℂ → E →L[ℂ] E), 1 ≤ B ∧
      (∀ l k, Differentiable ℂ (a l k) ∧ ∀ t, ‖t‖ ≤ R → ‖a l k t‖ ≤ B ^ l) ∧
      ∀ l s w, Φ s l w = ∑ k : Fin D, Φ s (k : ℕ) (a l k (tt s) w) := by
  have hC : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, ‖t‖ ≤ R → ‖A i t‖ ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (hA i).continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun t ht => (hC t ?_).trans (le_max_left _ _)⟩
    simpa using ht
  choose C hC0 hC using hC
  set B : ℝ := 1 + ∑ i, ‖κ i‖ * C i with hB
  have hS : 0 ≤ ∑ i, ‖κ i‖ * C i := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hC0 i)
  have hB1 : 1 ≤ B := by linarith
  have key : ∀ l, ∃ b : Fin D → ℂ → E →L[ℂ] E,
      (∀ k, Differentiable ℂ (b k) ∧ ∀ t, ‖t‖ ≤ R → ‖b k t‖ ≤ B ^ l) ∧
      ∀ s w, Φ s l w = ∑ k : Fin D, Φ s (k : ℕ) (b k (tt s) w) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      by_cases hl : l < D
      · refine ⟨fun k _ => if (k : ℕ) = l then ContinuousLinearMap.id ℂ E else 0, fun k => ⟨differentiable_const _, fun t _ => ?_⟩, fun s w => ?_⟩
        · have h1 : (1 : ℝ) ≤ B ^ l := one_le_pow₀ hB1
          dsimp only
          split_ifs
          · exact ContinuousLinearMap.norm_id_le.trans h1
          · simpa using zero_le_one.trans h1
        · rw [Finset.sum_eq_single (⟨l, hl⟩ : Fin D)]
          · simp
          · intro b _ hb
            have : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
            simp [this]
          · simp
      · obtain ⟨m, rfl⟩ : ∃ m, l = m + D := ⟨l - D, by omega⟩
        have ih' : ∀ i : Fin D, ∃ b : Fin D → ℂ → E →L[ℂ] E,
            (∀ k, Differentiable ℂ (b k) ∧ ∀ t, ‖t‖ ≤ R → ‖b k t‖ ≤ B ^ (m + (i : ℕ))) ∧
            ∀ s w, Φ s (m + (i : ℕ)) w = ∑ k : Fin D, Φ s (k : ℕ) (b k (tt s) w) :=
          fun i => ih _ (by have := i.2; omega)
        choose b hb hbΦ using ih'
        refine ⟨fun k t => ∑ i, κ i • (b i k t).comp (A i t), fun k => ⟨?_, fun t ht => ?_⟩, fun s w => ?_⟩
        · intro t
          refine DifferentiableAt.fun_sum fun i _ => ?_
          exact (((hb i k).1 t).clm_comp ((hA i) t)).const_smul (κ i)
        · obtain ⟨p, hp⟩ : ∃ p, m + D = p + 1 := ⟨m + D - 1, by omega⟩
          have h2 : ∀ i : Fin D, ‖κ i • (b i k t).comp (A i t)‖ ≤ ‖κ i‖ * C i * B ^ p := by
            intro i
            have h3 : B ^ (m + (i : ℕ)) ≤ B ^ p := pow_le_pow_right₀ hB1 (by have := i.2; omega)
            calc ‖κ i • (b i k t).comp (A i t)‖ = ‖κ i‖ * ‖(b i k t).comp (A i t)‖ := norm_smul _ _
              _ ≤ ‖κ i‖ * (B ^ p * C i) := by
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
                exact mul_le_mul (((hb i k).2 t ht).trans h3) (hC i t ht) (norm_nonneg _) (by positivity)
              _ = ‖κ i‖ * C i * B ^ p := by ring
          have hBp : 0 ≤ B ^ p := by positivity
          calc ‖∑ i, κ i • (b i k t).comp (A i t)‖ ≤ ∑ i, ‖κ i • (b i k t).comp (A i t)‖ := norm_sum_le _ _
            _ ≤ ∑ i, ‖κ i‖ * C i * B ^ p := Finset.sum_le_sum fun i _ => h2 i
            _ = (∑ i, ‖κ i‖ * C i) * B ^ p := by rw [Finset.sum_mul]
            _ ≤ B * B ^ p := by
              refine mul_le_mul_of_nonneg_right ?_ hBp
              linarith
            _ = B ^ (m + D) := by rw [hp, pow_succ]; ring
        · rw [hrec]
          simp_rw [hbΦ, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [map_sum]
  choose a ha haΦ using key
  exact ⟨B, a, hB1, fun l k => ha l k, fun l s w => haΦ l s w⟩
section conc
variable {K : Type} [Field K] [NumberField K] {n j : ℕ}
theorem integrable_constantTerm_of_operatorAlgebra (hO : OpAlg) (M : ConstantTermMeasure K n j) (φ : Fa K n) (hφ : IsBorelLocallyBounded φ) (y : G K n) :
    letI := M.ms; Integrable (fun z => φ (adelicUnipotent (M.x z) * y)) M.ν := by
  letI := M.ms
  haveI := M.prob
  have h := (((hO K n).2.1 φ φ 0 y hφ hφ).2.2.1 : IsBorelLocallyBounded (rt y φ))
  obtain ⟨b, hb⟩ := h.2 M.Q M.cpt
  have hm : Measurable fun z => φ (adelicUnipotent (M.x z) * y) := h.1.comp M.mx
  exact Integrable.of_bound hm.aestronglyMeasurable b
    (Eventually.of_forall fun z => hb _ (M.mem z))
theorem constantTerm_add₃ (hO : OpAlg) (M : ConstantTermMeasure K n j) (φ ψ : Fa K n) (hφ : IsBorelLocallyBounded φ) (hψ : IsBorelLocallyBounded ψ) (y : G K n) :
    M.ct (φ + ψ) y = M.ct φ y + M.ct ψ y := by
  letI := M.ms
  have := integral_add (integrable_constantTerm_of_operatorAlgebra hO M φ hφ y) (integrable_constantTerm_of_operatorAlgebra hO M ψ hψ y)
  simpa [ConstantTermMeasure.ct] using this
theorem constantTerm_smul₃ (M : ConstantTermMeasure K n j) (c : ℂ) (φ : Fa K n) (y : G K n) : M.ct (c • φ) y = c * M.ct φ y := by
  letI := M.ms
  have := integral_const_mul (μ := M.ν) c fun z => φ (adelicUnipotent (M.x z) * y)
  simpa [ConstantTermMeasure.ct] using this
def constantTermLinearForm (hO : OpAlg) (M : ConstantTermMeasure K n j) {d : ℕ} (ψ : Vec d →ₗ[ℂ] Fa K n) (h : ∀ w, IsBorelLocallyBounded (ψ w)) (y : G K n) :
    Vec d →ₗ[ℂ] ℂ where
  toFun w := M.ct (ψ w) y
  map_add' u w := by rw [map_add]; exact constantTerm_add₃ hO M _ _ (h u) (h w) y
  map_smul' c w := by rw [map_smul]; exact constantTerm_smul₃ M c _ y
theorem sol_K (hO : OpAlg) {v : Pl K} {d : ℕ} {sec : ℂ → Vec d →ₗ[ℂ] Fa K n} {c t : ℂ}
    {ψ : Vec d →ₗ[ℂ] Fa K n} (hk : HeckePreservesFamily sec v) (hs : Sol sec c t ψ) (w : Vec d) :
    ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) (ψ w) = ψ w := by
  intro k hk'
  obtain ⟨o, ho⟩ := (hO K n).2.2.2.2.1 (finitePlaceEmbeddingGL v k)
  have hP : Pres sec o (fun _ => ContinuousLinearMap.id ℂ _) :=
    ⟨differentiable_const _, fun t w => by rw [ho, hk.1 t w k hk']; rfl⟩
  have h := hs.rel o _ hP w
  rw [ho] at h
  simpa using h
end conc
end RecursionOfHeckeRecursion
theorem recursionOfHeckeRecursion_holds : RecursionOfHeckeRecursion := by
  intro hO h1 hB K _ _ n v j hj hjn M d sec c R hk
  obtain ⟨D, f, κ, hf, hrel⟩ := h1 hB hO K n v j hj hjn M
  have hoA := fun k => hk.2 (f k) (hf k)
  choose o A hP hoa using hoA
  have step : ∀ (t : ℂ) (ψ : Vec d →ₗ[ℂ] Fa K n), Sol sec c t ψ → ∀ (w : Vec d) (y : G K n),
      M.ct (ψ w) ((diagonalUniformizerElement j v : G K n) ^ D * y) =
        ∑ k : Fin D, κ k * M.ct (ψ (A k t w)) ((diagonalUniformizerElement j v : G K n) ^ (k : ℕ) * y) := by
    intro t ψ hs w y
    rw [hrel (ψ w) (hs.borelLocallyBounded w) (hs.inv w) (RecursionOfHeckeRecursion.sol_K hO hk hs w) y]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : (fun g => ∫ h, f k h * ψ w (g * finitePlaceEmbeddingGL v h)
        ∂SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (AdelicSymplecticBasics.Fv K v)))) = ψ (A k t w) := by
      rw [← hs.rel (o k) (A k) (hP k) w]
      funext g
      exact (hoa k _ g).symm
    rw [e]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · refine ⟨0, 1, fun _ k => k.elim0, le_rfl, fun l k => k.elim0, fun l t ψ hs w y => ?_⟩
    have := step t ψ hs w y
    simpa using this
  · let S := {p : ℂ × (Vec d →ₗ[ℂ] Fa K n) × G K n // Sol sec c p.1 p.2.1}
    let Φ : S → ℕ → Vec d →ₗ[ℂ] ℂ := fun s l =>
      RecursionOfHeckeRecursion.constantTermLinearForm hO M s.1.2.1 s.2.borelLocallyBounded ((diagonalUniformizerElement j v : G K n) ^ l * s.1.2.2)
    have hrec : ∀ s l w, Φ s (l + D) w = ∑ i : Fin D, κ i * Φ s (l + (i : ℕ)) (A i s.1.1 w) := by
      intro s l w
      show M.ct (s.1.2.1 w) ((diagonalUniformizerElement j v : G K n) ^ (l + D) * s.1.2.2) =
        ∑ i : Fin D, κ i * M.ct (s.1.2.1 (A i s.1.1 w)) ((diagonalUniformizerElement j v : G K n) ^ (l + (i : ℕ)) * s.1.2.2)
      rw [add_comm l D, pow_add, mul_assoc, step _ _ s.2 w]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← pow_add, add_comm (i : ℕ) l]
    obtain ⟨B, a, hB1, hb, hΦ⟩ := RecursionOfHeckeRecursion.rec_lin (fun s : S => s.1.1) Φ D hD κ A (fun i => (hP i).1) R hrec
    refine ⟨D, B, a, hB1, hb, fun l t ψ hs w y => ?_⟩
    have h := hΦ l ⟨(t, ψ, ((diagonalUniformizerElement j v : G K n) ^ l)⁻¹ * y), hs⟩ w
    have h' : M.ct (ψ w) ((diagonalUniformizerElement j v : G K n) ^ l * (((diagonalUniformizerElement j v : G K n) ^ l)⁻¹ * y)) =
        ∑ k : Fin D, M.ct (ψ (a l k t w)) ((diagonalUniformizerElement j v : G K n) ^ (k : ℕ) * (((diagonalUniformizerElement j v : G K n) ^ l)⁻¹ * y)) := h
    rw [mul_inv_cancel_left] at h'
    rw [h']
    simp only [mul_assoc]
end IsobaricSumTheory
end
