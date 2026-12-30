import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.Main
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.TorusTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.L_k37 GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

namespace GeneralLinearForms.Proofs₂.GammaRecurrenceRamified

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k}

theorem integrableOn_torusCharacter_integrand (hb : St_bas) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Mid F)
    (ht0 : t ≠ 0) (ξ : CharactersOfLevelTrivialAt v ϖ t) (i : ℕ) (τ : (v.adicCompletion k)ˣ) (g : GL (Fin n) (v.adicCompletion k)) :
    IntegrableOn (e0 v fun u => cx v ξ.1⁻¹ u * F (ai n i (τ * u) * g)) {x | ‖x‖ = 1} μ := by
  have := GeneralLinearForms.Proofs₂.SupportCuttingStep.proper (hb k) v
  have hK : IsCompact {x : v.adicCompletion k | ‖x‖ = 1} := by
    have : {x : v.adicCompletion k | ‖x‖ = 1} = Metric.sphere 0 1 := by ext x; simp
    rw [this]; exact isCompact_sphere _ _
  refine ContinuousOn.integrableOn_compact hK fun x₀ hx₀ => ?_
  obtain ⟨t', ht, hl⟩ := hF g
  have hn₀ : ‖x₀‖ = 1 := hx₀
  have h0 : x₀ ≠ 0 := ne0 hn₀
  refine (continuousWithinAt_const (b := cx v ξ.1⁻¹ (Units.mk0 x₀ h0) * F (ai n i (τ * Units.mk0 x₀ h0) * g))).congr_of_eventuallyEq ?_ (by simp [e0, h0])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x₀ (norm_pos_iff.2 ht)),
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x₀ (norm_pos_iff.2 ht0)), self_mem_nhdsWithin] with x hx hx' hx1
  have hx0 : x ≠ 0 := ne0 hx1
  rw [e0, dif_neg hx0]
  have e' : Units.mk0 x hx0 = Units.mk0 x₀ h0 * ((Units.mk0 x₀ h0)⁻¹ * Units.mk0 x hx0) := by rw [mul_inv_cancel_left]
  have e : τ * Units.mk0 x hx0 = τ * Units.mk0 x₀ h0 * ((Units.mk0 x₀ h0)⁻¹ * Units.mk0 x hx0) := by
    rw [mul_assoc, mul_inv_cancel_left]
  have hd : ∀ s : v.adicCompletion k, x ∈ Metric.closedBall x₀ ‖s‖ → ‖((Units.mk0 x₀ h0)⁻¹ * Units.mk0 x hx0 : (v.adicCompletion k)ˣ).val - 1‖ ≤ ‖s‖ := by
    intro s hs
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    have : x₀⁻¹ * x - 1 = x₀⁻¹ * (x - x₀) := by field_simp
    rw [this, norm_mul, norm_inv, hn₀, inv_one, one_mul]
    simpa [dist_eq_norm] using hs
  congr 1
  · conv_lhs => rw [e']
    rw [map_mul]
    have h1 : ξ.1⁻¹ ((Units.mk0 x₀ h0)⁻¹ * Units.mk0 x hx0) = 1 := (ξ⁻¹).2.2 _ (hd t hx')
    have h2 : cx v ξ.1⁻¹ ((Units.mk0 x₀ h0)⁻¹ * Units.mk0 x hx0) = 1 := by
      show ((ξ.1⁻¹ ((Units.mk0 x₀ h0)⁻¹ * Units.mk0 x hx0) : ℂˣ) : ℂ) = 1
      rw [h1]; rfl
    rw [h2, mul_one]
  · rw [e, singleEntryDiagonal_mul hm]
    refine hl _ (ai_mem_Kl_of_norm_sub_one_le hc i _ t' ?_ (hd t' hx)) _
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, norm_mul, norm_inv]
    rw [hx1, hn₀]; simp

theorem sum_torusCharacterCoeff_eq_zero (hb : St_bas) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Mid F)
    (ht0 : t ≠ 0) (ξ : CharactersOfLevelTrivialAt v ϖ t) (i : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) (J : ℕ → ℕ) (g : GL (Fin n) (v.adicCompletion k))
    (h : ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 → ∑ a ∈ s, c a * F (ai n i (ϖ ^ J a * u) * g) = 0) : ∑ a ∈ s, c a * torusCharacterCoeff v μ ξ i F g (J a) = 0 := by
  unfold torusCharacterCoeff
  simp only [← mul_div_assoc, ← Finset.sum_div, ← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (integrableOn_torusCharacter_integrand hb hc hm μ hF ht0 ξ i (ϖ ^ J a) g).const_mul (c a)]
  have hms : MeasurableSet {x : v.adicCompletion k | ‖x‖ = 1} := measurableSet_eq_fun continuous_norm.measurable measurable_const
  rw [setIntegral_congr_fun (g := fun _ => (0 : ℂ)) hms fun x hx => ?_]
  · simp
  · have hx0 : x ≠ 0 := ne0 hx
    simp only [e0, dif_neg hx0]
    have := h (Units.mk0 x hx0) hx
    calc _ = cx v ξ.1⁻¹ (Units.mk0 x hx0) * ∑ a ∈ s, c a * F (ai n i (ϖ ^ J a * Units.mk0 x hx0) * g) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [this, mul_zero]

theorem rel_of {φ : G k n → ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (rel : ∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, aJ v m φ = 0 → act m F = 0) :
    ∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * φ (g * finitePlaceEmbedding v x)) = 0) → ∀ g, m.sum (fun x a => a * F (g * x)) = 0 := by
  intro m h g
  refine congrFun (rel m ?_) g
  funext g'
  show (m.mapDomain (finitePlaceEmbedding v)).sum (fun y c => c * φ (g' * y)) = 0
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  exact h g'

theorem main : GodementJacquet.AdicCompletionProperMeasure → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → ReductionTheory.St_mat → SymmetricFunctions.LocalIwasawaDecomposition₃ → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.St_eM → WhittakerRays.LevelVectorsFiniteDimensional → IwahoriForms.St_g1 → IwahoriForms.LocalCharactersFiniteUnitary → LocalZetaFunction.LevelIffLocalLevel → CommonEventualRecurrence := by
  intro _ hb hc hp _ hm hi _ _ heM had hg _ hlj k _ _ _ _ v μ _ ϖ tt f φ c₀ i l h LL F c hLab hCl hPe
  have hϖ : Unif v ϖ := hLab.1
  obtain ⟨t, w, p₀, t0, t1, hp0, hw, hw1, hFl, hK⟩ := glob hb hc hm heM had hlj v hϖ f φ hCl i F (rel_of hPe.rel)
  obtain ⟨w0, w1⟩ := nrm_lt hb v hϖ
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, ∀ g, F (dg (be f.n i ϖ) * g) = θ * F g :=
    ⟨_, fun g => hPe.ty.tor (be f.n i ϖ) g fun j hj => by simp only [be]; rw [if_neg (by omega)]⟩
  have hMid : Mid F := mid_of hb hc hϖ t0 t1.le hFl
  refine ⟨p₀.scaleRoots θ, scaleRoots_ne_zero hp0 θ, fun ξ g => ?_⟩
  obtain ⟨L, ⟨y, κ, hy, hκ, e⟩, _⟩ := hi k v f.n ϖ hϖ g
  obtain ⟨k₁, hk₁⟩ := small_pow hb hϖ (localMatrixSize v y) (szv_nonneg v y)
  obtain ⟨k₂, hk₂⟩ := small_pow hb hϖ (localMatrixSize v (dg fun a => ϖ ^ L a) * localMatrixSize v (dg fun a => ϖ ^ L a)) (mul_self_nonneg _)
  refine ⟨max k₁ k₂, fun j hj => ?_⟩
  rw [auxiliaryTransform, Polynomial.sum_over_range' _ (fun _ => zero_mul _) (p₀.natDegree + 1) (by rw [natDegree_scaleRoots]; exact Nat.lt_succ_self _)]
  simp only [coeff_scaleRoots]
  refine sum_torusCharacterCoeff_eq_zero hb hc hm μ hMid hLab.2.1 ξ i _ (fun r => p₀.coeff r * θ ^ (p₀.natDegree - r)) (fun r => j + r) g fun u hu => ?_
  have hloc := loc hb hc hp hm hg v i hϖ t1 hPe.ty.ty w hw hw1 κ (hK κ hκ).1 p₀ (hK κ hκ).2 (al f.n i u * fun a => ϖ ^ L a) k₂ (fun a b _ _ => ?_) j ((le_max_right _ _).trans hj)
  · have h1 : ∀ r ∈ Finset.range (p₀.natDegree + 1), p₀.coeff r * θ ^ (p₀.natDegree - r) * F (ai f.n i (ϖ ^ (j + r) * u) * g) =
        (psi (ev v (sup i (dg (al f.n i (ϖ ^ k₁)) * y * (dg (al f.n i (ϖ ^ k₁)))⁻¹))) * θ ^ (p₀.natDegree + j)) *
          (p₀.coeff r * F (dg (al f.n i u * (fun a => ϖ ^ L a) * DiagonalPowerEntries f.n i ϖ (j + r)) * κ)) := by
      intro r hr
      have hr' : r ≤ p₀.natDegree := by have := Finset.mem_range.1 hr; omega
      rw [e, pt hb hp hm i hϖ hPe.ty.ty hθ hy _ κ k₁ (fun a b => le_trans (mul_le_mul_of_nonneg_left (norm_entry_le_localMatrixSize v y a b) (by positivity)) hk₁) u hu (j + r)
        (by have := (le_max_left k₁ k₂).trans hj; omega)]
      have : θ ^ (p₀.natDegree + j) = θ ^ (p₀.natDegree - r) * θ ^ (j + r) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hloc, mul_zero]
  · have ha1 : ∀ a : Fin f.n, ‖(al f.n i u a).val‖ = 1 := fun a => by simp only [al]; split_ifs <;> simp [hu]
    have e1 : ‖((al f.n i u * fun a => ϖ ^ L a) a).val‖ ≤ localMatrixSize v (dg fun a => ϖ ^ L a) := by
      have := norm_entry_le_localMatrixSize v (dg fun a => ϖ ^ L a) a a
      have e5 : (dg fun a => ϖ ^ L a : GL (Fin f.n) (v.adicCompletion k)).val a a = (ϖ ^ L a : (v.adicCompletion k)ˣ).val := diagonal_apply_eq _ _
      rw [e5] at this
      rw [Pi.mul_apply, Units.val_mul, norm_mul, ha1, one_mul]; exact this
    have e2 : ‖(((al f.n i u * fun a => ϖ ^ L a) b)⁻¹ : (v.adicCompletion k)ˣ).val‖ ≤ localMatrixSize v (dg fun a => ϖ ^ L a) := by
      have := norm_inv_entry_le_localMatrixSize v (dg fun a => ϖ ^ L a) b b
      have e5 : (dg fun a => ϖ ^ L a : GL (Fin f.n) (v.adicCompletion k)).inv b b = ((ϖ ^ L b)⁻¹ : (v.adicCompletion k)ˣ).val := diagonal_apply_eq _ _
      rw [e5] at this
      rw [Pi.mul_apply, mul_inv, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, ha1, inv_one, one_mul]; exact this
    calc _ ≤ localMatrixSize v (dg fun a => ϖ ^ L a) * localMatrixSize v (dg fun a => ϖ ^ L a) * ‖ϖ.val‖ ^ k₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 (norm_nonneg _) (szv_nonneg v _)) (by positivity)
      _ = ‖ϖ.val‖ ^ k₂ * (localMatrixSize v (dg fun a => ϖ ^ L a) * localMatrixSize v (dg fun a => ϖ ^ L a)) := by ring
      _ ≤ 1 := hk₂

end GeneralLinearForms.Proofs₂.GammaRecurrenceRamified
