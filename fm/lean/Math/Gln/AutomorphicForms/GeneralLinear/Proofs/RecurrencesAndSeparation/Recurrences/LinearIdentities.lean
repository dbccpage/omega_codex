import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SmoothedCuspForms.OpenStabilizer
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.ConvolutionEigenfunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.TranslateLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.RecurrenceLinearIdentities
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.ClassClosureUnderAction GeneralLinearForms.Proofs₂.ConvolutionEigenfunction GeneralLinearForms.Proofs₂.RecurrenceEigenvector

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def InheritsLinearIdentities (v : Pl k) (F₀ F : G k n → ℂ) : Prop := ∀ μ : G k n →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces {v} y) → act μ F₀ = 0 → act μ F = 0

theorem lin_id (C : AdelicGLComponentProperties k n) {v : Pl k} {F₀ F : G k n → ℂ} (h : InheritsLinearIdentities v F₀ F) {ι : Type} (s : Finset ι) (x : ι → GL (Fin n) (v.adicCompletion k)) (c : ℂ)
    (h0 : ∀ g, ∑ i ∈ s, F₀ (g * finitePlaceEmbedding v (x i)) = c * F₀ g) : ∀ g, ∑ i ∈ s, F (g * finitePlaceEmbedding v (x i)) = c * F g := by
  have ev : ∀ (Φ : G k n → ℂ) g, act (∑ i ∈ s, Finsupp.single (finitePlaceEmbedding v (x i) : G k n) (1 : ℂ) + Finsupp.single 1 (-c)) Φ g = ∑ i ∈ s, Φ (g * finitePlaceEmbedding v (x i)) - c * Φ g := fun Φ g => by
    rw [act_add_left₂, act_finset_sum_left]
    show (∑ i ∈ s, act _ Φ) g + act _ Φ g = _
    rw [Finset.sum_apply, act_single, mul_one]
    simp only [act_single, one_mul]
    ring
  have on : ∀ y ∈ (∑ i ∈ s, Finsupp.single (finitePlaceEmbedding v (x i) : G k n) (1 : ℂ) + Finsupp.single 1 (-c)).support, IsTrivialOffPlaces {v} y := fun y hy => by
    rcases Finset.mem_union.1 (Finsupp.support_add hy) with h1 | h1
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum h1)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hi)]
      exact on_jFin C v _
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h1)]
      exact ⟨map_one _, fun w _ => map_one _⟩
  intro g
  have := congrFun (h _ on (funext fun g => by rw [ev, h0, sub_self]; rfl)) g
  rw [ev] at this
  exact sub_eq_zero.1 this

theorem tr_id (C : AdelicGLComponentProperties k n) {v : Pl k} {F₀ F : G k n → ℂ} (h : InheritsLinearIdentities v F₀ F) (x : GL (Fin n) (v.adicCompletion k)) (h0 : ∀ g, F₀ (g * finitePlaceEmbedding v x) = F₀ g) : ∀ g, F (g * finitePlaceEmbedding v x) = F g := fun g => by
  have := lin_id C h ({()} : Finset Unit) (fun _ => x) 1 (fun g => by simp [h0]) g
  simpa using this

structure Q [AdeleTopologyProperties k] (v : Pl k) (M : (Ad k)ˣ) (F₀ F : G k n → ℂ) : Prop where
  cont : Continuous F
  cu : IsCuspidalFunction₂ F
  cen : ∀ z, ∃ c : ℂ, ∀ g, F (blockScalarDiagonal n z * g) = c * F g
  bdd : ∃ B, ∀ g, ‖F g‖ ≤ B
  inheritsLinearIdentities₂ : InheritsLinearIdentities v F₀ F
  sat : ∀ w a, ‖pv w M.val‖ = 1 → Sat w F₀ a → Sat w F a

theorem bounded_convolution [AdeleTopologyProperties k] {M : (Ad k)ˣ} {α : G k n → ℝ} (hK : KernelsHeckeCharacters.Ker M α) {F : G k n → ℂ} (hB : ∃ c, ∀ g, ‖F g‖ ≤ c) : ∃ c, ∀ g, ‖cv α F g‖ ≤ c := by
  obtain ⟨c, hc⟩ := hB
  have hi := (GeneralLinearForms.Proofs₂.KernelConvolutionRules.integrable_kernel_mul_translate₂ hK.cont hK.cpt (F := fun _ => (1 : ℂ)) continuous_const 1).norm.mul_const c
  refine ⟨_, fun g => norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)⟩
  show ‖(α y : ℂ) * F (g * y)‖ ≤ ‖(α y : ℂ) * 1‖ * c
  rw [norm_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)

theorem step [AdeleTopologyProperties k] (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (cv1 : KernelsHeckeCharacters.KernelConvolutionProperties) {v : Pl k} {M : (Ad k)ˣ} {α : G k n → ℝ} (hK : KernelsHeckeCharacters.Ker M α) {F₀ F : G k n → ℂ}
    (hfix : ∀ y, α y ≠ 0 → ∀ g, F₀ (g * finitePlaceEmbedding v (gv v y)) = F₀ g) (h : Q v M F₀ F) : Q v M F₀ (cv α F) ∧ Lev Set.univ M (cv α F) := by
  obtain ⟨c1, c2, c3, -, -, c6⟩ := cv1 k n M α F hK h.cont
  have mv : ∀ (x : GL (Fin n) (v.adicCompletion k)) g y, (α y : ℂ) * F (g * finitePlaceEmbedding v x * y) = (α y : ℂ) * F (g * (y * (finitePlaceEmbedding v (gv v y))⁻¹) * finitePlaceEmbedding v x) := fun x g y => by
    by_cases hy : α y = 0
    · rw [hy]; simp
    · congr 1
      have e : g * finitePlaceEmbedding v x * y = g * finitePlaceEmbedding v x * (y * (finitePlaceEmbedding v (gv v y))⁻¹) * finitePlaceEmbedding v (gv v y) := by group
      rw [e, tr_id C h.inheritsLinearIdentities₂ _ (hfix y hy), mul_assoc g, ← GeneralLinearForms.GodementJacquet.LevelOpenStabiliser.comm C v y x, ← mul_assoc g]
  refine ⟨⟨c1, c3 h.cu, fun z => ?_, ?_, fun μ hμ h0 => ?_, fun w a hw ha => ?_⟩, c2⟩
  · obtain ⟨c, hc⟩ := h.cen z
    refine ⟨c, fun g => ?_⟩
    show ∫ y, (α y : ℂ) * F (blockScalarDiagonal n z * g * y) ∂Measure.haar = c * ∫ y, (α y : ℂ) * F (g * y) ∂Measure.haar
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by beta_reduce; rw [mul_assoc, hc]; ring)
  · exact bounded_convolution hK h.bdd
  · have z := h.inheritsLinearIdentities₂ μ hμ h0
    funext g
    have ex : ∀ x ∈ μ.support, x = finitePlaceEmbedding v (gv v x) := fun x hx => C.ext _ _ (by rw [(hμ x hx).1, (C.jF v _).1]) fun w => by
      by_cases e : w = v
      · subst e; rw [(C.jF w _).2.1]
      · rw [(C.jF v _).2.2 w e, (hμ x hx).2 w (by simpa using e)]
    have t1 : ∀ x ∈ μ.support, μ x * cv α F (g * x) = ∫ y, μ x * ((α y : ℂ) * F (g * (y * (finitePlaceEmbedding v (gv v y))⁻¹) * x)) ∂Measure.haar := fun x hx => by
      rw [integral_const_mul]
      congr 1
      unfold cv
      refine integral_congr_ae (.of_forall fun y => ?_)
      beta_reduce
      rw [ex x hx]
      exact mv _ g y
    have ii : ∀ x ∈ μ.support, Integrable (fun y => μ x * ((α y : ℂ) * F (g * (y * (finitePlaceEmbedding v (gv v y))⁻¹) * x))) (Measure.haar : Measure (G k n)) := fun x hx => by
      refine ((integrable_kernel_mul_translate hK h.cont (g * x)).const_mul (μ x)).congr (.of_forall fun y => ?_)
      beta_reduce
      congr 1
      rw [ex x hx]
      exact mv _ g y
    show ∑ x ∈ μ.support, μ x * cv α F (g * x) = 0
    rw [Finset.sum_congr rfl t1, ← integral_finset_sum _ ii]
    have : ∀ y, ∑ x ∈ μ.support, μ x * ((α y : ℂ) * F (g * (y * (finitePlaceEmbedding v (gv v y))⁻¹) * x)) = 0 := fun y => by
      have := congrFun z (g * (y * (finitePlaceEmbedding v (gv v y))⁻¹))
      have e : ∑ x ∈ μ.support, μ x * F (g * (y * (finitePlaceEmbedding v (gv v y))⁻¹) * x) = 0 := this
      rw [← mul_zero (α y : ℂ), ← e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [this, integral_zero]
  · have sF := h.sat w a hw ha
    refine ⟨sF.1, fun κ hκ g => c2 _ g ⟨by rw [(C.jF w κ).1]; simp, fun u hu => absurd (Set.mem_univ u) hu, fun u => ?_⟩, fun ϖ hϖ i hi g => ?_⟩
    · by_cases e : u = w
      · subst e
        rw [(C.jF u κ).2.1, hw]
        refine ⟨hκ, fun a b => ?_⟩
        rw [Matrix.sub_apply, sub_eq_add_neg]
        refine GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS.norm_add_le_of_le_adicCompletion Bs _ _ ((C.ko u κ).1 hκ a b).1 ?_
        rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
      · rw [(C.jF w κ).2.2 u e]; exact ⟨one_mem _, fun a b => by simp⟩
    · rw [← c6 w ϖ hϖ i hi sF.2.1]
      have : hecke w (blockScalarDiagonal i ϖ) F = ((√(q w) : ℂ) ^ (i * (n - i)) * a.esymm i) • F := funext fun x => sF.2.2 ϖ hϖ i hi x
      rw [this, kernelConvolution_smul]; rfl

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → SymmetricFunctions.St_cos → KernelsHeckeCharacters.St_ker → KernelsHeckeCharacters.St_nz → KernelsHeckeCharacters.KernelConvolutionProperties → St_lvl := by
  intro hb hc _ _ _ _ cusp _ _ _ cos ker nz cv1 k _ _ _ _ v f hE hopen
  have Bs := hb k
  have C := hc k f.n
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, f.φ g₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact f.cusp.ne (funext h)
  obtain ⟨U₁, hU₁, hnz⟩ := nz k f.n f.φ g₀ f.cusp.cont hg₀
  have hU₀ : (gv v : G k f.n → _) ⁻¹' {x | ∀ g, f.φ (g * finitePlaceEmbedding v x) = f.φ g} ∈ 𝓝 (1 : G k f.n) :=
    (C.cont.2.2 v).continuousAt.preimage_mem_nhds (hopen.mem_nhds (by rw [map_one]; intro g; simp))
  obtain ⟨M, α, hM, hK, hs⟩ := ker k f.n _ (inter_mem hU₁ hU₀)
  have hfix : ∀ y, α y ≠ 0 → ∀ g, f.φ (g * finitePlaceEmbedding v (gv v y)) = f.φ g := fun y hy => (hs hy).2
  have Q0 : Q v M f.φ f.φ := ⟨f.cusp.cont, (cusp k f.n _).1 f.cusp, f.cusp.cen, f.cusp.bdd, fun μ _ h => h, fun w a _ h => h⟩
  obtain ⟨Q1, -⟩ := step Bs C cv1 hK hfix Q0
  obtain ⟨Q2, -⟩ := step Bs C cv1 hK hfix Q1
  obtain ⟨Q3, L3⟩ := step Bs C cv1 hK hfix Q2
  have ne : cv α (cv α (cv α f.φ)) ≠ 0 := fun e => hnz M α hK (hs.trans Set.inter_subset_left) (by rw [e]; rfl)
  have cf := (cusp k f.n _).2 Q3.cont Q3.cu Q3.cen Q3.bdd ne
  refine ⟨_, ⟨cf, ?_, M, hM, L3⟩, Q3.inheritsLinearIdentities₂, fun a ha => ⟨ha.1, fun κ hκ => tr_id C Q3.inheritsLinearIdentities₂ κ (ha.2.1 κ hκ), fun ϖ hϖ i hi g => ?_⟩, fun i c hU => ?_⟩
  · filter_upwards [hE, GeneralLinearForms.Proofs₂.TranslateLevel.unit_ae Bs M] with w ⟨a, ha⟩ hw
    exact ⟨a, ha, Q3.sat w a hw ha⟩
  · have fin := orbit_fin cos v i ϖ hϖ hi
    have e : ∀ F : G k f.n → ℂ, ∀ g, hecke v (blockScalarDiagonal i ϖ) F g = ∑ h ∈ fin.toFinset, F (g * finitePlaceEmbedding v h.out) := fun F g => finsum_mem_eq_finite_toFinset_sum _ fin
    rw [e]
    exact lin_id C Q3.inheritsLinearIdentities₂ fin.toFinset (fun h => h.out) _ (fun g => by rw [← e]; exact ha.2.2 ϖ hϖ i hi g) g
  · obtain ⟨-, u2, ϖ, hϖ, u3⟩ := hU
    have fq : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    have := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
    refine ⟨GeneralLinearForms.GodementJacquet.LevelOpenStabiliser.open_of_lev C Bs v L3, fun x => tr_id C Q3.inheritsLinearIdentities₂ _ (u2 x), ϖ, hϖ, fun g => ?_⟩
    rw [finsum_eq_sum_of_fintype]
    exact lin_id C Q3.inheritsLinearIdentities₂ Finset.univ _ c (fun g => by rw [← finsum_eq_sum_of_fintype]; exact u3 g) g

end GeneralLinearForms.Proofs₂.RecurrenceLinearIdentities
