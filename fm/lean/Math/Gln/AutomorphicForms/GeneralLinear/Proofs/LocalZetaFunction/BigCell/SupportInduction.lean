import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.InnerOuterIntegrals
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellSupportInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i n : ℕ}

theorem step (hb : AdelicAnalysis.St_bas) (hm : ReductionTheory.St_mat) (hl2 : GodementJacquet.St_lcF2) (hnu : GodementJacquet.St_nu) (hch : ScaledCharacterConductor) (hcs : St_cs) (hE : UnipotentSubgroupsCompact) (hP : St_nrP)
    (hq : NumberFieldPlaces.St_q1) (hlc : GodementJacquet.AdicCompletionProperMeasure) (hlin : GodementJacquet.St_lin) (ih : P k v i) : P k v (i + 1) := by
  intro c t hc ht
  have hB := hb k
  have hq2 : 2 ≤ q v := (hq k).1 v
  have : ProperSpace (v.adicCompletion k) := (hlc k v).1
  obtain ⟨μ, hμ⟩ := (hlc k v).2.1
  have := hμ
  have hl := (hlin (v.adicCompletion k) μ _ _ (hl2 k v μ hμ)).1
  obtain ⟨ρ, hχ⟩ := hch k v c hc
  obtain ⟨m, t', ε, ht', hε, hmU, hm1, hmF⟩ := hcs k v i _ ρ t hχ ht
  have hA1 : (1 : ℝ) ≤ max 1 (1 / ε) := le_max_left _ _
  have hA0 : (0 : ℝ) < max 1 (1 / ε) := by linarith
  have hmin : 0 < min 1 ‖t'‖ := lt_min one_pos (norm_pos_iff.2 ht')
  obtain ⟨t'', ht0, htl⟩ := GeneralLinearForms.Proofs₂.SupportCuttingStep.small v (min 1 ‖t'‖ / (max 1 (1 / ε) * max 1 (1 / ε))) (by positivity)
  have hAt : max 1 (1 / ε) * ‖t''‖ * max 1 (1 / ε) ≤ min 1 ‖t'‖ := by
    rw [lt_div_iff₀ (by positivity)] at htl
    nlinarith
  obtain ⟨r₁, hr₁⟩ := ih c t'' hc ht0
  obtain ⟨B, hBd⟩ := supp_bd m
  obtain ⟨r₂, _, hr₂⟩ := big hq2 (max B (1 / ε))
  refine ⟨max r₁ r₂, fun r hr J ν hJ hν F hFU hFL g hg => ?_⟩
  have hrr₁ : r ≥ r₁ := (le_max_left _ _).trans hr
  have hrr₂ : r ≥ r₂ := (le_max_right _ _).trans hr
  have hJU : ∀ y ∈ J, Uni y := fun y hy => ((hJ y).1 hy).1
  have hJc : IsCompact (J : Set (GL (Fin (i + 1)) (v.adicCompletion k))) := by
    obtain ⟨J₀, hJ₀, hc₀⟩ := (hE k v (i + 1)).1 r
    have : J = J₀ := SetLike.ext fun y => (hJ y).trans (hJ₀ y).symm
    rwa [this]
  obtain ⟨J', hJ', hcJ'⟩ := (hE k v i).1 r
  obtain ⟨ν', hν'⟩ := hnu (v.adicCompletion k) i J' hcJ'
  have hsJ : ∀ y ∈ m.support, y ∈ J := fun y hy => (hJ y).2 ⟨hmU y hy, fun a b hab =>
    (hBd y hy a b).trans ((le_max_left _ _).trans (hr₂ r hrr₂ _ (by have : a.val < b.val := hab; omega)))⟩
  have norms_le_uniformBound : ∀ p : Blk (i + 1) 1, 1 / ε ≤ (q v : ℝ) ^ (r * (p.1.2.val : ℤ)) := fun p =>
    (le_max_right _ _).trans (hr₂ r hrr₂ _ (by have := p.2.2; omega))
  obtain ⟨-, hL1, hV1⟩ := hmF F (fun x g => hFU _ g (uni_uni _)) hFL
  have hF1U : ∀ y g, Uni y → act m F (y * g) = act m F g := by
    intro y g hy
    unfold act
    simp only [mul_assoc, hFU y _ hy]
  have hF1c : Continuous (act m F) := continuous_of_Lj_id hB ht' hL1
  have hg1 : eN v c ν (act m F) g ≠ 0 := by
    rw [unipotentMean_act hm hB hχ hν hJU hJc (continuous_of_Lj_id hB ht hFL) m hsJ hm1 g]; exact hg
  obtain ⟨y, hyJ, hy⟩ := nu_ex hν _ hg1
  obtain ⟨u, A, d, z, hz⟩ := van_cell hε hV1 (g * y) (left_ne_zero_of_mul hy)
  have hzJ : uni z ∈ J := (uni_mem hq2 hJ z).2 fun p => (van_bd hε hV1 u A d z (hz ▸ left_ne_zero_of_mul hy) p).trans (norms_le_uniformBound p)
  have hy₁ : uni z * y⁻¹ ∈ J := J.mul_mem hzJ (J.inv_mem hyJ)
  have hgd : g = uni u * (bl A d * wb i 1) * (uni z * y⁻¹) := by
    rw [← mul_assoc, eq_mul_inv_iff_mul_eq, hz]; group
  have hE0 : eN v c ν (act m F) (bl A d * wb i 1) ≠ 0 := by
    intro e
    apply hg1
    rw [hgd, eN_mul_right_eq_psN_mul hm hχ hν hJU _ _ hy₁, unipotentMean_unipotent_mul hF1U _ _ (uni_uni u), e, mul_zero]
  obtain ⟨V, hV, hPf⟩ := hP k v i r μ J ν J' ν' hJ hν hJ' hν'
  have hne : eN v c ν' (FirstRowCharacterIntegral c μ (act m F) d) A ≠ 0 := by
    intro e
    apply hE0
    rw [outer hm hq2 μ hl hχ hε hV1 hF1c hJ hJ' norms_le_uniformBound A d hν' V hPf, e, mul_zero]
  obtain ⟨y₂, t₂, y₃, hy₃, hU₂, hA⟩ := hr₁ r hrr₁ J' ν' hJ' hν' _ (fun y a hy => lastRowIntegral_unipotent_mul hF1U d y a hy)
    (Lj_id_Gf hB hε hV1 hL1 hA1 (le_max_right _ _) (hAt.trans (min_le_left _ _)) (hAt.trans (min_le_right _ _)) d) A hne
  obtain ⟨t₃, ht₃⟩ := asm u d y₂ y₃ t₂
  refine ⟨uni u * bl y₂ 1, t₃, io y₃ * (uni z * y⁻¹), J.mul_mem (lowerEmbedding_mem_boundedUnipotent hq2 hJ hJ' hy₃) hy₁, U_mul (hm _ _) (uni_uni u) (unipotent_blockDiagonal_one hU₂), ?_⟩
  rw [hgd, ← mul_assoc (uni u), hA, ht₃, mul_assoc]

theorem all (hb : AdelicAnalysis.St_bas) (hm : ReductionTheory.St_mat) (hl2 : GodementJacquet.St_lcF2) (hnu : GodementJacquet.St_nu) (hch : ScaledCharacterConductor) (hcs : St_cs) (hE : UnipotentSubgroupsCompact) (hP : St_nrP)
    (hq : NumberFieldPlaces.St_q1) (hlc : GodementJacquet.AdicCompletionProperMeasure) (hlin : GodementJacquet.St_lin) : ∀ n, P k v n
  | 0 => P0 hm
  | n + 1 => step hb hm hl2 hnu hch hcs hE hP hq hlc hlin (all hb hm hl2 hnu hch hcs hE hP hq hlc hlin n)

theorem main : AdelicAnalysis.St_bas → ReductionTheory.St_mat → GodementJacquet.St_lcF2 → GodementJacquet.St_nu → ScaledCharacterConductor → St_cs → UnipotentSubgroupsCompact → St_nrP → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.TwistedMeanSupport := by
  intro hb hm hl2 hnu hch hcs hE hP _ hq hlc hlin _ _ _ _ k _ _ v n c t hc ht
  obtain ⟨r₀, h⟩ := all hb hm hl2 hnu hch hcs hE hP hq hlc hlin n c t hc ht
  refine ⟨r₀, fun r hr J ν hJ hν χ F hF hL g hg => h r hr J ν hJ hν F (fun y g hy => ?_) hL g hg⟩
  have d1 : (dg (fun _ => 1) : GL (Fin n) (v.adicCompletion k)) = 1 := by
    apply Units.ext; simp [dg]
  have h1 := hF y (fun _ => 1) g hy
  have h2 := hF 1 (fun _ => 1) g (U_one (hm _ n))
  rw [d1, mul_one] at h1 h2
  rw [one_mul] at h2
  rw [h1, ← h2]

end GeneralLinearForms.Proofs₂.BigCellSupportInduction
