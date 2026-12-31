import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LipschitzBounds.Telescoping

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.NearIdentitySquareNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem pick (K δ₀ : ℝ) (hK : 0 ≤ K) (h0 : 0 < δ₀) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ K * δ ^ 2 ≤ 1 := by
  have hp : 0 < K + 1 := by linarith
  refine ⟨min δ₀ (min 1 (1 / (K + 1))), lt_min h0 (lt_min one_pos (by positivity)), min_le_left _ _, ?_⟩
  set δ := min δ₀ (min 1 (1 / (K + 1))) with hδ
  have hpos : 0 < δ := lt_min h0 (lt_min one_pos (by positivity))
  have h1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : δ ≤ 1 / (K + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : δ ^ 2 ≤ 1 / (K + 1) := by nlinarith
  have h4 : K * δ ^ 2 ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left h3 hK
  refine h4.trans ?_
  rw [mul_one_div, div_le_one hp]
  linarith

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.SliceMeasureIntegration → ConverseTheoremPreliminaries.ConvolutionPairingAdjoint → St_dec → St_lip → St_near := by
  intro hb hs _ hdec hlip k _ _ _ _ n M C hn
  obtain ⟨c, δ₀, hc, hδ₀, H⟩ := hlip n C hn
  obtain ⟨e, he⟩ := hdec k n
  have cmp := hb.cmp k n
  set d := (Finset.univ : Finset (k →+* ℂ)).toList.length with hd
  obtain ⟨δ, hδ, hδ', hK⟩ := pick (2 ^ (d + 1) * c) δ₀ (by positivity) hδ₀
  refine ⟨{y | Near Set.univ δ M y}, cmp.opn δ M hδ, ?_⟩
  intro φ l hφ hlev hrot hinf y hy
  obtain ⟨hy1, -, hy3⟩ := hy
  set yi : G k n := jE (glInfiniteComponent y) with hyi
  have hgi : glInfiniteComponent yi = glInfiniteComponent y := (cmp.jE _).1
  have hnear : Near Set.univ 0 M (yi⁻¹ * y) := by
    refine ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
    · rw [map_mul, map_inv, hgi, inv_mul_cancel]; simp
    · rw [map_mul, map_inv, (cmp.jE _).2 v, inv_one, one_mul]; exact hy3 v
  have e1 : (fun g => φ (g * y) - φ g) = fun g => φ (g * yi) - φ g := by
    funext g
    have := hlev (yi⁻¹ * y) (g * yi) hnear
    rw [mul_assoc, mul_inv_cancel_left] at this
    rw [this]
  have e2 := he yi fun v => (cmp.jE _).2 v
  rw [e1, e2]
  have ht := norm_translate_prod_sub_le hs hn hφ (c * δ ^ 2 * n2 φ) (Finset.univ.toList.map fun τ => infinitePlaceEmbedding _ (e τ) (gr τ yi)) (by
    intro h hh
    obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hh
    refine H k τ (e τ) φ (l τ) δ (gr τ yi) hφ (hrot _ _) ((hinf τ).1.1 _) (hinf τ).2 hδ' fun a b => ?_
    refine (gr_entry τ yi a b).trans ?_
    rw [hgi]; exact hy1)
  refine ht.trans ?_
  rw [List.length_map, ← hd]
  have hn2 := n2_nonneg φ
  have h5 : 0 ≤ c * δ ^ 2 * n2 φ := by positivity
  have h6 : 2 ^ (d + 1) * c * δ ^ 2 * n2 φ ≤ 1 * n2 φ := mul_le_mul_of_nonneg_right hK hn2
  nlinarith

end GeneralLinearForms.GodementJacquet.NearIdentitySquareNorm
