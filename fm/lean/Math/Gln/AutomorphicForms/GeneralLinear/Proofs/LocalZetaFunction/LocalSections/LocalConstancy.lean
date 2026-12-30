import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.LocalSection
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.LocalSection
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.OnePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSectionLocalConstancy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS (KlS mem_congruenceSubgroup_iff₂)
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl (kl_normal)
open GeneralLinearForms.Proofs₂.EisensteinSectionLevel (eb loc mem_maximalCompact_of_entryBound_sub_one)
open GeneralLinearForms.Proofs₂.LocalSectionOnCell (sectionMulLastRowEntry_on_cell mem_cell_of_sectionMulLastRowEntry_ne_zero)
open GeneralLinearForms.Proofs₂.LocalZetaInvariantMeasure (norm_det_of_mem_maximalCompact₉)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i : ℕ}

theorem uni_add {R : Type} [CommRing R] {n j : ℕ} (x y : Blk n j → R) : (uni (x + y) : GL (Fin n) R) = uni x * uni y := Units.ext (by
  have : blk (x + y) = blk x + blk y := Matrix.ext fun a b => by simp only [blk, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  simp [uni, this, add_mul, mul_add, blk_mul, add_assoc])

theorem unipotentBlock_mem_maximalCompact (hb : AdeleComponentProperties k) (hc : St_cmp) {n j : ℕ} {t : v.adicCompletion k} (h1 : ‖t‖ < 1) (X : Blk n j → v.adicCompletion k) (hX : ∀ p, ‖X p‖ ≤ ‖t‖) :
    (uni X : GL (Fin n) (v.adicCompletion k)) ∈ KO v n := by
  refine mem_maximalCompact_of_entryBound_sub_one hb hc _ ‖t‖ (norm_nonneg _) h1 fun a b => ?_
  have : (uni X : GL (Fin n) (v.adicCompletion k)).val - 1 = blk X := by simp [uni]
  rw [this]
  simp only [blk, Matrix.of_apply]
  split_ifs
  · exact hX _
  · simp

theorem step (hU : EisensteinSums.BigCellFactorsUnique) (hb : AdeleComponentProperties k) (hc : St_cmp) (z : ℂ) {t t₁ s : v.adicCompletion k} (ξn : (v.adicCompletion k)ˣ →* ℂ) {F : GL (Fin i) (v.adicCompletion k) → ℂ}
    (h1 : ‖t‖ < 1) (hF : HasLevelAlong v (MonoidHom.id _) t₁ F) (hξ : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v 1 t, ξn (GeneralLinearGroup.det κ) = 1) (s1 : ‖s‖ ≤ ‖t‖) (s2 : ‖s‖ ≤ ‖t₁‖)
    {κ : GL (Fin (i + 1)) (v.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v (i + 1) (s ^ 2)) u (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k)) X
    (hX : ∀ p, ‖X p‖ ≤ ‖t‖) : sectionMulLastRowEntry v i F z t ξn (uni (i := i) u * bl a d * wb i 1 * uni (i := 1) X * κ) = sectionMulLastRowEntry v i F z t ξn (uni (i := i) u * bl a d * wb i 1 * uni (i := 1) X) := by
  have hk : uni (i := 1) X * κ * (uni (i := 1) X)⁻¹ ∈ PrincipalCongruenceSubgroup₉ v (i + 1) (s ^ 2) := by
    have := kl_normal hb (hc k (i + 1)) ((KO v (i + 1)).inv_mem (unipotentBlock_mem_maximalCompact hb hc h1 X hX)) hκ
    rwa [inv_inv] at this
  obtain ⟨u₁, α, δ, x', e, hα, hα', hδ, hδ', hx'⟩ := loc (i := i) (l := 1) hb hc ‖s‖ (norm_nonneg _) (s1.trans_lt h1) 0 (fun p => by simp) _
    (fun a b => by have := hk.2 a b; rwa [norm_pow] at this)
  rw [GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk.unipotentBlock_zero, mul_one] at e
  obtain ⟨u'', e2⟩ := GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk.par_mul u u₁ a α d δ
  have e3 : uni (i := i) u * bl a d * wb i 1 * uni (i := 1) X * κ = uni (i := i) u'' * bl (a * α) (d * δ) * wb i 1 * uni (i := 1) (x' + X) := by
    rw [uni_add, ← e2]
    calc uni (i := i) u * bl a d * wb i 1 * uni (i := 1) X * κ = uni (i := i) u * bl a d * (wb i 1 * (uni (i := 1) X * κ * (uni (i := 1) X)⁻¹)) * uni (i := 1) X := by group
      _ = _ := by rw [e]; group
  rw [e3, sectionMulLastRowEntry_on_cell hU _ _ _ _ _ _ _ _ hX, sectionMulLastRowEntry_on_cell hU _ _ _ _ _ _ _ (x' + X) fun p => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hx' p).trans s1) (hX p))]
  have f1 : F (a * α) = F a := hF α ⟨hα, fun a b => (hα' a b).trans s2⟩ a
  have f2 : ξn (GeneralLinearGroup.det (d * δ)) = ξn (GeneralLinearGroup.det d) := by
    rw [map_mul, map_mul, hξ δ ⟨hδ, fun a b => (hδ' a b).trans s1⟩, mul_one]
  have f3 : ‖(a * α).val.det‖ = ‖a.val.det‖ := by rw [Units.val_mul, det_mul, norm_mul, norm_det_of_mem_maximalCompact₉ hα, mul_one]
  have f4 : ‖(d * δ).val.det‖ = ‖d.val.det‖ := by rw [Units.val_mul, det_mul, norm_mul, norm_det_of_mem_maximalCompact₉ hδ, mul_one]
  rw [f1, f2, f3, f4]

theorem main : EisensteinSums.BigCellFactorsUnique → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → LocalSectionHasLevel := by
  intro hU bas hc k _ _ v i z t t₁ ξn F t0 h1 t10 hF hξ
  obtain ⟨s, s0, s1, s2⟩ : ∃ s : v.adicCompletion k, s ≠ 0 ∧ ‖s‖ ≤ ‖t‖ ∧ ‖s‖ ≤ ‖t₁‖ := by
    rcases le_total ‖t‖ ‖t₁‖ with h | h
    · exact ⟨t, t0, le_rfl, h⟩
    · exact ⟨t₁, t10, h, le_rfl⟩
  refine ⟨s ^ 2, pow_ne_zero _ s0, fun κ hκ g => ?_⟩
  show sectionMulLastRowEntry v i F z t ξn (g * κ) = sectionMulLastRowEntry v i F z t ξn g
  by_cases hg : sectionMulLastRowEntry v i F z t ξn g = 0
  · rw [hg]
    by_contra hne
    obtain ⟨a, d, u, X, e, hX⟩ := mem_cell_of_sectionMulLastRowEntry_ne_zero F z t ξn _ hne
    have := step hU (bas k) hc z ξn h1 hF hξ s1 s2 ((KlS (bas k) (hc k (i + 1)) v (s ^ 2)).inv_mem hκ) u a d X hX
    rw [← e, mul_inv_cancel_right, hg] at this
    exact hne this.symm
  · obtain ⟨a, d, u, X, e, hX⟩ := mem_cell_of_sectionMulLastRowEntry_ne_zero F z t ξn _ hg
    rw [e]
    exact step hU (bas k) hc z ξn h1 hF hξ s1 s2 hκ u a d X hX

end GeneralLinearForms.Proofs₂.LocalSectionLocalConstancy
