import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.CountableReductionSecond
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex TopologicalSpace
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureRelations
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.SpectralRelationsReduction
open LocalCorrespondence (lf)

theorem countableEquivarianceReduction_holds : CountableEquivarianceReduction := by
  intro k _ _ r T w ψ hψc hψ1
  have : SecondCountableTopology ((lf w.1).G r) := scG w.1 r
  have := secondCountableTopology_localProduct T r
  let N : Set ((lf w.1).G r) := {n | n.val.BlockTriangular id ∧ ∀ i, n.val i i = 1}
  obtain ⟨D', hD'c, hD'd⟩ := exists_countable_dense N
  let Q : Set ((lf w.1).G r × (GT T r → ℂ)) :=
    {q | q.1 ∈ N ∧ IsLocallyConstant q.2 ∧ HasCompactSupport q.2 ∧ q.1 ∈ Subtype.val '' D' ∧
      ∃ U : Set (GT T r), IsOpen U ∧ IsCompact U ∧ q.2 = U.indicator 1}
  refine ⟨Q, ?_, fun q hq => ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2.1⟩, ?_⟩
  · refine (((hD'c.image Subtype.val).prod (cpt_open_countable (GT T r))).image
      (fun p : (lf w.1).G r × Set (GT T r) => (p.1, p.2.indicator (1 : GT T r → ℂ)))).mono ?_
    rintro ⟨n, f⟩ ⟨-, -, -, hn, U, hUo, hUc, rfl⟩
    exact ⟨(n, U), ⟨hn, hUo, hUc⟩, rfl⟩
  intro K hK n hn1 hn2 h hlc hcs
  obtain ⟨c, hc, -⟩ := SymplecticTransfer.exists_conductor (F := k) (v := w.1) ψ hψc hψ1
  let sd : (lf w.1).G r → (lf w.1).K := fun m => ∑ i, ∑ j, if i.val + 1 = j.val then m.val i j else 0
  have hsd : Continuous sd := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    by_cases e : i.val + 1 = j.val
    · simpa [e] using Units.continuous_val.matrix_elem i j
    · simpa [e] using continuous_const
  have key : ∀ U : Set (GT T r), IsOpen U → IsCompact U → IsLocallyConstant (U.indicator (1 : GT T r → ℂ)) →
      HasCompactSupport (U.indicator (1 : GT T r → ℂ)) →
      K (fun z : GT T r => U.indicator 1 (Pi.mulSingle w n⁻¹ * z)) =
        ((ψ (∑ i, ∑ j, if i.val + 1 = j.val then n.val i j else 0) : ℂ))⁻¹ * K (U.indicator 1) := by
    intro U hUo hUc hUlc hUcs
    obtain ⟨V, hV, hVU⟩ := compact_open_separated_mul_left hUc hUo subset_rfl
    let f : (lf w.1).G r → GT T r := fun m => Pi.mulSingle w (n⁻¹ * m)
    have hf : Continuous f := (continuous_mulSingle w).comp (continuous_const_mul _)
    have hfn : f n = 1 := by simp [f]
    have A1 : f ⁻¹' (V ∩ V⁻¹) ∈ 𝓝 n := hf.continuousAt.preimage_mem_nhds (by
      rw [hfn]; exact inter_mem hV (inv_mem_nhds_one _ hV))
    have hq : (0 : ℝ) < SymplecticTransfer.qv w.1 ^ c := zpow_pos (SymplecticTransfer.residueCard_pos₃ w.1) c
    have A2 : {m | ‖sd m - sd n‖ < SymplecticTransfer.qv w.1 ^ c} ∈ 𝓝 n :=
      (isOpen_lt (continuous_norm.comp (hsd.sub continuous_const)) continuous_const).mem_nhds (by
        show ‖sd n - sd n‖ < _
        rw [sub_self, norm_zero]; exact hq)
    obtain ⟨O, hOsub, hOo, hnO⟩ := mem_nhds_iff.1 (inter_mem A1 A2)
    obtain ⟨d, hdO, hdD⟩ := hD'd.inter_open_nonempty (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtype_val)
      ⟨⟨n, hn1, hn2⟩, hnO⟩
    set m : (lf w.1).G r := d.1 with hmdef
    obtain ⟨hm1, hm2⟩ := hOsub hdO
    have hg : f m ∈ V ∧ (f m)⁻¹ ∈ V := hm1
    have hmn : Pi.mulSingle w m⁻¹ = (f m)⁻¹ * Pi.mulSingle w n⁻¹ := by
      simp only [f, ← Pi.mulSingle_inv, ← Pi.mulSingle_mul]
      congr 1; group
    have C1 : (fun z : GT T r => U.indicator (1 : GT T r → ℂ) (Pi.mulSingle w m⁻¹ * z)) =
        fun z : GT T r => U.indicator (1 : GT T r → ℂ) (Pi.mulSingle w n⁻¹ * z) := by
      funext z
      have hiff : (f m)⁻¹ * (Pi.mulSingle w n⁻¹ * z) ∈ U ↔ Pi.mulSingle w n⁻¹ * z ∈ U := by
        constructor
        · intro hy
          have := hVU (Set.mul_mem_mul hg.1 hy)
          simpa [mul_assoc] using this
        · intro hy
          exact hVU (Set.mul_mem_mul hg.2 hy)
      rw [hmn, mul_assoc]
      by_cases hy : Pi.mulSingle w n⁻¹ * z ∈ U
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.2 hy)]; rfl
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h' => hy (hiff.1 h'))]
    have hm2' : ‖sd m - sd n‖ < SymplecticTransfer.qv w.1 ^ c := hm2
    have C2 : ψ (sd m) = ψ (sd n) := by
      have e : sd m = sd n + (sd m - sd n) := (add_sub_cancel _ _).symm
      calc ψ (sd m) = ψ (sd n + (sd m - sd n)) := congrArg ψ e
        _ = ψ (sd n) * ψ (sd m - sd n) := AddChar.map_add_eq_mul ψ _ _
        _ = ψ (sd n) := by rw [hc _ (le_of_lt hm2'), mul_one]
    have hQm : (m, U.indicator (1 : GT T r → ℂ)) ∈ Q :=
      ⟨d.2, hUlc, hUcs, ⟨d, hdD, rfl⟩, U, hUo, hUc, rfl⟩
    have := hK _ hQm
    simp only at this
    rw [← C1, this]
    show ((ψ (sd m) : ℂ))⁻¹ * _ = _
    rw [C2]
  obtain ⟨F, hF0, hFh⟩ := lc_decomp hlc hcs
  have e1 : (fun z : GT T r => h (Pi.mulSingle w n⁻¹ * z)) =
      ∑ v ∈ F, v • fun z : GT T r => (h ⁻¹' {v}).indicator (1 : GT T r → ℂ) (Pi.mulSingle w n⁻¹ * z) := by
    funext z; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hFh]
  have e2 : h = ∑ v ∈ F, v • (h ⁻¹' {v}).indicator (1 : GT T r → ℂ) := by
    funext z; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hFh]
  have hKh : K h = ∑ v ∈ F, v * K ((h ⁻¹' {v}).indicator (1 : GT T r → ℂ)) := by
    conv_lhs => rw [e2]
    rw [map_sum K]
    simp only [map_smul, smul_eq_mul]
  rw [e1, map_sum K, hKh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hUo, hUc, hUlc, hUcs⟩ := fiber_props hlc hcs (hF0 v hv)
  rw [map_smul, key _ hUo hUc hUlc hUcs, smul_eq_mul]
  ring

end ArtinGaloisProofs.SpectralMeasureRelations
