import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.AdjointShift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningProjection
open GeneralLinearForms GeneralLinearForms.LocalIntertwining GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.AdjointIdempotent

theorem main : ClassAdmissibility.St_no → RieszRepresentationOnTranslates → ClassAdmissibility.ClassInnerProductProperties → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductAdjoint → AdelicAnalysis.St_cmp → AdelicAnalysis.St_bas → St_prj := by
  intro hno hrz hipT hclsp _ hipA hcmp _ k _ _ _ _ v f p φ hp hφ
  have C := hcmp k f.n
  obtain ⟨x, hx⟩ := hno k f φ p hφ hp
  obtain ⟨xv, hxv⟩ : ∃ xv, xv = finitePlaceEmbedding v (gv v x) := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = x * xv⁻¹ := ⟨_, rfl⟩
  have hxx : x = x' * xv := by rw [hx', inv_mul_cancel_right]
  have hg1 : gv v x' = 1 := by rw [hx', hxv, map_mul, map_inv, (C.jF v _).2.1, mul_inv_cancel]
  have hcm : ∀ y, IsTrivialOffPlaces {v} y → x' * y = y * x' := fun y hy =>
    C.ext _ _ (by rw [map_mul, map_mul, hy.1, mul_one, one_mul]) fun u => by
      by_cases hu : u = v
      · subst hu; rw [map_mul, map_mul, hg1, mul_one, one_mul]
      · rw [map_mul, map_mul, hy.2 u (by simpa using hu), mul_one, one_mul]
  have hcl : ∀ u ∈ spn {v} φ, u = 0 ∨ InCuspidalClass f u := fun u hu => (em (u = 0)).imp id fun h => hclsp k f φ u {v} hφ hu h
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (G k f.n → ℂ) → ℂ, ∀ u, ℓ u = ip (fun g => u (g * x')) p := ⟨_, fun _ => rfl⟩
  have hint : ∀ u ∈ spn {v} φ, Integrable (fun g => u (g * x') * conj (p g)) (mu0 k f.n) := by
    intro u hu
    rcases hcl u hu with rfl | h
    · simp
    · exact (hipT k f u p h hp).1 x'
  have hlin : ∀ u ∈ spn {v} φ, ∀ u' ∈ spn {v} φ, ∀ a : ℂ, ℓ (a • u + u') = a * ℓ u + ℓ u' := by
    intro u hu u' hu' a
    rw [hℓ, hℓ, hℓ]
    unfold ip
    rw [← integral_const_mul, ← integral_add ((hint u hu).const_mul a) (hint u' hu')]
    refine congrArg _ (funext fun g => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨M, -, hLev⟩ := hp.choose_spec.2
  have ht : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have hinv : ∀ u ∈ spn {v} φ, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v f.n (pv v M.val), ℓ (fun g => u (g * finitePlaceEmbedding v κ)) = ℓ u := by
    intro u hu κ hκ
    rw [hℓ, hℓ]
    rcases hcl u hu with rfl | h
    · rfl
    have a1 := (hipT k f u p h hp).2.1 (x' * finitePlaceEmbedding v κ)
    have a2 := (hipT k f u p h hp).2.1 x'
    simp only [← mul_assoc] at a1
    rw [a1, a2]
    refine congrArg _ (funext fun g => ?_)
    rw [hcm _ (LocalEmbeddingSupport.on_j v C κ), _root_.mul_inv_rev, ← mul_assoc, ← hLev (finitePlaceEmbedding v κ) _ (near_j C v M κ hκ), inv_mul_cancel_right]
  obtain ⟨p', hp's, hp'⟩ := hrz k v f φ ℓ _ hφ ht hlin hinv
  refine ⟨p', hp's, ?_, ?_⟩
  · rintro rfl
    have hu0 : (fun g => φ (g * xv)) ∈ spn {v} φ := Submodule.subset_span ⟨xv, hxv ▸ LocalEmbeddingSupport.on_j v C _, rfl⟩
    have h := hp' _ hu0
    rw [innerProduct_zero_right₂, hℓ] at h
    apply hx
    rw [hxx]
    simp only [← mul_assoc]
    exact h.symm
  · intro m hm
    by_contra hq
    have hMon : ∀ y ∈ (m.mapDomain (finitePlaceEmbedding v)).support, IsTrivialOffPlaces {v} y := by
      intro y hy
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
      exact LocalEmbeddingSupport.on_j v C z
    have hqs : aJ v m p' ∈ spn {v} φ := act_mem_spn hMon hp's
    have hqc : InCuspidalClass f (aJ v m p') := (hcl _ hqs).resolve_left hq
    have hp'c : InCuspidalClass f p' := (hcl p' hp's).resolve_left fun h => hq (by rw [h]; funext g; simp [aJ, act])
    have s1 : ip (act (ad (m.mapDomain (finitePlaceEmbedding v))) (aJ v m p')) p' = ip (aJ v m p') (aJ v m p') := by
      have := hipA k f (aJ v m p') p' (ad (m.mapDomain (finitePlaceEmbedding v))) hqc hp'c
      rw [ad_ad] at this
      exact this
    have s2 := hp' _ (act_mem_spn (ad_on hMon) hqs)
    rw [hℓ, shift, hipA k f _ p _ hqc hp, shift_ad,
      act_comm (x' := x'⁻¹) (fun y hy => by rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hcm y hy, inv_mul_cancel_left]) hMon p] at s2
    have hz : (fun g => act (m.mapDomain (finitePlaceEmbedding v)) p (g * x'⁻¹)) = 0 := by
      funext g
      exact congrFun hm _
    rw [hz, innerProduct_zero_right₂] at s2
    exact (hipT k f _ _ hqc hqc).2.2 (s1.symm.trans s2)

end GeneralLinearForms.Proofs₂.LocalIntertwiningProjection
