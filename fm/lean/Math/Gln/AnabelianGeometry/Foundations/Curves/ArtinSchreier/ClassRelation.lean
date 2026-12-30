import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.AutomorphismOnValues
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard.FiniteUniformizer PadicSections.G.ArtinSchreierPicard.AutomorphismOnValues

theorem A3_of : A3 := by
  intro l f k F _ _ _ Y w s g hA hOn hsY hsw hg D hD
  have : Fact l.Prime := ⟨hA.1⟩
  have := hA.2.2.1
  have := hA.2.2.2.1
  obtain ⟨Q, hQ, hu⟩ := FunctionFieldMap.artinSchreier_model_po_holds l k F Y w hA
  have hdeg : ∀ V : HPlace k F, V.deg = 1 :=
    (PadicSections.V.CBaseT_base k F (ArtinSchreierExistence₂.artinSchreier_model_ff_holds l k F Y w hA)).2.2.2.2.2.1
  set L : ℤ := (l : ℤ) ^ (2 * f) with hL
  let φ : HDiv k F →+ HDiv k F := HDiv.push s - L • AddMonoidHom.id _ +
    (L - 1) • ((zmultiplesHom (HDiv k F) (Finsupp.single Q (1 : ℤ))).comp (degHom k F))
  have hφ : ∀ E, φ E ∈ Prin k F := by
    intro E
    refine Finsupp.induction_linear E ?_ ?_ ?_
    · rw [map_zero]; exact zero_mem _
    · intro D1 D2 h1 h2; rw [map_add]; exact add_mem h1 h2
    · intro V n
      have e : Finsupp.single V n = n • Finsupp.single V (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e, map_zsmul]
      refine zsmul_mem ?_ n
      have hpush : HDiv.push s (Finsupp.single V 1) = Finsupp.single (HPlace.push s V) 1 := by
        simp [HDiv.push, Finsupp.mapDomain_single]
      have hdg : degHom k F (Finsupp.single V 1) = 1 := by
        simp [degHom, HDiv.deg, Finsupp.sum_single_index, hdeg V]
      have hval : φ (Finsupp.single V 1) = Finsupp.single (HPlace.push s V) 1 - L • Finsupp.single V 1 +
          (L - 1) • Finsupp.single Q 1 := by
        simp only [φ, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
          AddMonoidHom.id_apply, AddMonoidHom.comp_apply, hpush, hdg, zmultiplesHom_apply, one_smul]
      rw [hval]
      by_cases hYV : Y ∈ V.1
      · obtain ⟨c, d, hc, hd⟩ := coords hA V hYV
        have hr := rel hA hc hd
        have hc' := push_val s g hOn V Y c hsY hc
        have hd' := push_val s g hOn V w d hsw hd
        rw [hg] at hc' hd'
        have hit := iter hA Q hQ f d c hr.symm V (HPlace.push s V) ⟨hc, hd⟩ ⟨hc', hd'⟩
        rw [cl, cl, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq] at hit
        have h2 := neg_mem hit
        convert h2 using 1
        rw [smul_sub, sub_smul, one_smul]
        abel
      · have hVQ : V = Q := hu V hYV
        subst hVQ
        have hsY' : s.σ.symm Y = Y := by rw [RingEquiv.symm_apply_eq]; exact hsY.symm
        have hpQ : HPlace.push s V = V := hu _ (by
          intro hm
          apply hYV
          have hm' : s.σ.symm Y ∈ V.1 := hm
          rwa [hsY'] at hm')
        have e0 : Finsupp.single V (1 : ℤ) - L • Finsupp.single V 1 + (L - 1) • Finsupp.single V 1 = 0 := by
          rw [sub_smul, one_smul]; abel
        rw [hpQ, e0]
        exact zero_mem _
  have h := hφ D
  have hD0 : degHom k F D = 0 := hD
  simp only [φ, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
    AddMonoidHom.id_apply, AddMonoidHom.comp_apply, hD0, map_zero, smul_zero, add_zero] at h
  convert h using 2
  rw [hL, ← natCast_zsmul]
  push_cast
  rfl
end PadicSections.G.ArtinSchreierPicard
