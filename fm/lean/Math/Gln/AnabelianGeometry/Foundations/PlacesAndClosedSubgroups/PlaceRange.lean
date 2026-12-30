import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

open Polynomial PadicSections.K.IntegralClosureLeadingCoeff

namespace PadicSections.G.HR

theorem place_range_on_integralClosure (K L Ω : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [Field Ω] (W : ValuationSubring L) (π₁ π₂ : W →+* Ω)
    (hA : ∀ (a : L) (ha : a ∈ W), a ∈ PadicSections.K.S3ValT.A0 K L W → π₁ ⟨a, ha⟩ = π₂ ⟨a, ha⟩)
    (b : L) (hb : b ∈ (integralClosure (PadicSections.K.S3ValT.A0 K L W) L).toSubring) :
    ∃ (b' : L) (hb' : b' ∈ (integralClosure (PadicSections.K.S3ValT.A0 K L W) L).toSubring),
      π₂ ⟨b, intCl_le _ W inf_le_left b hb⟩ = π₁ ⟨b', intCl_le _ W inf_le_left b' hb'⟩ := by
  have hbalg : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  set q := (minpoly K b).map (algebraMap K L) with hq
  have hqs : q.Splits := Normal.splits inferInstance b
  have hqm : q.Monic := (minpoly.monic hbalg).map _
  have hrB : ∀ r ∈ q.roots, r ∈ (integralClosure (PadicSections.K.S3ValT.A0 K L W) L).toSubring := by
    intro r hr
    have hc : IsConjRoot K b r := (isConjRoot_iff_mem_minpoly_aroots hbalg).mpr hr
    obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
    have hr' : r = σ.symm b := by rw [← hσ]; simp
    rw [hr']
    exact PadicSections.K.S3ValT.mem_smul K L W σ.symm b hb
  have hrW : ∀ r ∈ q.roots, r ∈ W := fun r hr => intCl_le _ W inf_le_left r (hrB r hr)
  let QW : W[X] := (q.roots.attach.map fun r => X - C (⟨r.1, hrW r.1 r.2⟩ : W)).prod
  have hQW : QW.map W.subtype = q := by
    rw [hqs.eq_prod_roots_of_monic hqm]
    simp only [QW, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.map_sub, map_X, map_C]
    conv_rhs => rw [← Multiset.attach_map_val q.roots, Multiset.map_map]
    rfl
  have hcoef : ∀ n, QW.coeff n ∈ {w : W | (w : L) ∈ PadicSections.K.S3ValT.A0 K L W} := by
    intro n
    refine Subring.mem_inf.mpr ⟨(QW.coeff n).2, ?_⟩
    have : ((QW.coeff n : W) : L) = q.coeff n := by
      rw [← hQW, coeff_map]; rfl
    rw [this, hq, coeff_map]
    exact ⟨_, rfl⟩
  have hmap : QW.map π₁ = QW.map π₂ := by
    ext n
    rw [coeff_map, coeff_map]
    exact hA _ _ (hcoef n)
  have hev : QW.eval ⟨b, intCl_le _ W inf_le_left b hb⟩ = 0 := by
    apply Subtype.val_injective
    have h0 : q.eval b = 0 := by
      rw [hq, eval_map_algebraMap]; exact minpoly.aeval K b
    rw [← hQW, eval_map] at h0
    change W.subtype (QW.eval _) = W.subtype 0
    rw [← eval₂_at_apply, map_zero]
    exact h0
  have hev2 : (QW.map π₂).eval (π₂ ⟨b, intCl_le _ W inf_le_left b hb⟩) = 0 := by
    rw [eval_map, eval₂_at_apply, hev, map_zero]
  rw [← hmap] at hev2
  simp only [QW, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
    Polynomial.map_sub, map_X, map_C, eval_multiset_prod, eval_sub, eval_X, eval_C] at hev2
  obtain ⟨z, -, hz0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hev2)
  exact ⟨z.1, hrB z.1 z.2, sub_eq_zero.mp hz0⟩

end PadicSections.G.HR
