import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.Characters

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem divisorQuotientAddChar_primitive {l : ℕ} [Fact l.Prime] {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) {ψ : AddChar ka (EllAdicAlgClosure l)} (hψ : ψ ≠ 1) {pi : B.HPlace ka K → Kˣ}
    (hpi : ∀ V, B.IsUnif V (pi V : K)) {f : B.HDiv ka K} (hf : 0 ≤ f) :
    ∀ c : divisorQuotientRing f, c ≠ 0 → ∃ b, divisorQuotientAddChar hW ψ hpi hf (b * c) ≠ 1 := by
  intro c hc
  have hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t := fun V => ⟨_, hpi V⟩
  set cl := liftModDivisor f c with hcldef
  have hci := isIntegralOnSupport_liftModDivisor f c
  obtain ⟨w, hwS, hw⟩ : ∃ w ∈ f.support, ¬ Og w (cl w) (f w) := by
    by_contra h; push_neg at h
    apply hc
    rw [← reduceModDivisor_liftModDivisor f c, ← reduceModDivisor_zero f]
    exact (reduceModDivisor_eq_iff hf hu hci (fun w _ => w.1.zero_mem)).2 (fun w hw => by simpa using h w hw)
  have ht := hpi w
  set t : K := (pi w : K) with htdef
  have ht0 : w.1.valuation t ≠ 0 := B.Voc_unif_ne_zero w ht
  have hcl0 : cl w ≠ 0 := fun h0 => hw (by rw [h0]; exact og_zero₂ w _)
  obtain ⟨D, hD⟩ := hW.2.2.2.1 (cl w) hcl0
  have hvc : w.1.valuation (cl w) = w.1.valuation t ^ (D w) := hD w t ht
  have hDw : D w ≤ f w - 1 := by
    by_contra hlt
    apply hw
    rw [og_iff_valuation_le ht, hvc]
    exact zpow_le_zpow_of_le_one_of_ne_zero ht0 ht.1.le (by omega)
  have hnk : ¬ (K0 + Finsupp.single w 1 ≤ K0) := fun h => by have := h w; simp at this
  obtain ⟨a, haA, hoa⟩ : ∃ a ∈ PadicSections.K.RrA (K0 + Finsupp.single w 1), om a ≠ 0 := by
    by_contra h; push_neg at h; exact hnk ((hW.2.2.2.2.2.1 _).1 h)
  set aw : B.HPlace ka K → K := Function.update 0 w (a w) with hawdef
  have hrest : a - aw ∈ PadicSections.K.RrA K0 := by
    intro V s hs
    by_cases hV : V = w
    · subst hV; simp [aw]
    · have := haA V s hs
      simp only [Pi.sub_apply, aw, Function.update_of_ne hV, Pi.zero_apply, sub_zero]
      rwa [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hV), add_zero] at this
  have hoaw : om aw ≠ 0 := by
    have h1 := (hW.2.2.2.2.2.1 K0).2 le_rfl _ hrest
    rw [map_sub, sub_eq_zero] at h1; rw [← h1]; exact hoa
  obtain ⟨z, hz⟩ : ∃ z, ψ z ≠ 1 := by
    by_contra h; push_neg at h; exact hψ (DFunLike.ext _ _ fun z => by rw [h z, AddChar.one_apply])
  set lam : ka := z / om aw with hlam
  set xi : K := ((piE pi (-K0 - f) : B.HPlace ka K → Kˣ) w : K) with hxidef
  have hxi0 : xi ≠ 0 := Units.ne_zero _
  have hvxi : w.1.valuation xi = w.1.valuation t ^ ((-K0 - f) w) := by
    rw [hxidef, piE_val, map_zpow₀]
  set bt : K := algebraMap ka K lam * a w / (xi * cl w) with hbtdef
  have hbt : bt ∈ w.1 := by
    rw [← w.1.valuation_le_one_iff]
    have hla : w.1.valuation (algebraMap ka K lam) ≤ 1 := (w.1.valuation_le_one_iff _).2 (w.2.1 lam)
    have haw : w.1.valuation (a w) ≤ w.1.valuation t ^ (-(K0 w) - 1) := by
      have := haA w t ht
      rwa [Finsupp.add_apply, Finsupp.single_eq_same, neg_add] at this
    have h1 : w.1.valuation (algebraMap ka K lam * a w) ≤ w.1.valuation t ^ (-(K0 w) - 1) := by
      rw [map_mul]; exact (mul_le_of_le_one_left' hla).trans haw
    have h2 : w.1.valuation bt = w.1.valuation (algebraMap ka K lam * a w) *
        w.1.valuation t ^ (-((-K0 - f) w + D w)) := by
      rw [hbtdef, map_div₀, map_mul w.1.valuation xi, hvxi, hvc, ← zpow_add₀ ht0, zpow_neg, div_eq_mul_inv]
    rw [h2]
    calc _ ≤ w.1.valuation t ^ (-(K0 w) - 1) * w.1.valuation t ^ (-((-K0 - f) w + D w)) :=
          mul_le_mul_left h1 _
      _ = w.1.valuation t ^ (f w - 1 - D w) := by
          rw [← zpow_add₀ ht0]; congr 1; simp only [Finsupp.sub_apply, Finsupp.neg_apply]; ring
      _ ≤ w.1.valuation t ^ (0 : ℤ) := zpow_le_zpow_of_le_one_of_ne_zero ht0 ht.1.le (by omega)
      _ = 1 := zpow_zero _
  set bf : B.HPlace ka K → K := Function.update 0 w bt with hbfdef
  have hbi : isIntegralOnSupport f bf := fun v _ => by
    by_cases hv : v = w
    · subst hv; simp only [bf, Function.update_self]; exact hbt
    · simp only [bf, Function.update_of_ne hv, Pi.zero_apply]; exact v.1.zero_mem
  refine ⟨reduceModDivisor f bf, ?_⟩
  rw [← reduceModDivisor_liftModDivisor f c, ← reduceModDivisor_mul hbi hci, divisorQuotientAddChar_red hW ψ hpi hf (isIntegralOnSupport_mul hbi hci)]
  have hM : scaledSupportFamily pi K0 f (bf * cl) = lam • aw := by
    funext v
    by_cases hv : v = w
    · subst hv
      simp only [scaledSupportFamily, if_pos hwS, Pi.mul_apply, bf, aw, Function.update_self, Pi.smul_apply,
        Algebra.smul_def]
      rw [hbtdef, ← hxidef]
      field_simp
    · simp [scaledSupportFamily, bf, aw, Function.update_of_ne hv]
  show ψ (om (scaledSupportFamily pi K0 f (bf * cl))) ≠ 1
  rw [hM, map_smul, smul_eq_mul]
  rw [show lam * om aw = z by rw [hlam]; field_simp]
  exact hz

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
