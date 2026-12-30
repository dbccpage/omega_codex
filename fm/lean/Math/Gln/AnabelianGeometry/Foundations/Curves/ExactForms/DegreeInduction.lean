import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LargePoles

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exact_form_reduce_pole_step [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) {B : HDiv k F} (hB : IsReducedNonspecial g B)
    {h : F} (hform : FormIn ((p : ℤ) • B) (dd (k := k) h)) {E : HDiv k F} (hE0 : 0 ≤ E)
    (hin : InL ((p : ℤ) • B + E) h) (V : HPlace k F) (hV : 0 < E V) :
    ∃ h' : F, dd (k := k) h' = dd (k := k) h ∧
      InL ((p : ℤ) • B + (E - Finsupp.single V 1)) h' := by
  classical
  obtain ⟨t, ht⟩ := (CBaseT_base k F hF).2.1 V
  obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k F hF V t ht
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hE : ∀ W, 0 ≤ E W := fun W => by simpa using (Finsupp.le_def.1 hE0) W
  have hval : ∀ W, ((p : ℤ) • B + E) W = (p : ℤ) * B W + E W := fun W => by
    simp
  have hin' : ∀ W t', IsUnif W t' →
      W.1.valuation h ≤ W.1.valuation t' ^ (-((p : ℤ) * B W + E W)) :=
    fun W t' ht' => by rw [← hval]; exact hin W t' ht'
  have hval' : ∀ W, (((p : ℤ) • B + (E - Finsupp.single V 1) : HDiv k F)) W =
      (p : ℤ) * B W + E W - (if V = W then 1 else 0) := fun W => by
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    ring
  have fin : ∀ h' : F, V.1.valuation h' ≤ V.1.valuation t ^ (1 - ((p : ℤ) * B V + E V)) →
      (∀ W, W ≠ V → ∀ t', IsUnif W t' →
        W.1.valuation h' ≤ W.1.valuation t' ^ (-((p : ℤ) * B W + E W))) →
      InL ((p : ℤ) • B + (E - Finsupp.single V 1)) h' := by
    intro h' h1 h2 W t' ht'
    rw [hval']
    by_cases hW : W = V
    · subst hW
      rw [if_pos rfl, valuation_eq_of_isUnif₉ ht' ht]
      convert h1 using 2
      ring
    · rw [if_neg (Ne.symm hW), sub_zero]
      exact h2 W hW t' ht'
  by_cases ha : (φ (h * t ^ ((p : ℤ) * B V + E V))).coeff 0 = 0
  · have hvh : V.1.valuation h ≤ V.1.valuation t ^ (-((p : ℤ) * B V + E V)) := hin' V t ht
    have hvr : V.1.valuation (h * t ^ ((p : ℤ) * B V + E V)) ≤ 1 := by
      rw [map_mul, map_zpow₀]; exact mul_zpow_le_one_of_le_zpow_neg ht0 hvh
    have hres_r := valuation_sub_coeff_zero_lt_one hφ hvr
    refine ⟨h, rfl, fin h ?_ ?_⟩
    · rw [ha, map_zero, sub_zero] at hres_r
      have h3 : V.1.valuation h * V.1.valuation t ^ ((p : ℤ) * B V + E V) ≤
          V.1.valuation t ^ (1 : ℤ) := by
        rw [zpow_one, ← map_zpow₀, ← map_mul]; exact ht.2 _ hres_r
      exact le_zpow_sub_of_mul_zpow_le ht0 h3
    · intro W _ t' ht'
      exact hin' W t' ht'
  · obtain ⟨h', h1, h2, h3⟩ := exactFormPole_big p hF hg hB hform hE hin' V hV ht hφ rfl ha
    exact ⟨h', h1, fin h' h2 h3⟩

theorem divisor_deg_nonneg_of_nonneg₂ {E : HDiv k F} (hE0 : 0 ≤ E) : 0 ≤ HDiv.deg E := by
  unfold HDiv.deg Finsupp.sum
  exact Finset.sum_nonneg fun V _ =>
    mul_nonneg (by simpa using (Finsupp.le_def.1 hE0) V) (Nat.cast_nonneg _)

theorem exact_form_primitive_induction [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) {B : HDiv k F} (hB : IsReducedNonspecial g B) :
    ∀ n : ℕ, ∀ E : HDiv k F, 0 ≤ E → HDiv.deg E ≤ n → ∀ h : F,
      FormIn ((p : ℤ) • B) (dd (k := k) h) → InL ((p : ℤ) • B + E) h →
        ∃ f : F, InL ((p : ℤ) • B) f ∧ dd (k := k) h = dd (k := k) f := by
  classical
  have hnone : ∀ E : HDiv k F, 0 ≤ E → (¬ ∃ V, 0 < E V) → ∀ h : F,
      InL ((p : ℤ) • B + E) h → ∃ f : F, InL ((p : ℤ) • B) f ∧ dd (k := k) h = dd (k := k) f := by
    intro E hE0 hpos h hin
    have hE : E = 0 := by
      ext W
      have h1 : 0 ≤ E W := by simpa using (Finsupp.le_def.1 hE0) W
      have h2 : ¬ 0 < E W := fun h => hpos ⟨W, h⟩
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    rw [hE, add_zero] at hin
    exact ⟨h, hin, rfl⟩
  have hdeg' : ∀ (E : HDiv k F) (V : HPlace k F),
      HDiv.deg (E - Finsupp.single V 1) = HDiv.deg E - 1 := by
    intro E V
    rw [sub_eq_add_neg, ← Finsupp.single_neg, deg_add_single_of_isAlgClosed hF]
    ring
  have hE'0 : ∀ (E : HDiv k F) (V : HPlace k F), 0 ≤ E → 0 < E V → 0 ≤ E - Finsupp.single V 1 := by
    intro E V hE0 hV
    rw [Finsupp.le_def]
    intro W
    have h1 : 0 ≤ E W := by simpa using (Finsupp.le_def.1 hE0) W
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with hVW
    · subst hVW; omega
    · omega
  intro n
  induction n with
  | zero =>
    intro E hE0 hdeg h hform hin
    by_cases hpos : ∃ V, 0 < E V
    · obtain ⟨V, hV⟩ := hpos
      have := divisor_deg_nonneg_of_nonneg₂ (hE'0 E V hE0 hV)
      rw [hdeg'] at this
      push_cast at hdeg
      omega
    · exact hnone E hE0 hpos h hin
  | succ n ih =>
    intro E hE0 hdeg h hform hin
    by_cases hpos : ∃ V, 0 < E V
    · obtain ⟨V, hV⟩ := hpos
      obtain ⟨h', hd, hin'⟩ := exact_form_reduce_pole_step p hF hg hB hform hE0 hin V hV
      have hform' : FormIn ((p : ℤ) • B) (dd (k := k) h') := by rw [hd]; exact hform
      obtain ⟨f, hf, hdf⟩ := ih (E - Finsupp.single V 1) (hE'0 E V hE0 hV)
        (by rw [hdeg']; push_cast at hdeg; omega) h' hform' hin'
      exact ⟨f, hf, hd.symm.trans hdf⟩
    · exact hnone E hE0 hpos h hin

end G
end PadicSections
