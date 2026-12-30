import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.PeriodAsResidue
import Gln.Functoriality.SmallRank.LFunctions.Asai.DichotomyMeans
open NumberField Filter Topology
open scoped Classical
namespace ArtinSoluble.X.A12.Unr
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory _root_.CMBaseChange _root_.CMBaseChange.AsaiHolomorphy
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}

theorem Pole.asaiEulerPolynomial_eval_ne_zero {P : Type} {O : Finset P} {α : P → Fin n → ℂ} (u : ∀ w ∈ O, ∀ i, ‖α w i‖ = 1) {x : ℂ} (lt : ‖x‖ < 1) :
    (asaiEulerPolynomial O fun w => ms (α w)).eval x ≠ 0 := by
  have ne {y : ℂ} (h : ‖y‖ < 1) : 1 - y ≠ 0 := (isUnit_one_sub_of_norm_lt_one h).ne_zero
  unfold asaiEulerPolynomial; split_ifs with e
  · obtain ⟨-, h⟩ := e.choose_spec
    generalize e.choose = p at h
    rw [eval_eulerPolynomial_tensor]
    exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ne (by simpa [u p.1 (by simp [h]), u p.2 (by simp [h])])
  · simp only [Polynomial.eval_prod, eval_inertAsaiPolynomial, Finset.prod_ne_zero_iff, mul_ne_zero_iff]
    exact fun w m => ⟨fun i _ => ne (by simpa [u w m]), fun i _ j _ => ne (by simpa [u w m])⟩

theorem per_of_asai (E : Emb K L) {S : Finset (Pl K)} {π : Cusp L (Fin (n + 1))} {α : Pl L → Fin (n + 1) → ℂ} {Λ : ℂ → ℂ}
    (hα : ∀ w : Pl L, w.under (𝓞 K) ∉ S → HeckeM (π.loc w) (α w) ∧ ∀ j, ‖α w j‖ = 1) (an : AnalyticOnNhd ℂ Λ {s | 1 ≤ s.re}) (ne : Λ 1 ≠ 0)
    (hp : ∀ s : ℂ, 2 < s.re → HasProd (fun v : {v // v ∉ S} => Per.asai α s v.1) (Λ s / (s - 1))) (cen : AutomorphicRepresentationsGL.Cen π.1 0) : CyclicBaseChange.A.Per E π := by
  obtain ⟨T, β, hβ, H⟩ := CyclicBaseChange.A.AsaiPoleTheorem.partialL_continuation_period_of_ne_zero E (CyclicBaseChange.A.globP CyclicBaseChange.A.dominatedFamilyContinuation_holds) CMBaseChange.cmp CMBaseChange.conj (CMBaseChange.locU CMBaseChange.lit) (CMBaseChange.asaiLocalIntegralAnyPlace_holds CMBaseChange.cmp) (RankinSelbergTheory.ArchimedeanIwasawa.arch CMBaseChange.cmp) (z := 0) rfl cen
  obtain ⟨f, x, df, hf, per⟩ := H (S ∪ T) Finset.subset_union_right
  simp only [zero_div, add_zero, sub_zero] at hf per
  let P (v : Pl K) (s : ℂ) := (asaiEulerPolynomial (placesOver₃ L v) fun w => ms (α w)).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s))
  have ov {v} (h : v ∉ S) (w) (m : w ∈ placesOver₃ L v) := hα w (mem_placesOver_iff_under_eq.1 m ▸ h)
  have P0 {v} (h : v ∉ S) {s : ℂ} (pos : 0 < s.re) : P v s ≠ 0 := Pole.asaiEulerPolynomial_eval_ne_zero (fun w m => (ov h w m).2) <| by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v)]; exact Real.rpow_lt_one_of_one_lt_of_neg (SymplecticTransfer.one_lt_residueCard₇ v) (neg_lt_zero.2 pos)
  have dP (v) : Differentiable ℂ (P v) := (asaiEulerPolynomial (placesOver₃ L v) fun w => ms (α w)).differentiable.comp
    (differentiable_neg.const_cpow (.inl (Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ v).ne')))
  have sat (w) := (RamanujanSelberg.satakeLocalComponentProperties_holds L _ π w).2.2.2
  have eq (s : ℂ) (h : max x 2 < s.re) : f s = Λ s * ∏ v ∈ T \ S, P v s := by
    obtain ⟨h, two⟩ := max_lt_iff.1 h
    obtain ⟨a, ha, e⟩ := hf s h
    have A := (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S ∪ T}) (f := Per.asai β s)).1 ha
    have B := (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S}) (f := fun v => (P v s)⁻¹)).1 (hp s two)
    have s1 : s - 1 ≠ 0 := sub_ne_zero.2 (by rintro rfl; simp at two)
    rw [e, A.unique ((B.mul (hasProd_subtype_iff_mulIndicator.1 ((T \ S).hasProd (P · s)))).congr_fun fun v => ?_)]; · field_simp
    by_cases a : v ∈ S; · simp [a]
    by_cases b : v ∈ T; · simp [a, b, P0 a (two_pos.trans two)]
    have : Per.asai β s v = (P v s)⁻¹ := by rw [Per.asai, asaiEulerPolynomial_congr (t' := fun w => ms (α w)) fun w m => (sat w _ (hβ v b w m)).symm.trans (sat w _ (ov a w m).1)]
    simp [a, b, this]
  refine per (ne_of_eq_of_ne ?_ (mul_ne_zero ne (Finset.prod_ne_zero_iff (s := T \ S) |>.2 fun v m => P0 (s := 1) (Finset.mem_sdiff.1 m).2 one_pos)))
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (U := {s : ℂ | 1 ≤ s.re}) (z₀ := ((max x 2 + 1 : ℝ) : ℂ))
    (fun s _ => df.analyticAt s) (an.mul (Finset.analyticOnNhd_fun_prod (T \ S) fun v _ s _ => (dP v).analyticAt s)) (convex_halfSpace_re_ge 1).isPreconnected
    (by simp) (eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (lt_add_one (max x 2))) eq) (by simp)

theorem per_of_pole {E : Emb K L} {S} {π : Cusp L (Fin (n + 1))} {r W} (d : Per.Data E S π r W) (ne : r ≠ 0) (_ : ∀ v : Pl K, Spl L v ∨ Ine L v)
    (cen : AutomorphicRepresentationsGL.Cen π.1 0) : CyclicBaseChange.A.Per E π :=
  have ⟨_, _, h, an, e, p⟩ := d.asai
  per_of_asai E (fun w m => (h w m).2) an (e.trans_ne ne) p cen

end ArtinSoluble.X.A12.Unr
