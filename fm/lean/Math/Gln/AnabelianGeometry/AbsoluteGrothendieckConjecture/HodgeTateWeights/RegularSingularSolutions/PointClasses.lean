import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.RegularSingularSolutions.DiscHolomorphy

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.RegularSingularSolutions
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.W71.Fn AbsoluteGrothendieck.W71.Ch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem del_cls : Cls_Cut p := by
  intro CC _ _ _ _ _ io h β hio hβ ι _ x f hf hsum y S hS
  classical
  have hl := pointMap_padicInt_linear hβ
  let st : Setoid ι := ⟨fun i j => Eqv β (x i) (x j), ⟨fun i => del_eqv_refl hβ (x i),
    fun h1 => del_eqv_symm hβ h1, fun h1 h2 => del_eqv_trans hβ h1 h2⟩⟩
  let rep : ι → ι := fun i => (Quotient.mk st i).out
  have R1 : ∀ i, Eqv β (x (rep i)) (x i) := fun i => Quotient.mk_out (s := st) i
  have R2 : ∀ i j, Eqv β (x i) (x j) → rep i = rep j := fun i j hij => by
    show (Quotient.mk st i).out = (Quotient.mk st j).out
    rw [Quotient.sound (s := st) hij]
  have R3 : ∀ i j, rep i = rep j → Eqv β (x i) (x j) := fun i j hij =>
    del_eqv_trans hβ (del_eqv_symm hβ (R1 i)) (by rw [hij]; exact R1 j)
  have R4 : ∀ i, rep (rep i) = rep i := fun i => R2 _ _ (R1 i)
  have R1' : ∀ i, ∃ b, x i = x (rep i) + β b := R1
  choose a ha using R1'
  obtain ⟨ε, ε0, hε⟩ := exists_pos_eqv_of_norm_sub_lt₂ (continuous_beta_of_eq_sum hio hβ) (x ∘ (Fintype.equivFin ι).symm)
  have hsep : ∀ i j b, ¬ Eqv β (x i) (x j) → ε ≤ ‖x j - x i - β b‖ := by
    intro i j b hn
    by_contra hlt
    push Not at hlt
    have := hε ((Fintype.equivFin ι) i) ((Fintype.equivFin ι) j) b (by simpa using hlt)
    exact hn (by simpa using this)
  obtain ⟨h1, h2⟩ := fn_ind CC io h β hio hβ
  obtain ⟨r, r1, r0, rt, rω⟩ := h1 (expConvergenceRadius p / ε + 1)
  obtain ⟨Ξ, -, hΞ, h3, -⟩ := h2 r r0 rt rω
  have hin : ∀ a ∈ Ξ, ∀ b ∈ Ξ, a ≠ b → expConvergenceRadius p < r * ‖β a - β b‖ := fun a ha b hb hab => by
    rw [sub_eq_add_neg, ← hl.2.2.1, ← hl.2.1, ← sub_eq_add_neg]
    refine lt_of_le_of_ne (not_lt.mp fun h4 => hab ((hΞ a).unique ⟨ha, ?_⟩ ⟨hb, h4⟩)) (rω _).symm
    rw [sub_self, hl.1, norm_zero, mul_zero]
    exact AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pos (p := p)
  have hrε : expConvergenceRadius p < r * ε := (div_lt_iff₀ ε0).mp ((lt_add_one _).trans_le r1)
  set F : ι → PowerSeries CC := fun c =>
    ∑ i ∈ Finset.univ.filter (fun i => rep i = c), es (-β (a i)) * f i with hFdef
  have hFhol : ∀ c, IsHolomorphicOverRadius β r (F c) := fun c =>
    holomorphic_disc_sum hβ r0 _ _ fun i _ => holomorphic_disc_shift hβ r0 (a i) (f i) (hf i r r0)
  choose G hG using fun c => h3 (F c) (hFhol c)
  set Q := Finset.univ.image rep with hQ
  have hdecomp : ∑ i, es (-x i) * f i = ∑ c ∈ Q, es (-x c) * F c := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := rep) (t := Q)
      (fun i _ => Finset.mem_image_of_mem rep (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hc : rep i = c := (Finset.mem_filter.1 hi).2
    rw [ha i, hc, neg_add, expSeries_add₅, mul_assoc]
  have hzero : ∑ q ∈ Q ×ˢ Ξ, es (-x q.1 + β q.2) * G q.1 q.2 = 0 := by
    have e1 : ∑ q ∈ Q ×ˢ Ξ, es (-x q.1 + β q.2) * G q.1 q.2 = ∑ c ∈ Q, es (-x c) * F c := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [(hG c).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [expSeries_add₅, mul_assoc]
    rw [e1, ← hdecomp, hsum]
  have hind := fn_indep (fn_padic io hio) r0 _ (Q ×ˢ Ξ) le_rfl (fun q => -x q.1 + β q.2)
    (fun q => G q.1 q.2) (fun q hq => (hG q.1).2 q.2 (Finset.mem_product.1 hq).2) (by
      rintro ⟨c, b⟩ hq ⟨c', b'⟩ hq' hne
      have hc : c ∈ Q := (Finset.mem_product.1 hq).1
      have hb : b ∈ Ξ := (Finset.mem_product.1 hq).2
      have hc' : c' ∈ Q := (Finset.mem_product.1 hq').1
      have hb' : b' ∈ Ξ := (Finset.mem_product.1 hq').2
      show expConvergenceRadius p < r * ‖(-x c + β b) - (-x c' + β b')‖
      by_cases hcc : c = c'
      · subst hcc
        have hbb : b ≠ b' := fun e => hne (by rw [e])
        rw [show -x c + β b - (-x c + β b') = β b - β b' by ring]
        exact hin b hb b' hb' hbb
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
        obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hc'
        have hn : ¬ Eqv β (x (rep i')) (x (rep i)) := fun e => hcc (by
          have e2 := R2 _ _ e
          rw [R4, R4] at e2
          exact e2.symm)
        have h5 := hsep (rep i') (rep i) (b - b') hn
        rw [show -x (rep i) + β b - (-x (rep i') + β b') = -(x (rep i) - x (rep i') - β (b - b')) by
          rw [sub_eq_add_neg b b', hl.2.1, hl.2.2.1]; ring, norm_neg]
        exact hrε.trans_le (mul_le_mul_of_nonneg_left h5 r0.le)) hzero
  by_cases hSe : S = ∅
  · rw [hSe, Finset.sum_empty]
  obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.2 hSe
  have hy0 : Eqv β y (x i0) := (hS i0).1 hi0
  have hSf : S = Finset.univ.filter (fun i => rep i = rep i0) := by
    ext i
    rw [hS, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro hyi
      exact (R2 _ _ (del_eqv_trans hβ (del_eqv_symm hβ hy0) hyi)).symm
    · intro he
      exact del_eqv_trans hβ hy0 (R3 _ _ he.symm)
  have hF0 : F (rep i0) = 0 := by
    rw [(hG _).1]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [show G (rep i0) b = 0 from
      hind (rep i0, b) (Finset.mem_product.2 ⟨Finset.mem_image_of_mem rep (Finset.mem_univ i0), hb⟩), mul_zero]
  have h6 := congrArg PowerSeries.constantCoeff hF0
  rw [hFdef] at h6
  simp only [map_sum, map_mul, eigensection_constantCoeff_es, one_mul, map_zero] at h6
  rw [hSf]
  exact h6

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.RegularSingularSolutions
