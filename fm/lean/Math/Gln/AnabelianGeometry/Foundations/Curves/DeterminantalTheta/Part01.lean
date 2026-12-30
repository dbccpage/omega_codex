import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.BasisIndependence

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem sub_point_apply_self (Z : C.Dv) (V : C.CurvePlace₂) : (Z - C.pnt V) V = Z V - 1 := by
  simp [pnt]

theorem sub_point_apply_of_ne (Z : C.Dv) {V W : C.CurvePlace₂} (h : W ≠ V) : (Z - C.pnt V) W = Z W := by
  simp [pnt, Ne.symm h]

theorem position_eq_sum_filter_lt (Φ : C.Frm) {Z B' : C.Dv} (V : C.CurvePlace₂) (hZ : Z ≤ B') {m : ℕ}
    (e : Fin (m + 1) ≃ C.I (Z - C.pnt V) B') (me : Φ.Mono (fun i => (e i).1))
    (p : Fin (m + 1)) (hp : (e p).1 = (V, Z V)) :
    ((p : ℕ) : ℤ) = ∑ W ∈ (B'.support ∪ Z.support).filter (fun W => Φ.lt W V), (B' W - Z W) := by
  have := Φ.strictTotalOrder
  set s := (B'.support ∪ Z.support).filter (fun W => Φ.lt W V)
  let T : Finset (Σ _ : C.CurvePlace₂, ℤ) := s.sigma fun W => Finset.Ioc (Z W) (B' W)
  have hcard : (Finset.Iio p).card = T.card := by
    refine Finset.card_bij (fun i _ => (⟨(e i).1.1, (e i).1.2⟩ : Σ _ : C.CurvePlace₂, ℤ)) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Iio] at hi
      have hl := me i p hi
      simp only [hp] at hl
      have h2 := (e i).2
      simp only [T, s, Finset.mem_sigma, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff,
        Finset.mem_Ioc]
      rcases hl with hl | ⟨hW, hj⟩
      · have hne : (e i).1.1 ≠ V := fun h => by rw [h] at hl; exact irrefl_of Φ.lt V hl
        rw [sub_point_apply_of_ne Z hne] at h2
        refine ⟨⟨?_, hl⟩, h2.1, h2.2⟩
        by_contra hc
        push Not at hc
        omega
      · exfalso
        have h3 := h2.1
        rw [hW, sub_point_apply_self] at h3
        simp only at hj
        omega
    · intro i _ i' _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact e.injective (Subtype.ext (Prod.ext h.1 h.2))
    · rintro ⟨W, j⟩ hb
      simp only [T, s, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc] at hb
      have hne : W ≠ V := fun h => irrefl_of Φ.lt V (h ▸ hb.1.2)
      let z : C.I (Z - C.pnt V) B' := ⟨(W, j), by rw [sub_point_apply_of_ne Z hne]; exact hb.2.1, hb.2.2⟩
      have hz : e (e.symm z) = z := e.apply_symm_apply z
      refine ⟨e.symm z, ?_, ?_⟩
      · rw [Finset.mem_Iio]
        by_contra hc
        push Not at hc
        rcases lt_or_eq_of_le hc with hc | hc
        · have hl := me p (e.symm z) hc
          simp only [hp, hz] at hl
          rcases hl with hl | ⟨hW, _⟩
          · exact irrefl_of Φ.lt V (_root_.trans_of Φ.lt hl hb.1.2)
          · exact hne hW.symm
        · have h4 := congrArg (fun q => (e q).1) hc
          simp only [hp, hz] at h4
          exact hne (congrArg Prod.fst h4).symm
      · simp only [hz, z]
  rw [Fin.card_Iio] at hcard
  rw [hcard, Finset.card_sigma]
  push_cast
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [Int.card_Ioc, Int.toNat_of_nonneg (by linarith [hZ W])]

theorem neg_one_zpow_sum_filter_lt_eq_frameSign (Φ : C.Frm) (Z B' : C.Dv) (V : C.CurvePlace₂) (hev : ∀ W, Even (B' W)) :
    (-1 : Ω) ^ (∑ W ∈ (B'.support ∪ Z.support).filter (fun W => Φ.lt W V), (B' W - Z W)) =
      sg Φ Z V := by
  unfold sg
  set s := (B'.support ∪ Z.support).filter (fun W => Φ.lt W V)
  have hZs : ∑ W ∈ Z.support with Φ.lt W V, Z W = ∑ W ∈ s, Z W := by
    refine Finset.sum_subset ?_ ?_
    · intro W hW
      simp only [s, Finset.mem_filter, Finset.mem_union] at hW ⊢
      exact ⟨Or.inr hW.1, hW.2⟩
    · intro W hWs hW
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hW
      simp only [s, Finset.mem_filter] at hWs
      by_contra h0
      exact hW h0 hWs.2
  rw [hZs]
  have hE : Even ((∑ W ∈ s, (B' W - Z W)) - ∑ W ∈ s, Z W) := by
    rw [Finset.sum_sub_distrib]
    have h1 : Even (∑ W ∈ s, B' W) := Finset.even_sum _ fun W _ => hev W
    have h2 : (∑ W ∈ s, B' W) - ∑ W ∈ s, Z W - ∑ W ∈ s, Z W =
        (∑ W ∈ s, B' W) - 2 * ∑ W ∈ s, Z W := by ring
    rw [h2]
    exact h1.sub (even_two_mul _)
  have hx : (∑ W ∈ s, (B' W - Z W)) =
      (∑ W ∈ s, Z W) + ((∑ W ∈ s, (B' W - Z W)) - ∑ W ∈ s, Z W) := by ring
  rw [hx, zpow_add₀ (by norm_num : (-1 : Ω) ≠ 0), hE.neg_one_zpow, mul_one]

theorem exists_position_succAbove_eq (Φ : C.Frm) {Z B' : C.Dv} (V : C.CurvePlace₂) (hZ : Z ≤ B') {m : ℕ}
    (e : Fin (m + 1) ≃ C.I (Z - C.pnt V) B') (e' : Fin m ≃ C.I Z B')
    (me : Φ.Mono (fun i => (e i).1)) (me' : Φ.Mono (fun i => (e' i).1)) :
    ∃ p : Fin (m + 1), (e p).1 = (V, Z V) ∧ (∀ k, (e (p.succAbove k)).1 = (e' k).1) ∧
      ((p : ℕ) : ℤ) = ∑ W ∈ (B'.support ∪ Z.support).filter (fun W => Φ.lt W V), (B' W - Z W) := by
  have := Φ.strictTotalOrder
  have := Φ.isStrictTotalOrder_frame_lex
  let x0 : C.I (Z - C.pnt V) B' := ⟨(V, Z V), by rw [sub_point_apply_self]; omega, hZ V⟩
  refine ⟨e.symm x0, by rw [Equiv.apply_symm_apply], ?_, ?_⟩
  · have hu : ∀ i i' : Fin m, i < i' →
        Φ.lex (e ((e.symm x0).succAbove i)).1 (e ((e.symm x0).succAbove i')).1 :=
      fun i i' h => me _ _ (Fin.strictMono_succAbove _ h)
    have key := eq_of_rel_monotone_of_range_eq Φ.lex (fun k => (e ((e.symm x0).succAbove k)).1)
      (fun k => (e' k).1) hu me' ?_
    · exact fun k => congrFun key k
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      set y := e ((e.symm x0).succAbove k)
      have hy : y ≠ x0 := by
        intro h
        exact Fin.succAbove_ne (e.symm x0) k (e.symm_apply_eq.mpr h.symm).symm
      have h1 := y.2
      have hmem : Z y.1.1 < y.1.2 ∧ y.1.2 ≤ B' y.1.1 := by
        by_cases hW : y.1.1 = V
        · refine ⟨?_, h1.2⟩
          have h2 := h1.1
          rw [hW, sub_point_apply_self] at h2
          rcases lt_or_eq_of_le (show Z V ≤ y.1.2 by omega) with h3 | h3
          · rw [hW]; exact h3
          · exfalso; apply hy; apply Subtype.ext
            show y.1 = (V, Z V)
            exact Prod.ext hW h3.symm
        · refine ⟨?_, h1.2⟩
          have h2 := h1.1
          rwa [sub_point_apply_of_ne Z hW] at h2
      exact ⟨e'.symm (⟨y.1, hmem⟩ : C.I Z B'), by
        exact congrArg Subtype.val (e'.apply_symm_apply (⟨y.1, hmem⟩ : C.I Z B'))⟩
    · rintro ⟨k, rfl⟩
      have h1 := (e' k).2
      have hA : (Z - C.pnt V) (e' k).1.1 < (e' k).1.2 := by
        by_cases hW : (e' k).1.1 = V
        · rw [hW, sub_point_apply_self]; rw [hW] at h1; omega
        · rw [sub_point_apply_of_ne Z hW]; exact h1.1
      let z : C.I (Z - C.pnt V) B' := ⟨(e' k).1, hA, h1.2⟩
      have hz : e.symm z ≠ e.symm x0 := by
        intro h
        have h2 := congrArg (fun q => (q : C.I (Z - C.pnt V) B').1) (e.symm.injective h)
        simp only [z, x0] at h2
        have h3 := h1.1
        rw [h2] at h3
        simp at h3
      obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hz
      exact ⟨k', by
        show (e ((e.symm x0).succAbove k')).1 = (e' k).1
        rw [hk', Equiv.apply_symm_apply]⟩
  · exact position_eq_sum_filter_lt Φ V hZ e me _ (by rw [Equiv.apply_symm_apply])

end Cv

end PadicSections.G.ThetaVarieties
