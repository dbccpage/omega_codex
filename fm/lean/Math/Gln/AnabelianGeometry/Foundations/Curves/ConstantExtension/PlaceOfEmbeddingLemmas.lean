import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RegularQuotients
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Residues
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.GenusLemmas

namespace PadicSections.G.LtL_X1_C2u

open PadicSections.B PadicSections.G.LtL_X1_C2a PadicSections.G.LtL_X1_C2g

variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L] (ι : F →ₐ[κ] K)

def IsPlaceOfEmbedding₂ (Q : HPlace K L) : Prop := ∀ z : F, Q.1.valuation (algebraMap F L z - algebraMap K L (ι z)) < 1

variable {ι}

theorem res_lt {Q : HPlace K L} (hQ : IsPlaceOfEmbedding₂ ι Q) (p : MonoidAlgebra K F) :
    Q.1.valuation (ev p - algebraMap K L (cst ι p)) < 1 := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, show ∀ u v u' v' : L, u + v - (u' + v') = (u - u') + (v - v') from
      fun _ _ _ _ => by ring]
    exact lt_of_le_of_lt (Q.1.valuation.map_add _ _) (max_lt ha hb)
  | single z b =>
    rw [ev_single, cst_single, map_mul, ← mul_sub, map_mul]
    exact mul_lt_of_le_one_of_lt ((Q.1.valuation_le_one_iff _).2 (Q.2.1 b)) (hQ z)

theorem ev_le {Q : HPlace K L} (hQ : IsPlaceOfEmbedding₂ ι Q) (p : MonoidAlgebra K F) : Q.1.valuation (ev p) ≤ 1 := by
  have h := res_lt hQ p
  have e : ev (L := L) p = algebraMap K L (cst ι p) + (ev p - algebraMap K L (cst ι p)) := by ring
  rw [e]
  exact le_trans (Q.1.valuation.map_add _ _) (max_le ((Q.1.valuation_le_one_iff _).2 (Q.2.1 _)) h.le)

theorem ev_one {Q : HPlace K L} (hQ : IsPlaceOfEmbedding₂ ι Q) {q : MonoidAlgebra K F} (hq : cst ι q ≠ 0) :
    Q.1.valuation (ev q) = 1 := by
  have h := res_lt hQ q
  have e : ev (L := L) q = algebraMap K L (cst ι q) + (ev q - algebraMap K L (cst ι q)) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left, PadicSections.G.LocalCurveModels.valuation_constant_eq_one₄ Q hq]
  rw [PadicSections.G.LocalCurveModels.valuation_constant_eq_one₄ Q hq]; exact h

theorem valuation_le_one_of_gs {Q : HPlace K L} (hQ : IsPlaceOfEmbedding₂ ι Q) {y : L} (hy : IsRegularQuotient ι y) : Q.1.valuation y ≤ 1 := by
  obtain ⟨p, q, hq, rfl⟩ := hy
  rw [map_div₀, ev_one hQ hq, div_one]; exact ev_le hQ p

theorem unit_of {Q : HPlace K L} (hQ : IsPlaceOfEmbedding₂ ι Q) {t : L} (ht : Q.1.valuation t < 1) {c : K} (hc0 : c ≠ 0)
    {y' : L} (hy' : IsRegularQuotient ι y') : Q.1.valuation (algebraMap K L c + t * y') = 1 := by
  have h : Q.1.valuation (t * y') < 1 := by
    rw [map_mul]; exact mul_lt_of_lt_of_le_one ht (valuation_le_one_of_gs hQ hy')
  rw [Valuation.map_add_eq_of_lt_left, PadicSections.G.LocalCurveModels.valuation_constant_eq_one₄ Q hc0]
  rw [PadicSections.G.LocalCurveModels.valuation_constant_eq_one₄ Q hc0]; exact h

theorem factor (hE : PadicSections.V.IsConstantFieldExtension κ F K L)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    [IsAlgClosed K] (hL : IsFunField K L) {t : L}
    (hs : ∀ z : F, ∃ g, IsRegularQuotient ι g ∧ algebraMap F L z - algebraMap K L (ι z) = t * g)
    {Q1 : HPlace K L} (hQ1 : IsPlaceOfEmbedding₂ ι Q1) (ht1 : Q1.1.valuation t < 1) (ht0 : t ≠ 0) :
    ∀ y, IsRegularQuotient ι y → y ≠ 0 → ∃ (n : ℕ) (c : K) (u' : L), c ≠ 0 ∧ IsRegularQuotient ι u' ∧
      y = t ^ n * (algebraMap K L c + t * u') := by
  obtain ⟨-, hu, hdiv, -⟩ := PadicSections.V.CBaseT_base K L hL
  obtain ⟨π, hπ⟩ := hu Q1
  have hπ0 := PadicSections.G.LocalCurveModels.valuation_ne_zero_of_isUnif₄ hπ
  have hnn : ∀ y, IsRegularQuotient ι y → y ≠ 0 → ∃ D : ℤ, 0 ≤ D ∧ Q1.1.valuation y = Q1.1.valuation π ^ D := by
    intro y hy hy0
    obtain ⟨D, hD⟩ := hdiv y hy0
    refine ⟨D Q1, ?_, hD Q1 π hπ⟩
    have := valuation_le_one_of_gs hQ1 hy
    rw [hD Q1 π hπ, ← zpow_zero (Q1.1.valuation π)] at this
    exact (PadicSections.G.LocalCurveModels.valuation_zpow_le_zpow_iff_of_isUnif₂ hπ _ _).mp this
  obtain ⟨Dt, hDt⟩ := hdiv t ht0
  have etv := hDt Q1 π hπ
  have hDt1 : 0 < Dt Q1 := by
    by_contra h
    have h' : Q1.1.valuation π ^ (0 : ℤ) ≤ Q1.1.valuation π ^ Dt Q1 :=
      (PadicSections.G.LocalCurveModels.valuation_zpow_le_zpow_iff_of_isUnif₂ hπ _ _).mpr (not_lt.mp h)
    rw [zpow_zero, ← etv] at h'
    exact absurd ht1 (not_lt.mpr h')
  have key : ∀ m : ℕ, ∀ y, IsRegularQuotient ι y → y ≠ 0 → Q1.1.valuation y = Q1.1.valuation π ^ (m : ℤ) →
      ∃ (n : ℕ) (c : K) (u' : L), c ≠ 0 ∧ IsRegularQuotient ι u' ∧ y = t ^ n * (algebraMap K L c + t * u') := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro y hy hy0 hv
      obtain ⟨c, y', hy', rfl⟩ := step ι hE hc t hs hy
      by_cases hc0 : c = 0
      · subst hc0
        rw [map_zero, zero_add] at hy0 hv ⊢
        have hy'0 : y' ≠ 0 := right_ne_zero_of_mul hy0
        obtain ⟨D', h0, e'⟩ := hnn y' hy' hy'0
        have hm : (m : ℤ) = Dt Q1 + D' := by
          rw [map_mul, etv, e', ← zpow_add₀ hπ0] at hv
          apply le_antisymm
          · exact (PadicSections.G.LocalCurveModels.valuation_zpow_le_zpow_iff_of_isUnif₂ hπ _ _).mp (le_of_eq hv)
          · exact (PadicSections.G.LocalCurveModels.valuation_zpow_le_zpow_iff_of_isUnif₂ hπ _ _).mp (le_of_eq hv.symm)
        obtain ⟨n, c', u', hc', hu', e⟩ := ih D'.toNat (by omega) y' hy' hy'0
          (by rw [Int.toNat_of_nonneg h0]; exact e')
        exact ⟨n + 1, c', u', hc', hu', by rw [e, pow_succ]; ring⟩
      · exact ⟨0, c, y', hc0, hy', by rw [pow_zero, one_mul]⟩
  intro y hy hy0
  obtain ⟨D, h0, e⟩ := hnn y hy hy0
  exact key D.toNat y hy hy0 (by rw [Int.toNat_of_nonneg h0]; exact e)

theorem crit {Q : HPlace K L} (hQ : IsPlaceOfEmbedding₂ ι Q) {t : L} (ht : Q.1.valuation t < 1) (ht0 : t ≠ 0)
    (n m : ℕ) {c c' : K} {u u' : L} (hc0 : c ≠ 0) (hc0' : c' ≠ 0) (hu : IsRegularQuotient ι u) (hu' : IsRegularQuotient ι u') :
    t ^ n * (algebraMap K L c + t * u) / (t ^ m * (algebraMap K L c' + t * u')) ∈ Q.1 ↔ m ≤ n := by
  have hv0 : 0 < Q.1.valuation t := zero_lt_iff.mpr (by simpa using ht0)
  rw [← Q.1.valuation_le_one_iff, map_div₀, map_mul, map_mul, unit_of hQ ht hc0 hu, unit_of hQ ht hc0' hu',
    mul_one, mul_one, map_pow, map_pow, div_le_one₀ (pow_pos hv0 _)]
  exact pow_le_pow_iff_right_of_lt_one₀ hv0 ht

theorem uniq (hE : PadicSections.V.IsConstantFieldExtension κ F K L)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    [IsAlgClosed K] (hL : IsFunField K L) {t : L} (ht0 : t ≠ 0)
    (hs : ∀ z : F, ∃ g, IsRegularQuotient ι g ∧ algebraMap F L z - algebraMap K L (ι z) = t * g)
    (htv : ∀ Q : HPlace K L, IsPlaceOfEmbedding₂ ι Q → Q.1.valuation t < 1)
    {Q1 Q2 : HPlace K L} (h1 : IsPlaceOfEmbedding₂ ι Q1) (h2 : IsPlaceOfEmbedding₂ ι Q2) : Q1 = Q2 := by
  let _ : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
  have : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq (fun c => (hc c).symm)
  apply Subtype.ext
  ext w
  by_cases hw : w = 0
  · simp [hw, Q1.1.zero_mem, Q2.1.zero_mem]
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := PadicSections.V.exists_eq_div_of_mem_span_range hE w
  obtain ⟨p, rfl⟩ := ev_span a ha
  obtain ⟨q, rfl⟩ := ev_span b hb
  have hp0 : ev (L := L) p ≠ 0 := fun h => hw (by rw [h, zero_div])
  obtain ⟨n, c, u, hc0, hu, e⟩ := factor hE hc hL hs h1 (htv Q1 h1) ht0 _ (gs_of_ev_monoidAlgebra ι p) hp0
  obtain ⟨m, c', u', hc0', hu', e'⟩ := factor hE hc hL hs h1 (htv Q1 h1) ht0 _ (gs_of_ev_monoidAlgebra ι q) hb0
  rw [e, e', crit h1 (htv Q1 h1) ht0 n m hc0 hc0' hu hu', crit h2 (htv Q2 h2) ht0 n m hc0 hc0' hu hu']

end PadicSections.G.LtL_X1_C2u
