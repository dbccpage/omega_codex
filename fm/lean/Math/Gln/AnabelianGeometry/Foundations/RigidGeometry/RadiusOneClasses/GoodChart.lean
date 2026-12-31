import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.Statement
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem inv_mem_of_one_le_valuation {E : Type} [Field E] (V : ValuationSubring E) (y : E) (h : 1 ≤ V.valuation y) : y⁻¹ ∈ V := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact absurd h (not_le.2 zero_lt_one)
  apply (V.valuation_le_one_iff _).1
  calc V.valuation y⁻¹ ≤ V.valuation y * V.valuation y⁻¹ := le_mul_of_one_le_left' h
    _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy, map_one]

theorem valuation_eq_one_of_mem_of_inv_mem₁₆ {E : Type} [Field E] (V : ValuationSubring E) (x : E) (h1 : x ∈ V) (h2 : x⁻¹ ∈ V) (hx : x ≠ 0) :
    V.valuation x = 1 := by
  have a1 := (V.valuation_le_one_iff _).2 h1
  have a2 := (V.valuation_le_one_iff _).2 h2
  have hm : V.valuation x * V.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  refine le_antisymm a1 ?_
  by_contra hlt
  rw [not_le] at hlt
  have := mul_le_of_le_one_right' (a := V.valuation x) a2
  rw [hm] at this
  exact lt_irrefl _ (this.trans_lt hlt)

section A
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem reduction_inv_sub_algebraMap (M : GaussModel b F) (i : Fin M.n) (c : b.O) :
    M.red i (M.t - algebraMap Ω F c)⁻¹ = (M.red i M.t - algebraMap κ (M.Fb i) (b.r c))⁻¹ := by
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  have hv : (M.V i).valuation (M.t - algebraMap Ω F c) = 1 := hG.2 c.1 c.2
  have hne : M.t - algebraMap Ω F c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
  have ha : M.t - algebraMap Ω F c ∈ M.V i := (ValuationSubring.valuation_le_one_iff _ _).1 hv.le
  have ha' : (M.t - algebraMap Ω F c)⁻¹ ∈ M.V i := by
    apply (ValuationSubring.valuation_le_one_iff _ _).1
    rw [map_inv₀, hv, inv_one]
  have hc : algebraMap Ω F c ∈ M.V i := (hG.1 c.1).2 c.2
  have ht : M.t ∈ M.V i := by
    have : M.t = (M.t - algebraMap Ω F c) + algebraMap Ω F c := by ring
    rw [this]; exact add_mem ha hc
  have hred : M.red i (M.t - algebraMap Ω F c) = M.red i M.t - algebraMap κ (M.Fb i) (b.r c) := by
    unfold GaussModel.red
    rw [dif_pos ha, dif_pos ht, ← (M.rd i).2.2.2 c hc, ← map_sub]
    rfl
  have hmul : M.red i (M.t - algebraMap Ω F c) * M.red i (M.t - algebraMap Ω F c)⁻¹ = 1 := by
    unfold GaussModel.red
    rw [dif_pos ha, dif_pos ha', ← map_mul, ← map_one (M.R i)]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ hne)
  rw [← hred]
  exact eq_inv_of_mul_eq_one_right hmul

end A

theorem existsGoodChartAtInfinity_holds (hM3 : M3) (hM6 : M6) : ExistsGoodChartAtInfinity := by
  intro l _ Ω κ F _ _ _ _ b M
  have hfin := (hM3 l Ω κ F b M).1
  let Rw : M.SpecialFibrePlace → Set κ := fun w => {c | w.2.1.valuation (M.red w.1 M.t - algebraMap κ (M.Fb w.1) c) < 1}
  have hsub : ∀ w, (Rw w).Subsingleton := by
    intro w c hc c' hc'
    by_contra hne
    have hd : w.2.1.valuation (algebraMap κ (M.Fb w.1) (c - c')) < 1 := by
      have : algebraMap κ (M.Fb w.1) (c - c') = (M.red w.1 M.t - algebraMap κ (M.Fb w.1) c') - (M.red w.1 M.t - algebraMap κ (M.Fb w.1) c) := by
        rw [map_sub]; ring
      rw [this]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc' hc)
    have hx0 : algebraMap κ (M.Fb w.1) (c - c') ≠ 0 := (_root_.map_ne_zero _).2 (sub_ne_zero.2 hne)
    have h2 := w.2.2.1 (c - c')⁻¹
    rw [map_inv₀] at h2
    rw [valuation_eq_one_of_mem_of_inv_mem₁₆ _ _ (w.2.2.1 (c - c')) h2 hx0] at hd
    exact lt_irrefl _ hd
  have hbad : (⋃ w ∈ {w | ¬ M.Gd w}, Rw w).Finite := hfin.biUnion fun w _ => (hsub w).finite
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨c, hc⟩ := hbad.infinite_compl.nonempty
  obtain ⟨c₀, rfl⟩ := b.ok.2.1 c
  have key : ∀ w' : M.SpecialFibrePlace, ¬ M.Gd w' → M.red w'.1 (M.t - algebraMap Ω F c₀)⁻¹ ∈ w'.2.1 := by
    intro w' hg
    rw [reduction_inv_sub_algebraMap M w'.1 c₀]
    have hnot : ¬ w'.2.1.valuation (M.red w'.1 M.t - algebraMap κ (M.Fb w'.1) (b.r c₀)) < 1 :=
      fun hlt => hc (Set.mem_biUnion hg hlt)
    exact inv_mem_of_one_le_valuation _ _ (not_lt.1 hnot)
  have ev : (X - C c₀).eval₂ (ArtinSchreierPicard.up b.O) M.t = M.t - algebraMap Ω F c₀ := by simp [ArtinSchreierPicard.up]
  obtain ⟨h, hM⟩ := hM6 l Ω κ F b M (X - C c₀) (monic_X_sub_C c₀) (by rw [natDegree_X_sub_C]; exact one_pos)
  refine ⟨{M with t := ((X - C c₀).eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ff := h}, ?_, ?_⟩
  · unfold GaussModel.SameDiscClasses
    congr 1
    ext x
    constructor
    · rintro ⟨Q, Q', w, h1, h2, h3, rfl⟩
      exact ⟨Q, Q', w, (hM w).2.1 h1, ((hM w).1 Q).1 h2, ((hM w).1 Q').1 h3, rfl⟩
    · rintro ⟨Q, Q', w, h1, h2, h3, rfl⟩
      exact ⟨Q, Q', w, (hM w).2.2 h1, ((hM w).1 Q).2 h2, ((hM w).1 Q').2 h3, rfl⟩
  · intro w hw
    refine (hM w).2.2 ?_
    by_contra hg
    apply hw
    have := key w hg
    rw [← ev] at this
    exact this

end PadicSections.G.LocalCurveModels
