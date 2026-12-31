import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.OrbitSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions

namespace AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Chart
variable {F : Type} [Group F] [TopologicalSpace F] (Q : Dist p F) (V : Subgroup F) (h : ℕ)
  (π : F → Lat p (Fin h)) (μ : Dist p (Lat p (Fin h)))

theorem abelianisationChart_inv_mul (hc : IsAbelianisationChart p Q V h π μ) {x y : F} (hx : x ∈ V) (hy : y ∈ V) :
    π (x⁻¹ * y) = π y - π x := by
  have := hc.1 x hx (x⁻¹ * y) (V.mul_mem (V.inv_mem hx) hy)
  rw [mul_inv_cancel_left] at this
  rw [this]; abel

theorem abelianisationChart_inv_mul_mem_NN_iff (hc : IsAbelianisationChart p Q V h π μ) {d : F} (hd : d ∈ V) (m : ℕ) (x : F) :
    d⁻¹ * x ∈ NN p m V ↔ x ∈ V ∧ π x ∈ cell p m (π d) := by
  rw [hc.2.2.2.2.1]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x ∈ V := by simpa using V.mul_mem hd h1
    refine ⟨hx, fun i => ?_⟩
    have := h2 i
    rw [abelianisationChart_inv_mul p Q V h π μ hc hd hx] at this
    simpa using this
  · rintro ⟨hx, h2⟩
    refine ⟨V.mul_mem (V.inv_mem hd) hx, fun i => ?_⟩
    rw [abelianisationChart_inv_mul p Q V h π μ hc hd hx]
    simpa using h2 i

theorem abelianisationChart_cell_mass_eq_index_mul (hc : IsAbelianisationChart p Q V h π μ) {d : F} (hd : d ∈ V) (m : ℕ)
    (g : LocallyConstant (Lat p (Fin h)) ℂ_[p]) (hg : IsInd p g (cell p m (π d))) :
    ∃ g1 : LocallyConstant F ℂ_[p], IsInd p g1 {y | d⁻¹ * y ∈ NN p m V} ∧
      μ g = (V.index : ℂ_[p]) * Q g1 := by
  classical
  obtain ⟨g1, hg1⟩ := hc.2.2.2.2.2.1 g
  refine ⟨g1, fun y => ⟨fun hy => ?_, fun hy => ?_⟩, hc.2.2.2.2.2.2.1 g g1 hg1⟩
  · obtain ⟨hyV, hyc⟩ := (abelianisationChart_inv_mul_mem_NN_iff p Q V h π μ hc hd m y).1 hy
    rw [hg1 y, if_pos hyV, (hg _).1 hyc]
  · rw [hg1 y]
    split_ifs with hyV
    · exact (hg _).2 fun hyc => hy ((abelianisationChart_inv_mul_mem_NN_iff p Q V h π μ hc hd m y).2 ⟨hyV, hyc⟩)
    · rfl

theorem abelianisationChart_mul_mem_NN (hc : IsAbelianisationChart p Q V h π μ) {m : ℕ} {a b : F} (ha : a ∈ NN p m V)
    (hb : b ∈ NN p m V) : a * b ∈ NN p m V := by
  rw [hc.2.2.2.2.1] at ha hb ⊢
  refine ⟨V.mul_mem ha.1 hb.1, fun i => ?_⟩
  rw [hc.1 a ha.1 b hb.1, Pi.add_apply]
  exact (PadicInt.nonarchimedean _ _).trans (max_le (ha.2 i) (hb.2 i))

theorem abelianisationChart_mem_NN_of_le (hc : IsAbelianisationChart p Q V h π μ) {m m' : ℕ} (hm : m ≤ m') {a : F}
    (ha : a ∈ NN p m' V) : a ∈ NN p m V := by
  rw [hc.2.2.2.2.1] at ha ⊢
  exact ⟨ha.1, fun i => (ha.2 i).trans (Pn_le_Pn_of_le p hm)⟩

end Chart

theorem eq_zero_of_le_pow_div_pow (x : ℝ) (A n : ℕ) (hx : 0 ≤ x) (h : ∀ k ≥ n, x ≤ (p : ℝ) ^ A / (p : ℝ) ^ k) :
    x = 0 := by
  apply le_antisymm _ hx
  have ht : Filter.Tendsto (fun k : ℕ => (p : ℝ) ^ A / (p : ℝ) ^ k) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_prime_real₅ p))
  exact ge_of_tendsto ht (Filter.eventually_atTop.2 ⟨n, h⟩)

theorem groupTwoEigenformLemma_of_groupCellBound (hCH : ExistsAbelianisationChart p) (hDY : ChartPowersCongruentOne p) (hL : groupCellBound p) (hOB : LatticeOrbitBound p)
    (hU1 : U1_Cut p) (hIND : TopologicalExistenceClaim p) : GroupTwoEigenformLemma p := by
  intro F _ _ _ _ _ _ φ Q hφ hPP hV hRat hPow hInvφ hConj V z j lam lam' u u' hVo hzV hzP hK
    hlam hlam' hel hel' hu hu' huu hz hz'
  obtain ⟨hAb, hFr, hA, hF, hO⟩ := hV V hVo
  obtain ⟨h, π, μ, hc⟩ := hCH F Q V hVo hRat hPow hAb hA hF
  obtain ⟨c, hdy⟩ := hDY F φ Q V h π μ hφ hVo hc hO
  obtain ⟨n₁, C, hLv⟩ := hL F φ Q hφ hPP hV hRat hPow hInvφ hConj V z j lam lam' u u' hVo hzV
    hzP hK hlam hlam' hel hel' hu hu' huu hz hz'
  obtain ⟨l, hl⟩ := hc.2.2.2.1 lam hlam
  obtain ⟨l', hl'⟩ := hc.2.2.2.1 lam' hlam'
  have hsurj := hc.2.1
  have hNN := hc.2.2.2.2.1
  set k₀ := max (lam z).valuation (lam' z).valuation with hk₀
  have hk0 : InvPrimePow₂ p k₀ ≤ ‖lam z‖ := by
    rw [norm_eq_invPrimePow_valuation p _ hz]; exact Pn_le_Pn_of_le p (le_max_left _ _)
  have hk0' : InvPrimePow₂ p k₀ ≤ ‖lam' z‖ := by
    rw [norm_eq_invPrimePow_valuation p _ hz']; exact Pn_le_Pn_of_le p (le_max_right _ _)
  set K₀ := (u - u').valuation with hK₀
  have hK0 : ‖u - u'‖ = InvPrimePow₂ p K₀ := norm_eq_invPrimePow_valuation p _ (sub_ne_zero.mpr huu)
  refine ⟨n₁ + k₀ + 2, ?_⟩
  intro n hn z' hz'z f hf
  have hNNV : ∀ m x, x ∈ NN p m V → x ∈ V := fun m x hx => ((hNN m x).1 hx).1
  have hz'V : z' ∈ V := by simpa using V.mul_mem hzV (hNNV _ _ hz'z)
  have hidx : (V.index : ℂ_[p]) ≠ 0 := by
    have : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
    exact_mod_cast Subgroup.index_ne_zero_of_finite
  obtain ⟨fC, hfC⟩ := hIND (Lat p (Fin h)) (cell p n (π z')) (cell_clopen p n _)
  obtain ⟨g1, hg1, hμf⟩ := abelianisationChart_cell_mass_eq_index_mul p Q V h π μ hc hz'V n fC hfC
  have hfg : g1 = f := indicator_unique p hg1 hf
  rw [hfg] at hμf
  suffices hμ0 : μ fC = 0 by
    rw [hμ0] at hμf
    exact (mul_eq_zero.mp hμf.symm).resolve_left hidx
  obtain ⟨hKT, Ψ, hπΨ, hΨ1⟩ := hdy (n + j)
  have hTeq : (φ ^ p ^ (n + j + c) : MulAut F) = (φ ^ p ^ j) ^ p ^ (n + c) := by
    have e : n + j + c = j + (n + c) := by ring
    rw [e, pow_add, pow_mul]
  have heT : ∀ x ∈ V, lam ((φ ^ p ^ (n + j + c) : MulAut F) x) = u ^ p ^ (n + c) * lam x := by
    intro x hx; rw [hTeq]; exact eigenform_mulAut_pow p (φ ^ p ^ j) V hK lam u hel _ x hx
  have heT' : ∀ x ∈ V, lam' ((φ ^ p ^ (n + j + c) : MulAut F) x) = u' ^ p ^ (n + c) * lam' x := by
    intro x hx; rw [hTeq]; exact eigenform_mulAut_pow p (φ ^ p ^ j) V hK lam' u' hel' _ x hx
  have hlΨ : ∀ y, l (Ψ y) = u ^ p ^ (n + c) * l y := by
    intro y; obtain ⟨x, hx, rfl⟩ := hsurj y
    rw [← hπΨ x hx, ← hl _ ((hKT x).2 hx), ← hl x hx, heT x hx]
  have hlΨ' : ∀ y, l' (Ψ y) = u' ^ p ^ (n + c) * l' y := by
    intro y; obtain ⟨x, hx, rfl⟩ := hsurj y
    rw [← hπΨ x hx, ← hl' _ ((hKT x).2 hx), ← hl' x hx, heT' x hx]
  have hInvΨ : Inv p μ Ψ :=
    hc.2.2.2.2.2.2.2.2.2.2.2 _ Ψ (continuous_and_invariant_mulAut_pow p Q φ hφ hInvφ _).2 hKT hπΨ
  have hn2 : 2 ≤ n := by omega
  set b : ℤ_[p] := 1 + (p : ℤ_[p]) ^ n with hb
  have hb1 : ‖b - 1‖ = InvPrimePow₂ p n := by rw [hb, add_sub_cancel_left, norm_prime_pow_eq_invPrimePow]
  have hbU : b ∈ U2 p := by rw [U2_iff, hb1]; exact Pn_le_Pn_of_le p hn2
  have hclose_b : ∀ x : Lat p (Fin h), ∀ i, ‖(b • x) i - x i‖ ≤ InvPrimePow₂ p n := by
    intro x i
    have e : (b • x) i - x i = (b - 1) * x i := by simp [smul_eq_mul]; ring
    rw [e, norm_mul, hb1]
    exact (mul_le_of_le_one_right (Pn_pos₂ p n).le (PadicInt.norm_le_one _))
  have hclose_Ψ : ∀ x : Lat p (Fin h), ∀ i, ‖Ψ x i - x i‖ ≤ InvPrimePow₂ p n :=
    fun x i => (hΨ1 x i).trans (Pn_le_Pn_of_le p (by omega))
  have hκ := norm_pow_prime_pow_sub_eq_invPrimePow p hU1 hu hu' hK0 (n + c)
  set κ := K₀ + (n + c)
  set A : ℕ := C + 2 * (k₀ + κ + n)
  apply norm_eq_zero.mp
  apply eq_zero_of_le_pow_div_pow p _ A n (norm_nonneg _)
  intro k hk
  have hOBk := hOB (Fin h) μ b n Ψ ![l, l'] ![u ^ p ^ (n + c), u' ^ p ^ (n + c)] κ k k₀
    ((p : ℝ) ^ (k + C)) fC hbU hb1
    (fun x i => (hΨ1 x i).trans_lt (by
      have := Pn_lt_Pn_of_lt p (m := 0) (n := n + j + 1) (by omega)
      simpa [InvPrimePow₂] using this))
    (hc.2.2.2.2.2.2.2.2.2.2.1 b hbU) hInvΨ
    (by
      intro i x
      fin_cases i
      · simpa using hlΨ x
      · simpa using hlΨ' x)
    (by
      intro i
      fin_cases i
      · simpa using U2_pow p hU1 hu _
      · simpa using U2_pow p hU1 hu' _)
    (by simpa using hκ)
    (fun x y hxy => indicator_apply_eq_of_mem_iff p hfC
      (mem_cell_iff_of_norm_sub_le p n _ y x fun i => (hxy i).trans (Pn_le_Pn_of_le p hk)))
    (fun x => indicator_apply_eq_of_mem_iff p hfC (mem_cell_iff_of_norm_sub_le p n _ _ _ (hclose_b x)))
    (fun x => indicator_apply_eq_of_mem_iff p hfC (mem_cell_iff_of_norm_sub_le p n _ _ _ (hclose_Ψ x)))
    (norm_indicator_apply_le_one p hfC)
    (by
      intro x hx0
      have hxc : x ∈ cell p n (π z') := by
        by_contra hxc; exact hx0 ((hfC x).2 hxc)
      obtain ⟨w, hwV, rfl⟩ := hsurj x
      have hw1 : z'⁻¹ * w ∈ NN p n V := (abelianisationChart_inv_mul_mem_NN_iff p Q V h π μ hc hz'V n w).2 ⟨hwV, hxc⟩
      have hw2 : z⁻¹ * w ∈ NN p (n₁ + k₀ + 2) V := by
        have := abelianisationChart_mul_mem_NN p Q V h π μ hc hz'z (abelianisationChart_mem_NN_of_le p Q V h π μ hc hn hw1)
        simpa [mul_assoc] using this
      have hsmall : ∀ lm : F → ℤ_[p], IsHom p V lm → InvPrimePow₂ p k₀ ≤ ‖lm z‖ → InvPrimePow₂ p k₀ ≤ ‖lm w‖ := by
        intro lm hlm hlz
        have hadd := hlm.2 z hzV (z⁻¹ * w) (hNNV _ _ hw2)
        rw [mul_inv_cancel_left] at hadd
        have hs : ‖lm (z⁻¹ * w)‖ < InvPrimePow₂ p k₀ :=
          ((hw2.2 lm hlm)).trans_lt (Pn_lt_Pn_of_lt p (by omega))
        have e : lm z = lm w + -lm (z⁻¹ * w) := by rw [hadd]; ring
        have := PadicInt.nonarchimedean (lm w) (-lm (z⁻¹ * w))
        rw [← e, norm_neg] at this
        rcases le_max_iff.1 this with h1 | h1
        · exact hlz.trans h1
        · exact absurd (hlz.trans h1) (not_le.2 hs)
      refine ⟨?_, ?_⟩
      · intro i
        fin_cases i
        · simpa [← hl w hwV] using hsmall lam hlam hk0
        · simpa [← hl' w hwV] using hsmall lam' hlam' hk0'
      · intro g hg
        obtain ⟨g2, hg2, hμg⟩ := abelianisationChart_cell_mass_eq_index_mul p Q V h π μ hc hwV k g hg
        rw [hμg]
        exact hLv w (abelianisationChart_mem_NN_of_le p Q V h π μ hc (by omega) hw2) k (by omega) g2 hg2)
    (by omega) (by positivity)
  refine hOBk.trans (le_of_eq ?_)
  have hp0 : (p : ℝ) ≠ 0 := by have := one_lt_prime_real₅ p; positivity
  rw [div_eq_div_iff (pow_ne_zero _ hp0) (pow_ne_zero _ hp0), ← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

end
end AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
