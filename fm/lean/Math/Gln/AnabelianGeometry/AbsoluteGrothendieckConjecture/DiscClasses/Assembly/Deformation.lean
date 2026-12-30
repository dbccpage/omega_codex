import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Assembly.Representatives

namespace AbsoluteGrothendieck.DiscClassDeformation.Top
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation
open AbsoluteGrothendieck.L0 (GaussField₂ form)
noncomputable section

theorem exists_large_radius_good {p : ℕ} [Fact p.Prime] (hS : ThickLeafTheorem p) (M : Dat p) (g : ℕ) (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (μ : ℝ) (h1 : M.L1) (hc : M.IsPt c Fin.elim0 Fin.elim0) (hμ : 0 < μ) (r0 : ℝ) :
    ∃ r : Fin 1 → ℝ, r0 ≤ r 0 ∧ (M.ln G c).Good μ r := by
  obtain ⟨Γ, δ, -, h2⟩ := hS M g 0 G c Fin.elim0 Fin.elim0 h1 hc μ 1 hμ one_pos
  obtain ⟨r, h3, h4, h5⟩ := h2 (max r0 μ⁻¹)
  refine ⟨Fin.cons r fun i => δ i * r, (le_max_left _ _).trans h3, h4, ?_, fun i => i.elim0, Γ, h5⟩
  have h6 : μ⁻¹ ≤ r := (le_max_right _ _).trans h3
  show 1 ≤ μ * r
  rw [← mul_inv_cancel₀ hμ.ne']
  exact mul_le_mul_of_nonneg_left h6 hμ.le

theorem bt_sub_eq_p_pow_mul {p : ℕ} [Fact p.Prime] (M : Dat p) (g : ℕ) (G : GaussField₂ p g) (c e : Fin g → Fin M.h → ℂ_[p]) (N : ℕ)
    (i : Fin 1) (a : Fin M.h → ℤ_[p]) :
    M.bt G (c + (p : ℂ_[p]) ^ N • e) Fin.elim0 i a - M.bt G c Fin.elim0 i a =
      (p : G.CC) ^ N * (M.bt G (c + (p : ℂ_[p]) ^ 0 • e) Fin.elim0 i a - M.bt G c Fin.elim0 i a) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hf : ∀ (n : ℕ) k, form ((c + (p : ℂ_[p]) ^ n • e) k) a = form (c k) a + (p : ℂ_[p]) ^ n * form (e k) a :=
    fun n k => by
      simp only [form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Dat.bt, Fin.cons_zero, hf, map_add, map_mul, map_pow, map_natCast, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem discDeformationStatementOfParts_holds (p : ℕ) [Fact p.Prime] : DiscDeformationStatementOfParts p := by
  intro hTan hSt hCh hSpl hTh hCd hDle hCls hS M g G c e μ h1 hc he hμ
  have hT := hTan M g 0 G c Fin.elim0 Fin.elim0 hc
  have hT' := fun N => hTan M g 0 G _ Fin.elim0 Fin.elim0 (he N)
  obtain ⟨r, -, hr⟩ := exists_large_radius_good hS M g G c μ h1 hc hμ 0
  obtain ⟨s1, -, -, q, v, γ, s3⟩ :=
    exists_horizontalCoordinates_split_generators hSt hCh hSpl hTh M G.CC G.io 0 _ _ r μ hT (fun j => j.elim0) (h1 G.CC G.io _ _ hT) hμ hr
  have hC := good_cond hμ hr
  obtain ⟨K, hK⟩ := hCd M G.CC G.io _ _ r hT hr.1
  obtain ⟨ε, η, hε, hη, hD⟩ := hDle G.CC _ _ _ _ r μ K q v γ s1 hC s3
  obtain ⟨η', hη', hK'⟩ := hK ε hε
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i a,
      ‖M.bt G (c + (p : ℂ_[p]) ^ 0 • e) Fin.elim0 i a - M.bt G c Fin.elim0 i a‖ ≤ B := by
    obtain ⟨r1, -, hr1⟩ := exists_large_radius_good hS M g G _ μ h1 (he 0) hμ 0
    obtain ⟨_, _, d1⟩ := hSt M G.CC G.io 0 _ _ r1 (hT' 0) (fun j => j.elim0) hr1.1
    obtain ⟨_, _, d0⟩ := s1
    obtain ⟨B1, b1⟩ := d1.rg.bdd
    obtain ⟨B0, b0⟩ := d0.rg.bdd
    exact ⟨B1 + B0, fun i a => (norm_sub_le _ _).trans (add_le_add (b1 i a) (b0 i a))⟩
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have ht : Filter.Tendsto (fun N : ℕ => (p : ℝ)⁻¹ ^ N * B) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1).mul_const B
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (ht.eventually (ge_mem_nhds (lt_min hη hη')))
  refine ⟨N0, fun N hN x => ?_⟩
  have hb : ∀ i a, ‖M.bt G (c + (p : ℂ_[p]) ^ N • e) Fin.elim0 i a - M.bt G c Fin.elim0 i a‖ ≤ min η η' :=
    fun i a => by
      rw [bt_sub_eq_p_pow_mul, norm_mul, norm_pow, G.norm_p]
      exact (mul_le_mul_of_nonneg_left (hB i a) (pow_nonneg hp0 N)).trans (hN0 N hN)
  obtain ⟨hh0, hh1, U0, U1, d0, d1, e1, e2, e3⟩ := hK' _ (hT' N) fun i a => (hb i a).trans (min_le_right _ _)
  obtain ⟨r', hle, hr'⟩ := exists_large_radius_good hS M g G _ μ h1 (he N) hμ (r 0)
  have c1 := hCls M G.CC G.io _ _ _ μ rfl h1 (hT' N) hμ ⟨r', hr'⟩
  have c0 := hCls M G.CC G.io _ _ _ μ rfl h1 hT hμ ⟨r, hr⟩
  have hr1 := c1.1 r r' hr' hle d1.rg.gen hC.2.1
  obtain ⟨-, -, -, q1, v1, γ1, t3⟩ :=
    exists_horizontalCoordinates_split_generators hSt hCh hSpl hTh M G.CC G.io 0 _ _ r μ (hT' N) (fun j => j.elim0) (h1 G.CC G.io _ _ (hT' N)) hμ hr1
  have h9 := hD _ hh0 hh1 U0 U1 d0 d1 (fun i a => (hb i a).trans (min_le_left _ _)) e1 e2 e3 q1 v1 γ1 t3 x
  have a1 := c1.2.1 _ r x (Classical.epsilon_spec ⟨r, hr1⟩) hr1
  have a0 := c0.2.1 _ r x (Classical.epsilon_spec ⟨r, hr⟩) hr
  exact congrArg (· - 1) (((congrArg (fun W : Submodule (LeafSeriesFractionField 0 G.CC) (Fin M.R → LeafSeriesFractionField 0 G.CC) =>
    Module.finrank (LeafSeriesFractionField 0 G.CC) W) a1).trans h9).trans (congrArg (fun W : Submodule (LeafSeriesFractionField 0 G.CC) (Fin M.R → LeafSeriesFractionField 0 G.CC) =>
    Module.finrank (LeafSeriesFractionField 0 G.CC) W) a0).symm)

end
end AbsoluteGrothendieck.DiscClassDeformation.Top
