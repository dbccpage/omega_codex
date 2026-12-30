import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.Assembly.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafLattices.VariableRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafLattices.FormCompletion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafLattices.OpenStabiliser

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafConnectionAssembly AbsoluteGrothendieck.ClosedSurfaceClasses.S
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_inv_norm_coeff_one_le_bounds {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
    {m h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} (hL : Lin io β) {μ : ℝ} (hμ : 0 < μ)
    (n : ℕ) : ∃ (j : ℕ) (B : ℝ), n ≤ j ∧ 0 < B ∧ (∀ i a, ‖β i a‖ ≤ B) ∧
    ∀ Q : DiscCoordinates (lev j β), (p : ℝ) ^ (1 / 2 : ℝ) * ‖PowerSeries.coeff 1 (Q.l 0)‖⁻¹ ≤ μ ∧
      ∀ i : Fin m, (p : ℝ) ^ (1 / 2 : ℝ) * ‖PowerSeries.coeff 1 (Q.l i.succ)‖⁻¹ ≤ B := by
  have hp1 := c1_p_one (p := p)
  have hp : (0 : ℝ) < p := zero_lt_one.trans hp1
  obtain ⟨B, hB0, hB⟩ := exists_norm_linearForm_le (β := β) hL.1 fun i => (hL.2 i).2
  have hq : 1 ≤ (p : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hp1.le (by norm_num)
  obtain ⟨j, hj, hn⟩ := ((eventually_le_prime_pow_mul (p := p) ((p : ℝ) ^ (1 / 2 : ℝ) * (p * B)) μ hμ).and
    (eventually_ge_atTop n)).exists
  have h1 : B ≤ (p : ℝ) ^ (1 / 2 : ℝ) * (p * B) :=
    (le_mul_of_one_le_left hB0 hp1.le).trans (le_mul_of_one_le_left (by positivity) hq)
  refine ⟨j, (p : ℝ) ^ (1 / 2 : ℝ) * (p * B) + 1, hn, by positivity, fun i a => by linarith [hB i a],
    fun Q => ⟨?_, fun i => ?_⟩⟩
  · have := Q.l_big 0 (((p : ℝ) ^ j)⁻¹ * B) fun a => by
      simp only [lev, Fin.cons_zero, norm_mul, norm_pow, as_norm_p hL, inv_pow]
      exact mul_le_mul_of_nonneg_left (hB 0 a) (by positivity)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    rw [← div_le_iff₀' (by positivity)] at hj
    exact le_of_eq_of_le (by field_simp) hj
  · have := Q.l_big i.succ B fun a => hB i.succ a
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (by linarith)

theorem exists_gen_radii_lfW_acts {m m2 : ℕ} (Z : LeafData₂ p (m + m2)) (lam ζ : Fin Z.M.h → ℂ_[p]) (b : Fin m → Fin Z.M.h → ℂ_[p])
    (b2 : Fin m2 → Fin Z.M.h → ℂ_[p]) (w : Fin m → ℤ) (w2 : Fin m2 → ℤ) (hb : Z.b = Fin.append b b2)
    (hw : Z.w = Fin.append w w2) {μ : ℝ} (hR : 0 < Z.R) (hδ : ∀ i, 0 < Z.δ i) (H : Fin0 Z lam ζ μ) (r0 : ℝ) :
    ∃ (Γ : Finset Z.G.CC) (r : Fin (m + 1) → ℝ), (∀ i, r0 ≤ r i) ∧ Gen (Z.M.bt Z.G Z.c b) r ∧
      (lfW Z.M lam ζ Z.G.io (Z.M.bt Z.G Z.c b) (Fin.cons 1 w)).Acts r Γ μ := by
  have hp1 := c1_p_one (p := p)
  have hp : (0 : ℝ) < p := zero_lt_one.trans hp1
  obtain ⟨Γ, a0, n2, H⟩ := H
  obtain ⟨n, ⟨h1, h4⟩, h2, h3⟩ := (((eventually_le_prime_pow_mul (p := p) r0 Z.R hR).and (eventually_all.2 fun i =>
    eventually_le_prime_pow_mul (p := p) r0 (Z.δ i / p ^ a0 i * Z.R) (by have := hδ i; positivity))).and
    ((eventually_ge_atTop n2).and (eventually_all.2 fun i => eventually_ge_atTop (a0 i)))).exists
  refine ⟨Γ, Fin.cons ((p : ℝ) ^ n * Z.R) fun i =>
    Z.δ (Fin.castAdd m2 i) * ((p : ℝ) ^ (n - a0 (Fin.castAdd m2 i)) * Z.R), fun i => ?_, ?_, ?_⟩
  · refine Fin.cases h1 (fun i => (h4 (Fin.castAdd m2 i)).trans_eq ?_) i
    rw [Fin.cons_succ, pow_sub₀ _ hp.ne' (h3 _)]
    ring
  · have hG := M1.m1_gen Z n (fin a0)
    refine fun i => Fin.cases (hG 0) (fun i => ?_) i
    have := hG (Fin.castAdd m2 i).succ
    simpa only [rd, fin, LeafData₂.β, Dat.bt, Fin.cons_succ, hb, Fin.append_left, ENat.toNat_natCast] using this
  · refine lfW_acts_cons_radii Z lam ζ b b2 w w2 hb hw (fun i => a0 (Fin.castAdd m2 i)) n Γ μ
      (H n _ (fun i => ?_) (fun i => ?_) h2)
    · refine Fin.addCases (fun i => Or.inr ?_) (fun i => Or.inl ?_) i
      · rw [Fin.append_left]; exact_mod_cast h3 _
      · rw [Fin.append_right]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
      · rw [Fin.append_right]; exact le_top

variable (p)

theorem leafSplittingAssembly_holds : LeafSplittingAssembly p := by
  intro hC hG H M lam ζ g m G c b hL1 hζ hN _ hfix hc0 hc hb hind hsep _ μ r1 hμ
  obtain ⟨n, hζ⟩ := hζ
  obtain ⟨H', hH', hfx⟩ := exists_open_subgroup_fixing_and_trivial_mod_pow M hζ
  obtain ⟨w, hw⟩ : ∃ w : Fin m → ℤ, w = 0 := ⟨_, rfl⟩
  obtain ⟨m2, b2, w2, hT, hli, hB⟩ := exists_linearIndependent_append_forms M G c b w hc0 hc (by subst hw; exact hb) hind hsep H' hH'
  have hL : Lin G.io (M.bt G c (Fin.append b b2)) := ⟨hT.1, fun i => ⟨(hT.2.2 i).1, (hT.2.2 i).2.1⟩⟩
  obtain ⟨j, C, hnj, hC0, hCb, hQ⟩ := exists_inv_norm_coeff_one_le_bounds hL (half_pos hμ) n
  obtain ⟨B, hBw, hBle, hBH, heqv, htoA, hofA⟩ := hB j
  have hg : 0 < g := Nat.pos_of_ne_zero fun e => hc0 (by subst e; exact Subsingleton.elim _ _)
  obtain ⟨Y⟩ := hG M.p3 g G B.H0 hg B.H0_open
  choose τK hτ using exists_fractionEquiv_galois Y B.wt
  obtain ⟨r0, hr0⟩ := exists_tangentForm_ne_zero M hT 0
  obtain ⟨Q0⟩ := hC G.CC G.io _ _ _ hL
  obtain ⟨Q1⟩ := hC G.CC G.io _ _ _ (as_lin_lev hL j)
  have hn : 0 < ‖M.bt G c (Fin.append b b2) 0 (M.δ r0)‖ := norm_pos_iff.2 hr0
  obtain ⟨R, δ, hR, hδ, hgen, norms_le_uniformBound, h0, h1⟩ := as_radii hL j Q0 Q1
    (ε := min 1 (min (‖M.bt G c (Fin.append b b2) 0 (M.δ r0)‖ / 2 / C) (μ / 2 / C))) (by positivity)
  obtain ⟨Nx, ξ, hξ⟩ := as_reps (hL.2 0).2 j
  simp only [le_min_iff, le_div_iff₀ hC0] at hδ
  let Z : LeafData₂ p (m + m2) :=
    { M := M, g := g, G := G, c := c, b := Fin.append b b2, w := Fin.append w w2, tan := hT, li := hli, j := j
      B := B, hw := hBw, H0_le := hBle, Y := Y, eqv := heqv Y, to_A := htoA, of_A := hofA, τK := τK, fieldAction_embedding := hτ
      r0 := r0, r0_ne := hr0, R := R, δ := δ, gen := hgen, big := norms_le_uniformBound
      dom := fun i => ((mul_le_mul_of_nonneg_left (hCb _ _) (hδ i).1.le).trans (hδ i).2.2.1).trans_lt
        (half_lt_self hn)
      δ_le := fun i => (hδ i).2.1, Q0 := Q0, Q1 := Q1, ρ0_ge := h0, ρ1_ge := h1, Nx := Nx, ξ := ξ, reps := hξ }
  rw [leafModule_eq_lfW, ← hw]
  exact exists_gen_radii_lfW_acts Z lam ζ b b2 w w2 rfl rfl hR (fun i => (hδ i).1) (H _ Z lam ζ (μ / 2) μ
    ⟨⟨n, hnj, hζ, fun σ hσ => hfx σ (hBH hσ)⟩, hN, hfix⟩ hL1 (half_pos hμ)
    (half_lt_self hμ) ⟨(hQ Q1).1, fun i =>
      (mul_le_mul_of_nonneg_left ((hQ Q1).2 i) (hδ i).1.le).trans (hδ i).2.2.2⟩) r1

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
