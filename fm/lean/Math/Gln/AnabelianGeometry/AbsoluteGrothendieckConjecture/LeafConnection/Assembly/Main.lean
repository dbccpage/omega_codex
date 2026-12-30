import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.Assembly.LevelAndRadii
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AddingVariables.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.ClassSeparation

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafConnectionAssembly
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_fractionEquiv_galois {g m : ℕ} {G : GaussField₂ p g} {H0 : Subgroup (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)} (Y : Gal G H0) (w : Fin (m + 1) → ℤ)
    (σ : Y.Γ) : ∃ τ : LeafSeriesFractionField m G.CC ≃+* LeafSeriesFractionField m G.CC, ∀ f, τ (ik f) = ik (Y.act w σ f) := by
  refine exists_fractionEquiv_twist _ (fun x => ⟨σ⁻¹ • x, smul_inv_smul σ x⟩) _ fun i => zpow_ne_zero _ ?_
  exact (((Units.isUnit _).map (GaussFieldAbelConverse.zc p)).map G.io).ne_zero

theorem as_fin {m m2 : ℕ} (Z : LeafData₂ p (m + m2)) (b : Fin m → Fin Z.M.h → ℂ_[p]) (b2 : Fin m2 → Fin Z.M.h → ℂ_[p])
    (w : Fin m → ℤ) (w2 : Fin m2 → ℤ) (hb : Z.b = Fin.append b b2) (hw : Z.w = Fin.append w w2) {μ δ0 : ℝ}
    (hR : 0 < Z.R) (hδ : ∀ i, 0 < Z.δ i ∧ Z.δ i ≤ δ0)
    (H : ∃ (Γ : Finset Z.G.CC) (a0 : Fin (m + m2) → ℕ) (n2 : ℕ), ∀ (n : ℕ) (a : Fin (m + m2) → ℕ∞),
      FiniteEntriesLe n a → (∀ i, (a0 i : ℕ∞) ≤ a i) → n2 ≤ n → Z.PolynomialActsOnSpecialisation a n Γ μ) :
    ∃ (Γ : Finset Z.G.CC) (δ : Fin m → ℝ), (∀ i, 0 < δ i ∧ δ i ≤ δ0) ∧ ∀ r0 : ℝ, ∃ r : ℝ, r0 ≤ r ∧
      Gen (Z.M.bt Z.G Z.c b) (Fin.cons r fun i => δ i * r) ∧
      (Z.M.at' Z.G Z.c b w).Acts (Fin.cons r fun i => δ i * r) Γ μ := by
  have hp1 := c1_p_one (p := p)
  have hp : (0 : ℝ) < p := zero_lt_one.trans hp1
  obtain ⟨Γ, a0, n2, H⟩ := H
  refine ⟨Γ, fun i => Z.δ (Fin.castAdd m2 i) / p ^ a0 (Fin.castAdd m2 i), fun i => ⟨?_, ?_⟩, fun r0 => ?_⟩
  · exact div_pos (hδ _).1 (by positivity)
  · exact (div_le_self (hδ _).1.le (one_le_pow₀ hp1.le)).trans (hδ _).2
  obtain ⟨n, h1, h2, h3⟩ := ((eventually_le_prime_pow_mul (p := p) r0 Z.R hR).and ((eventually_ge_atTop n2).and
    (eventually_all.2 fun i => eventually_ge_atTop (a0 i)))).exists
  have e : (fun i : Fin m => Z.δ (Fin.castAdd m2 i) / p ^ a0 (Fin.castAdd m2 i) * ((p : ℝ) ^ n * Z.R)) =
      fun i => Z.δ (Fin.castAdd m2 i) * ((p : ℝ) ^ (n - a0 (Fin.castAdd m2 i)) * Z.R) := by
    funext i
    rw [pow_sub₀ _ hp.ne' (h3 _)]
    ring
  refine ⟨(p : ℝ) ^ n * Z.R, h1, ?_, ?_⟩
  · rw [e]
    have hG := M1.m1_gen Z n (fin a0)
    refine fun i => Fin.cases (hG 0) (fun i => ?_) i
    have := hG (Fin.castAdd m2 i).succ
    simpa only [rd, fin, LeafData₂.β, Dat.bt, Fin.cons_succ, hb, Fin.append_left, ENat.toNat_natCast] using this
  · rw [e]
    refine AddingVariables.a2_acts Z b b2 w w2 hb hw (fun i => a0 (Fin.castAdd m2 i)) n Γ μ (H n _ (fun i => ?_) (fun i => ?_) h2)
    · refine Fin.addCases (fun i => Or.inr ?_) (fun i => Or.inl ?_) i
      · rw [Fin.append_left]; exact_mod_cast h3 _
      · rw [Fin.append_right]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
      · rw [Fin.append_right]; exact le_top

variable (p)

theorem as_asm : AssemblyStatement p := by
  intro hC hG hE H M g m G c b w hL1 hP μ δ0 hμ hδ0
  obtain ⟨m2, b2, w2, hT, hli, hB⟩ := hE M g m G c b w hP
  have hL : Lin G.io (M.bt G c (Fin.append b b2)) := ⟨hT.1, fun i => ⟨(hT.2.2 i).1, (hT.2.2 i).2.1⟩⟩
  obtain ⟨j, C, hC0, hCb, hQ⟩ := as_level hL (half_pos hμ)
  obtain ⟨B, hBw, hBle, heqv, htoA, hofA⟩ := hB j
  have hg : 0 < g := Nat.pos_of_ne_zero fun e => hP.1 (by subst e; exact Subsingleton.elim _ _)
  obtain ⟨Y⟩ := hG M.p3 g G B.H0 hg B.H0_open
  choose τK hτ using exists_fractionEquiv_galois Y B.wt
  obtain ⟨r0, hr0⟩ := exists_tangentForm_ne_zero M hT 0
  obtain ⟨Q0⟩ := hC G.CC G.io _ _ _ hL
  obtain ⟨Q1⟩ := hC G.CC G.io _ _ _ (as_lin_lev hL j)
  have hn : 0 < ‖M.bt G c (Fin.append b b2) 0 (M.δ r0)‖ := norm_pos_iff.2 hr0
  obtain ⟨R, δ, hR, hδ, hgen, norms_le_uniformBound, h0, h1⟩ := as_radii hL j Q0 Q1
    (ε := min (min δ0 1) (min (‖M.bt G c (Fin.append b b2) 0 (M.δ r0)‖ / 2 / C) (μ / 2 / C))) (by positivity)
  obtain ⟨Nx, ξ, hξ⟩ := as_reps (hL.2 0).2 j
  simp only [le_min_iff, le_div_iff₀ hC0] at hδ
  let Z : LeafData₂ p (m + m2) :=
    { M := M, g := g, G := G, c := c, b := Fin.append b b2, w := Fin.append w w2, tan := hT, li := hli, j := j
      B := B, hw := hBw, H0_le := hBle, Y := Y, eqv := heqv Y, to_A := htoA, of_A := hofA, τK := τK, fieldAction_embedding := hτ
      r0 := r0, r0_ne := hr0, R := R, δ := δ, gen := hgen, big := norms_le_uniformBound
      dom := fun i => ((mul_le_mul_of_nonneg_left (hCb _ _) (hδ i).1.le).trans (hδ i).2.2.1).trans_lt
        (half_lt_self hn)
      δ_le := fun i => (hδ i).2.1.2, Q0 := Q0, Q1 := Q1, ρ0_ge := h0, ρ1_ge := h1, Nx := Nx, ξ := ξ, reps := hξ }
  exact as_fin Z b b2 w w2 rfl rfl hR (fun i => ⟨(hδ i).1, (hδ i).2.1.1⟩) (H _ Z (μ / 2) μ hL1 (half_pos hμ)
    (half_lt_self hμ) ⟨(hQ Q1).1, fun i =>
      (mul_le_mul_of_nonneg_left ((hQ Q1).2 i) (hδ i).1.le).trans (hδ i).2.2.2⟩)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafConnectionAssembly
