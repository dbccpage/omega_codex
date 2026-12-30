import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.GindikinKarpelevich
open Matrix MeasureTheory Finset Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.L
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ}
def Good (ψ : ℕ → G 𝕜 n → ℂ) : Prop := ∀ i, Continuous (ψ i) ∧ ψ i 1 = 1 ∧ (∀ p g, MemMaximalParabolic i p → ψ i (p * g) = ψ i g) ∧
  ∀ X, ∃ q : ℝ, 0 ≤ q ∧ q ≤ (1 + ‖X‖ ^ 2)⁻¹ ∧ ψ i (nb i X) = q
theorem tri_P {b : G 𝕜 n} (hb : b.val.BlockTriangular id) (i) : MemMaximalParabolic i b := fun a c h1 h2 =>
  hb (show c < a from Fin.lt_def.2 (by omega))
theorem cB_eq_prod_of_mem_maximalCompact {χ : Fin n → 𝕜 → ℂ} {t : G 𝕜 n} (hk : t ∈ MaximalCompactGL 𝕜 n) (ht : t.val.BlockTriangular id) :
    cB χ t = ∏ a, χ a (t.val a a) := by simp [cB, tri_K hk ht]
variable (hE : Ext 𝕜) (hM : Mon 𝕜) (hG : GK 𝕜) (hB : Big 𝕜)
include hE hM hG hB
set_option maxHeartbeats 800000 in
theorem cyc_ind (n : ℕ) : ∀ (χ : Fin n → 𝕜 → ℂ) (ν : Fin n → ℝ), (∀ a, IsQuasiCharacter₂ (χ a)) → HasRealExponents χ ν → StrictAnti ν →
    ∀ ψ : ℕ → G 𝕜 n → ℂ, Good ψ → ∀ φ₀, Continuous φ₀ → Eqv χ φ₀ → φ₀ 1 ≠ 0 → ∃ (N : ℕ → ℕ) (δ : ℝ), 0 < δ ∧
      ∀ φ, Continuous φ → Eqv χ φ → (∀ k ∈ MaximalCompactGL 𝕜 n, ‖φ k - (∏ i ∈ range n, ψ i k ^ N i) * φ₀ k‖ ≤ δ) → Cy χ φ := by
  induction n with
  | zero =>
    refine fun χ ν q N s ψ g φ₀ c e z => ⟨0, ‖φ₀ 1‖ / 2, by positivity, fun φ c' e' h v _ _ y => funext fun g => ?_⟩
    have o : ∀ k : G 𝕜 0, k = 1 := fun k => Units.ext (Subsingleton.elim _ _)
    have := y g
    simp only [o (_ * g), o (Subtype.val _), integral_const, probReal_univ, one_smul] at this
    rw [o g]
    refine (mul_eq_zero.1 this).resolve_left fun e => ?_
    have := h 1 (one_mem _)
    have p := norm_pos_iff.2 z
    simp [e] at this; linarith
  | succ j ih =>
    intro χ ν q N s ψ g φ₀ c e z
    have ec := emb_cont (𝕜 := 𝕜) (j := j) (l := 1)
    have nc := continuous_nb (𝕜 := 𝕜) (n := j + 1) (j := j)
    have pc := continuous_ph (n := j + 1) hE
    have sc := continuous_of_smoothG₄ (smoothG_nuCpow (𝕜 := 𝕜) (n := j) (-((1 : ℕ) / 2 : ℂ)))
    have gc := fun i => (g i).1
    have q1 := fun a => (q a).one
    obtain ⟨N', δ, d0, H⟩ := ih (fun a => χ (Fin.castAdd 1 a)) (fun a => ν (Fin.castAdd 1 a)) (fun a => q _)
      (fun a => N _) (fun a b h => s h) (fun i x => ψ i (emb 1 x)) (fun i => ⟨by fun_prop, by simp [(g i).2.1],
        fun p x h => by simp only [map_mul]; exact (g i).2.2.1 _ _ (emb_P i h), fun X => by
          obtain ⟨Y, a, b⟩ := exists_emb_nb_eq_nb i X
          obtain ⟨r, r0, r1, r2⟩ := (g i).2.2.2 Y
          exact ⟨r, r0, r1.trans (inv_anti₀ (by positivity) (by nlinarith [norm_nonneg X])), by simp only [a, r2]⟩⟩)
      (fun x => nuCpow (-((1 : ℕ) / 2 : ℂ)) x * φ₀ (emb 1 x)) (by fun_prop) (fun b x hb => by
        simp only [map_mul]
        rw [e _ _ (emb_tri hb), ← nus_mul_cB_emb q1 hb]; ring) (by simpa using z)
    obtain ⟨μ, _⟩ : ∃ μ : Measure (LowerLeftBlockIndex (j + 1) j → 𝕜), μ.IsAddHaarMeasure := ⟨Measure.addHaar, inferInstance⟩
    have b : Brk ν j := ⟨by omega, fun a c h1 h2 => s (Fin.lt_def.2 (by omega))⟩
    obtain ⟨h, hh⟩ : ∃ h : G 𝕜 (j + 1) → ℂ, ∀ x, h x = (∏ i ∈ range j, ψ i x ^ N' i) * φ₀ x := ⟨_, fun _ => rfl⟩
    have hc : Continuous h := by rw [funext hh]; fun_prop
    have he : Eqv χ h := fun b x hb => by simp only [hh, fun i => (g i).2.2.1 b x (tri_P hb i), e b x hb]; ring
    obtain ⟨B, B0, hB'⟩ := bdK hc 1
    simp only [mul_one] at hB'
    set W := ∫ X, ph ν (nb j X) ∂μ
    have W0 : 0 ≤ W := integral_nonneg fun _ => (sphericalFunction_pos _ _).le
    have IN := fun f a b' B c k hk => integrable_mul_nb_and_integral_eq hE hM hG μ s.antitone b N (f := f) a b' (B := B) c (k := k) hk
    choose r r0 r1 r2 using (g j).2.2.2
    obtain ⟨N0, I, I0, L⟩ := laplaceU μ (Y := MaximalCompactGL 𝕜 j) (h := fun y X => h (emb 1 y * nb j X))
      (hc.comp ((ec.comp (continuous_subtype_val.comp continuous_fst)).mul (nc.comp continuous_snd))) (fun y => (IN h hc he B hB' (emb 1 y.1) (emb_K (l := 1) y.2)).1) (B := B * W + B)
      (fun y => (IN h hc he B hB' (emb 1 y.1) (emb_K (l := 1) y.2)).2.1.trans (by linarith))
      (fun y => by
        rw [lowerUnipotent_zero₄, mul_one]; exact (hB' (emb 1 y.1) (emb_K (l := 1) y.2).1).trans (by nlinarith [mul_nonneg B0 W0])) (by positivity)
      (w := fun X => ph ν (nb j X)) (by fun_prop) (integrable_ph_nb hE hM hG μ s.antitone b) (fun _ => sphericalFunction_pos _ _)
      (by simp [lowerUnipotent_zero₄, sphericalFunction_one hE]) (q := r)
      (by rw [show r = fun X => (ψ j (nb j X)).re from funext fun X => by simp [r2]]; fun_prop)
      (by have := r2 0; rw [lowerUnipotent_zero₄, (g j).2.1] at this; exact_mod_cast this.symm) r0 r1 (half_pos d0)
    let f : G 𝕜 (j + 1) → ℂ := fun x => ψ j x ^ N0 * h x
    have fc : Continuous f := by simp only [f]; fun_prop
    have fe : Eqv χ f := fun b x hb => by simp only [f, (g j).2.2.1 b x (tri_P hb j), he b x hb]; ring
    obtain ⟨B1, -, hB1⟩ := bdK fc 1
    simp only [mul_one] at hB1
    refine ⟨Function.update N' j N0, δ / 2 * I / (W + 1), by positivity, fun φ c' e' near => ?_⟩
    obtain ⟨B2, B20, hB2⟩ := bdK c' 1
    simp only [mul_one] at hB2
    have ne2 : ∀ k ∈ MaximalCompactGL 𝕜 (j + 1), ‖(φ - f) k‖ ≤ δ / 2 * I / (W + 1) := fun k hk => by
      have := near k hk
      rw [prod_range_succ, Function.update_self, prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (mem_range.1 hi).ne]] at this
      refine le_of_eq_of_le (congrArg norm ?_) this
      simp only [f, hh, Pi.sub_apply]; ring
    let F : G 𝕜 j → ℂ := fun x => (I : ℂ)⁻¹ * ∫ X, φ (nb j X * emb 1 x) ∂μ
    have FK : ∀ k ∈ MaximalCompactGL 𝕜 j, F k = (I : ℂ)⁻¹ * ∫ X, φ (emb 1 k * nb j X) ∂μ := fun k hk => by
      rw [(IN φ c' e' B2 hB2 (emb 1 k) (emb_K (l := 1) hk)).2.2]
    have Fc : Continuous F := continuous_const.mul (continuous_iff_continuousAt.2 fun x => by
      obtain ⟨Ω, o1, o2⟩ := exists_compact_mem_nhds x
      obtain ⟨C, hC⟩ := exists_ph_mul_le_of_isCompact hE ν (o1.image ec)
      refine continuousAt_of_dominated (bound := fun X => B2 * (C * ph ν (nb j X))) (.of_forall fun y => Continuous.aestronglyMeasurable (by fun_prop))
        (mem_of_superset o2 fun y hy => ae_of_all μ fun X => (norm_le_mul_ph_of_eqv hE N e' hB2 _).trans
          (mul_le_mul_of_nonneg_left (hC _ ⟨y, hy, rfl⟩ _) B20))
        (((integrable_ph_nb hE hM hG μ s.antitone b).const_mul C).const_mul B2)
        (.of_forall fun X => Continuous.continuousAt (by fun_prop)))
    obtain ⟨φ', a1, a2, a3, -⟩ := (hE j).2.2 (fun a => χ (Fin.castAdd 1 a)) F (fun a => q _) fun t ht tt k hk => by
      rw [FK _ (mul_mem ht hk), FK _ hk, ← cB_eq_prod_of_mem_maximalCompact (χ := fun a => χ (Fin.castAdd 1 a)) ht tt, ← nus_mul_cB_emb q1 tt, detNormPow_eq_one_of_mem_maximalCompact _ ht, one_mul,
        mul_left_comm, ← integral_const_mul (cB _ _)]
      simp only [map_mul, mul_assoc, e' _ _ (emb_tri tt)]
    refine desc hE hM hG hB μ q s.antitone b N c' e' (a3 Fc) (fun k hk => (a2 k hk).trans (FK k hk))
      (H φ' (a3 Fc) a1 fun k hk => ?_)
    have I1 : (I : ℂ) ≠ 0 := by simpa using I0.ne'
    have l1 := L ⟨k, hk⟩
    have i1 := IN φ c' e' B2 hB2 _ (emb_K (l := 1) hk)
    have i2 := IN f fc fe B1 hB1 _ (emb_K (l := 1) hk)
    have i3 := (IN (φ - f) (c'.sub fc) (fun b x hb => by simp only [Pi.sub_apply, e' b x hb, fe b x hb]; ring) _ ne2 _
      (emb_K (l := 1) hk)).2.1
    have i4 := (norm_integral_le_integral_norm _).trans i3
    simp only [Pi.sub_apply] at i4
    rw [integral_sub i1.1 i2.1] at i4
    simp only [lowerUnipotent_zero₄, mul_one] at l1
    have e1 : ∫ X, f (emb 1 k * nb j X) ∂μ = ∫ X, (r X : ℂ) ^ N0 * h (emb 1 k * nb j X) ∂μ := by
      simp only [f, (g j).2.2.1 _ _ (emb_K (l := 1) hk).2, r2]
    rw [a2 k hk, FK k hk, detNormPow_eq_one_of_mem_maximalCompact _ hk, one_mul, show (I : ℂ)⁻¹ * ∫ X, φ (emb 1 k * nb j X) ∂μ -
      (∏ i ∈ range j, ψ i (emb 1 k) ^ N' i) * φ₀ (emb 1 k) = (I : ℂ)⁻¹ * ((∫ X, φ (emb 1 k * nb j X) ∂μ -
        ∫ X, f (emb 1 k * nb j X) ∂μ) + (∫ X, f (emb 1 k * nb j X) ∂μ - I * h (emb 1 k))) by
          simp only [hh]; field_simp; ring, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg I0.le,
      inv_mul_le_iff₀ I0]
    rw [← e1] at l1
    have i5 : δ / 2 * I / (W + 1) * W ≤ δ / 2 * I := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [mul_pos (half_pos d0) I0]
    linarith [norm_add_le (∫ X, φ (emb 1 k * nb j X) ∂μ - ∫ X, f (emb 1 k * nb j X) ∂μ)
      (∫ X, f (emb 1 k * nb j X) ∂μ - I * h (emb 1 k))]
end LocalHarmonicAnalysis.Lr.L
open LocalHarmonicAnalysis.Lr.L AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc in
theorem LocalHarmonicAnalysis.Lr.cyc {𝕜 : Type} [RCLike 𝕜] : Cyc 𝕜 := fun n χ ν q N s f₀ h0 z => by
  choose ψ p1 p2 p3 using psi (𝕜 := 𝕜) n
  obtain ⟨M, δ, d0, H⟩ := cyc_ind ext mon gk big n χ ν q N s ψ (fun i => ⟨continuous_of_smoothG₄ (p1 i).1, by
    simpa [lowerUnipotent_zero₄, RowExteriorNorm, iwasawaDiag_one ext] using p3 i 0, p2 i, fun X => ⟨_, by positivity,
      inv_anti₀ (by positivity) (mon n i 0 X 1 zero_le_one le_rfl).2.2.2.2, p3 i X⟩⟩) f₀ (continuous_of_smoothG₄ h0.1) h0.2.2 z
  have mul : ∀ i, ∀ f ∈ PrincipalSeriesSubmodule₂ χ, ψ i * f ∈ PrincipalSeriesSubmodule₂ χ := fun i f hf => ⟨smoothG_mul (p1 i).1 hf.1, G.finiteUnder_mul_of_finiteUnder (p1 i).2.1 hf.2.1,
    fun b g hb => by simp only [Pi.mul_apply, p2 i b g (tri_P hb i), hf.2.2 b g hb]; ring⟩
  have pw : ∀ i m, ∀ f ∈ PrincipalSeriesSubmodule₂ χ, ψ i ^ m * f ∈ PrincipalSeriesSubmodule₂ χ := fun i m f hf => by
    induction m with
    | zero => simpa using hf
    | succ m ih => rw [pow_succ', mul_assoc]; exact mul i _ ih
  have pr : ∀ m, (∏ i ∈ range m, ψ i ^ M i) * f₀ ∈ PrincipalSeriesSubmodule₂ χ := fun m => by
    induction m with
    | zero => simpa using h0
    | succ m ih => rw [prod_range_succ_comm, mul_assoc]; exact pw _ _ _ ih
  exact ⟨_, pr n, H _ (continuous_of_smoothG₄ (pr n).1) (pr n).2.2 fun k _ => by simp [d0.le]⟩
