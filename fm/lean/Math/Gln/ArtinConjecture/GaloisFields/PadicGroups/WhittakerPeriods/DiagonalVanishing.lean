import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.ConjugatedTransvections
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.IntegralMatrices
import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.WhittakerFunctional
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerFunctionalSupport
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem norm_le_unif {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {y : x.K} (hy : ‖y‖ < 1) : ‖y‖ ≤ ‖(ϖ : x.K)‖ := by
  refine Valued.toNormedField.norm_le_iff.2 ?_
  rw [h]
  have h1 : Valued.v y < 1 := Valued.toNormedField.norm_lt_one_iff.1 hy
  refine (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 ?_
  rwa [← WithZero.exp_add, show (-1 : ℤ) + 1 = 0 by norm_num, WithZero.exp_zero]

def da (a₀ : x.Kˣ) : x.G n := dg (fun i => if i.val = 0 then a₀ else 1)

theorem upperLeftBlockEmbed_eq_cornerDiagonal (_hn : 2 ≤ n) (a : x.G 1) (a₀ : x.Kˣ) (ha : (a₀ : x.K) = a.val 0 0) :
    upperLeftBlockEmbed n a.val = (da a₀ : x.G n).val := by
  ext i j
  simp only [upperLeftBlockEmbed, da, dg, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hi : i.val < 1 ∧ j.val < 1
  · rw [dif_pos hi, if_pos (Fin.ext (by omega) : i = j), if_pos (show i.val = 0 by omega), ha]
    rw [Subsingleton.elim (⟨i.val, hi.1⟩ : Fin 1) 0, Subsingleton.elim (⟨j.val, hi.2⟩ : Fin 1) 0]
  · rw [dif_neg hi]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl, if_neg (show ¬ i.val = 0 by omega), Units.val_one]
    · rw [if_neg hij, if_neg hij]

theorem det_da_eq (hn : 1 ≤ n) (a₀ : x.Kˣ) : (da a₀ : x.G n).val.det = (a₀ : x.K) := by
  simp only [da, dg, Matrix.det_diagonal]
  rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext h)), Units.val_one]
  · simp

theorem da_mem_ZK_of_norm_eq_one (a₀ : x.Kˣ) (ha : ‖(a₀ : x.K)‖ = 1) : (da a₀ : x.G n) ∈ CenterMulIntegralPoints x n := by
  have key : ∀ f : Fin n → x.Kˣ, (∀ i, ‖(f i : x.K)‖ = 1) → IsIntegralUnitDet (dg f).val := by
    intro f hf
    refine ⟨fun i j => ?_, ?_⟩
    · simp only [dg, Matrix.diagonal_apply]
      split_ifs with h
      · exact (hf i).le
      · simp
    · simp only [dg, Matrix.det_diagonal, norm_prod]
      exact Finset.prod_eq_one fun i _ => hf i
  refine ⟨1, da a₀, ⟨key _ fun i => ?_, key (fun i => (if i.val = 0 then a₀ else 1)⁻¹) fun i => ?_⟩, ?_⟩
  · split_ifs <;> simp [ha]
  · rw [Units.val_inv_eq_inv_val, norm_inv]; split_ifs <;> simp [ha]
  · apply Units.ext
    rw [Units.val_mul, scalarMatrix_val_eq_smul, Units.val_one, one_smul, one_mul]

theorem norm_eq_one_of_mem_centerMulCompact (hn : 2 ≤ n) (δ : Fin n → x.Kˣ) (u : UnitriangularSubgroup₄ x n) (a₀ : x.Kˣ)
    (h : cj (dg δ) u * da a₀ ∈ CenterMulIntegralPoints x n) : ‖(a₀ : x.K)‖ = 1 := by
  obtain ⟨z, k, hk, hzk⟩ := h
  have hv : (cj (dg δ) u * da a₀).val = (z : x.K) • k.val := by
    rw [hzk, Units.val_mul, scalarMatrix_val_eq_smul, Matrix.smul_mul, Matrix.one_mul]
  have hd : ∀ i, (cj (dg δ) u * da a₀).val i i = ((if i.val = 0 then a₀ else 1 : x.Kˣ) : x.K) := by
    intro i
    simp only [unipotentConj_apply, da, dg, Units.val_mul, Units.inv_mk, Matrix.mul_diagonal, Matrix.diagonal_mul, u.2.2 i]
    rw [mul_one, Units.inv_mul, one_mul]
  have hb : ∀ i : Fin n, ‖((if i.val = 0 then a₀ else 1 : x.Kˣ) : x.K)‖ ≤ ‖(z : x.K)‖ := by
    intro i
    rw [← hd i, hv, Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hk.1.1 i i)
  have h0 : ‖(a₀ : x.K)‖ ≤ ‖(z : x.K)‖ := by simpa using hb ⟨0, by omega⟩
  have h1 : 1 ≤ ‖(z : x.K)‖ := by simpa using hb ⟨1, by omega⟩
  have hdet : ‖(a₀ : x.K)‖ = ‖(z : x.K)‖ ^ n := by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) x.K => ‖M.det‖) hv
    simp only [Units.val_mul, Matrix.det_mul, det_unipotentConj, det_da_eq (show 1 ≤ n by omega), one_mul, Matrix.det_smul,
      Fintype.card_fin, norm_mul, norm_pow, hk.1.2, mul_one] at this
    exact this
  rcases h1.lt_or_eq with h2 | h2
  · have : ‖(z : x.K)‖ ^ 1 < ‖(z : x.K)‖ ^ n := pow_lt_pow_right₀ h2 (by omega)
    rw [pow_one] at this
    linarith
  · rw [hdet, ← h2, one_pow]

theorem kill (L : Lam x n) (hn : 2 ≤ n) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (ψ : AddChar x.K Circle)
    (hψ : PsiUnr ψ) (δ : Fin n → x.Kˣ)
    (hq : ∀ (i : Fin n) (hi : i.val + 1 < n), ‖((δ i : x.K) / (δ ⟨i.val + 1, hi⟩ : x.K))‖ = (x.q : ℝ) ^ e)
    (a : L.V) (P : Module.Dual ℂ L.V)
    (hev : ∀ u : UnitriangularSubgroup₄ x n, u ∈ U0 (dg δ) → L.ρ (cj (dg δ) u) a = psH ψ u • a)
    (hP : ∀ u : UnitriangularSubgroup₄ x n, u ∈ U0 (dg δ) → ∀ v, P (L.ρ (cj (dg δ) u) v) = psH ψ u * P v)
    (a₀ : x.Kˣ) (ha : ‖(a₀ : x.K)‖ = 1) (hne : ¬ ‖(a₀ : x.K) - 1‖ ≤ ‖(ϖ : x.K) ^ e‖) :
    P (L.ρ (da a₀) a) = 0 := by
  obtain ⟨b, hb, hb1⟩ := hψ.2
  have hpe : 0 < ‖(ϖ : x.K) ^ e‖ := norm_pos_iff.2 (pow_ne_zero _ ϖ.ne_zero)
  have hlt := not_le.1 hne
  have hy0 : (a₀ : x.K) - 1 ≠ 0 := fun h => by rw [h, norm_zero] at hlt; linarith
  have hq1 : (1 : ℝ) < x.q := ArtinGaloisProofs.TorusConjugationUnipotent.one_lt_q
  have h1 : ‖(ϖ : x.K) ^ e / ((a₀ : x.K) - 1)‖ ≤ (x.q : ℝ)⁻¹ := by
    rw [← ArtinGaloisProofs.TorusConjugationUnipotent.norm_unif' hϖ]
    refine norm_le_unif hϖ ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 hy0)]; exact hlt
  rw [norm_div, norm_pow, ArtinGaloisProofs.TorusConjugationUnipotent.norm_unif' hϖ, div_le_iff₀ (norm_pos_iff.2 hy0), inv_pow] at h1
  have h2 : (x.q : ℝ) ≤ (x.q : ℝ) ^ e * ‖(a₀ : x.K) - 1‖ := by
    have hqp : (0 : ℝ) < (x.q : ℝ) ^ e := by positivity
    calc (x.q : ℝ) = (x.q : ℝ) * (x.q : ℝ) ^ e * ((x.q : ℝ) ^ e)⁻¹ := by field_simp
      _ ≤ (x.q : ℝ) * (x.q : ℝ) ^ e * ((x.q : ℝ)⁻¹ * ‖(a₀ : x.K) - 1‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  let w : x.K := (a₀ : x.K)⁻¹ - 1
  have hw : ‖w‖ = ‖(a₀ : x.K) - 1‖ := by
    have : w = -(((a₀ : x.K) - 1) * (a₀ : x.K)⁻¹) := by simp only [w]; field_simp; ring
    rw [this, norm_neg, norm_mul, norm_inv, ha, inv_one, mul_one]
  have hw0 : w ≠ 0 := fun h => hy0 (norm_eq_zero.1 (by rw [← hw, h, norm_zero]))
  let c : x.K := b / w
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨0 + 1, by omega⟩
  have hij : i0 < i1 := Fin.lt_def.2 (by simp [i0, i1])
  have hd : ‖(δ i1 : x.K) / (δ i0 : x.K)‖ = ((x.q : ℝ) ^ e)⁻¹ := by
    rw [← hq i0 (by simp [i0]; omega), ← norm_inv, inv_div]
  have hc : ‖c * ((δ i1 : x.K) / (δ i0 : x.K))‖ ≤ 1 := by
    rw [norm_mul, hd, mul_inv_le_iff₀ (by positivity), one_mul, norm_div, hw, div_le_iff₀ (norm_pos_iff.2 hy0)]
    exact hb.trans h2
  have hc' : ‖(a₀ : x.K)⁻¹ * c * ((δ i1 : x.K) / (δ i0 : x.K))‖ ≤ 1 := by
    rw [mul_assoc, norm_mul, norm_inv, ha, inv_one, one_mul]; exact hc
  have hu := transvection_mem_of_norm_le δ i0 i1 hij c hc
  have hu' := transvection_mem_of_norm_le δ i0 i1 hij _ hc'
  have hcomm : cj (dg δ) (tv i0 i1 hij c) * da a₀ = da a₀ * cj (dg δ) (tv i0 i1 hij ((a₀ : x.K)⁻¹ * c)) := by
    have e1 : (tv i0 i1 hij c).1 * da a₀ = da a₀ * (tv i0 i1 hij ((a₀ : x.K)⁻¹ * c)).1 := by
      rw [da, transvection_mul_diagonal_eq]
      simp [i0, i1]
    have e2 : (dg δ) * da a₀ = da a₀ * dg δ := diagonalUnits_comm _ _
    have e3 : (dg δ)⁻¹ * da a₀ = da a₀ * (dg δ)⁻¹ := (Commute.inv_left e2).eq
    rw [unipotentConj_apply, unipotentConj_apply]
    calc (dg δ)⁻¹ * (tv i0 i1 hij c).1 * dg δ * da a₀
        = (dg δ)⁻¹ * ((tv i0 i1 hij c).1 * da a₀) * dg δ := by rw [mul_assoc _ (dg δ), e2]; group
      _ = ((dg δ)⁻¹ * da a₀) * (tv i0 i1 hij ((a₀ : x.K)⁻¹ * c)).1 * dg δ := by rw [e1]; group
      _ = _ := by rw [e3]; group
  have hz := da_mem_ZK_of_norm_eq_one (n := n) a₀ ha
  have h3 := hP _ hu (L.ρ (da a₀) a)
  rw [← rho_mul L (mem_centreCompact_of_mem_integralGL hu) hz, hcomm, rho_mul L hz (mem_centreCompact_of_mem_integralGL hu'), hev _ hu', map_smul, map_smul, smul_eq_mul] at h3
  have hps : ∀ c : x.K, psH ψ (tv i0 i1 hij c) = (ψ c : ℂ) := fun c => by
    show superdiagonalCharacter ψ _ = _
    rw [unipotentChar_eq_apply_superdiagSum, superdiagSum_transvection i0 i1 hij (by simp [i0, i1]) c]
  have hsum : (a₀ : x.K)⁻¹ * c = b + c := by
    have : b = c * w := by simp only [c]; field_simp
    rw [this]; simp only [w]; ring
  rw [hps, hps, hsum, AddChar.map_add_eq_mul, Circle.coe_mul] at h3
  by_contra h0
  have h4 := mul_right_cancel₀ h0 h3
  have h5 : (ψ b : ℂ) = 1 := by
    refine mul_right_cancel₀ (Circle.coe_ne_zero (ψ c)) ?_
    rw [h4, one_mul]
  exact hb1 (Circle.coe_injective (by rw [h5, Circle.coe_one]))

end ArtinGaloisProofs.WhittakerFunctionalSupport

namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.a5_e1b ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup ArtinGaloisProofs.WhittakerFunctionalSupport

theorem explicitWhittakerOfMackey_holds : ArtinGalois.EllipticWhittakerLocal.ExplicitWhittakerOfMackey := by
  unfold ArtinGalois.EllipticWhittakerLocal.ExplicitWhittakerOfMackey
  intro hDa x D n e ϖ ψ₀ β L σ T hn he hϖ hψ₀ hβ hL hψ hTi hTr hT
  obtain ⟨δ, a, ha, hq, hev⟩ := hDa x D n e ϖ ψ₀ β L (by omega) he hϖ hψ₀ hβ hL hψ
  have hev' : ∀ u : UnitriangularSubgroup₄ x n, u ∈ U0 (dg δ) → L.ρ (cj (dg δ) u) a = psH D.ψ u • a := by
    intro u hu
    have hval : (cj (dg δ) u).val =
        Matrix.diagonal (fun i => ((δ i)⁻¹ : x.K)) * u.1.val * Matrix.diagonal (fun i => (δ i : x.K)) := by
      simp [unipotentConj_apply, dg, Units.inv_mk]
    exact hev u.1 u.2 (fun i j => by rw [← hval]; exact norm_le_of_mem_maximalCompact₂ (g := cj (dg δ) u) hu i j) _ hval
  obtain ⟨P, hPa, hP⟩ := exists_P L hϖ he hL D.ψ (dg δ) ha hev'
  have hmem : ∀ b, T b ∈ cIndSet L := fun b => hTr ▸ Set.mem_range_self b
  obtain ⟨Λ, hΛ, hval, hsup⟩ := exists_whittakerFunctional_with_support L (by omega) σ T hmem hT D.ψ (dg δ) P hP
  have hf : (fun y => CosetSupportedFunction L a (y * dg δ)) ∈ Set.range T := by
    rw [hTr]; exact translate_mem L _ (Fa_mem_cIndSet L a) (dg δ)
  obtain ⟨v, hv⟩ := hf
  have hsupp : ∀ h, T v h ≠ 0 → ∃ k ∈ CenterMulIntegralPoints x n, h = k * (dg δ)⁻¹ := by
    intro h hh
    rw [hv] at hh
    by_cases hz : h * dg δ ∈ CenterMulIntegralPoints x n
    · exact ⟨h * dg δ, hz, by group⟩
    · exact absurd (by simp only [CosetSupportedFunction, if_neg hz]) hh
  have hvt : T v (dg δ)⁻¹ = a := by
    rw [hv]
    simp only [CosetSupportedFunction, inv_mul_cancel]
    have h1 : (1 : x.G n) ∈ CenterMulIntegralPoints x n := one_mem (ZKs x n)
    rw [if_pos h1, L.one]; rfl
  have hshift : ∀ w g, Λ (σ.π g w) ≠ 0 → ∃ u : x.G n, IsUpperUnitriangularLocal u ∧ T w ((dg δ)⁻¹ * u * g) ≠ 0 := by
    intro w g hw
    obtain ⟨u, hu, hne⟩ := hsup _ hw
    exact ⟨u, hu, by rwa [hT] at hne⟩
  refine ⟨dg δ, Λ, v, ⟨δ, rfl, hq⟩, hΛ, ?_, hsupp, fun X g hX hg => ?_, hshift, fun a₁ => ?_⟩
  · rw [hval v hsupp, hvt, hPa]
  · apply hTi
    funext h
    rw [hT, hv]
    have hk : InCongruenceSubgroup₂ ϖ e (toInt X hX) ((dg δ)⁻¹ * g * dg δ) := by
      show ((dg δ)⁻¹ * g * dg δ : x.G n).val = _
      rw [Units.val_mul, Units.val_mul, hg, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc,
        Units.inv_mul, mul_one]
      rfl
    have hkz : (dg δ)⁻¹ * g * dg δ ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm hϖ (by omega) hk
    have e1 : h * g * dg δ = h * dg δ * ((dg δ)⁻¹ * g * dg δ) := by group
    show CosetSupportedFunction L a (h * g * dg δ) = CosetSupportedFunction L a (h * dg δ)
    rw [e1]
    unfold CosetSupportedFunction
    by_cases hz : h * dg δ ∈ CenterMulIntegralPoints x n
    · rw [if_pos (centreCompact_mul_mem hz hkz), if_pos hz, rho_mul L hz hkz, rho_deep L hϖ he hL hk]
    · rw [if_neg hz, if_neg]
      intro h2
      have h3 := centreCompact_mul_mem h2 (centreCompact_inv_mem hkz)
      rw [mul_inv_cancel_right] at h3
      exact hz h3
  · have hne : a₁.val 0 0 ≠ 0 := by
      intro h
      have := (Matrix.isUnit_iff_isUnit_det _).1 a₁.isUnit
      rw [Matrix.det_fin_one, h] at this
      exact not_isUnit_zero this
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : x.Kˣ, (a₀ : x.K) = a₁.val 0 0 := ⟨Units.mk0 _ hne, rfl⟩
    have hev1 : LocalCorrespondence.ev (fun g => Λ (σ.π g v)) (upperLeftBlockEmbed n a₁.val) = Λ (σ.π (da a₀) v) := by
      rw [upperLeftBlockEmbed_eq_cornerDiagonal hn a₁ a₀ ha₀]
      unfold LocalCorrespondence.ev
      rw [dif_pos (by rw [det_da_eq (by omega)]; exact a₀.ne_zero)]
      congr 3
      exact Units.ext rfl
    have e2 : (da a₀ : x.G n) * dg δ = dg δ * da a₀ := diagonalUnits_comm _ _
    have hWz : (da a₀ : x.G n) ∈ CenterMulIntegralPoints x n → Λ (σ.π (da a₀) v) = P (L.ρ (da a₀) a) := by
      intro hz
      rw [hval _ ?_, hT, hv]
      · show P (CosetSupportedFunction L a ((dg δ)⁻¹ * da a₀ * dg δ)) = _
        rw [mul_assoc, e2, inv_mul_cancel_left]
        simp only [CosetSupportedFunction, if_pos hz]
      · intro y hy
        rw [hT] at hy
        obtain ⟨k, hk, hk'⟩ := hsupp _ hy
        refine ⟨k * (da a₀)⁻¹, centreCompact_mul_mem hk (centreCompact_inv_mem hz), ?_⟩
        have e3 : (dg δ)⁻¹ * (da a₀)⁻¹ = (da a₀ : x.G n)⁻¹ * (dg δ)⁻¹ := by
          rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, e2]
        rw [mul_assoc k, ← e3, ← mul_assoc, ← hk', mul_inv_cancel_right]
    rw [hev1, ← ha₀]
    by_cases hdeep : ‖(a₀ : x.K) - 1‖ ≤ ‖(ϖ : x.K) ^ e‖
    · rw [if_pos hdeep]
      let X : Matrix (Fin n) (Fin n) x.K :=
        Matrix.diagonal fun i => if i.val = 0 then ((a₀ : x.K) - 1) / (ϖ : x.K) ^ e else 0
      have hX : ∀ i j, ‖X i j‖ ≤ 1 := by
        intro i j
        simp only [X, Matrix.diagonal_apply]
        split_ifs
        · rw [norm_div, div_le_one (norm_pos_iff.2 (pow_ne_zero _ ϖ.ne_zero))]; exact hdeep
        · simp
        · simp
      have hk : InCongruenceSubgroup₂ ϖ e (toInt X hX) (da a₀ : x.G n) := by
        show (da a₀ : x.G n).val = 1 + ((ϖ : x.K) ^ e) • X
        simp only [da, dg, X]
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
        congr 1
        funext i
        have := pow_ne_zero e ϖ.ne_zero
        simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs
        · rw [mul_div_cancel₀ _ this]; ring
        · simp
      rw [hWz (mem_ZK_of_inKm hϖ (by omega) hk), rho_deep L hϖ he hL hk, hPa]
    · rw [if_neg hdeep]
      by_cases hunit : ‖(a₀ : x.K)‖ = 1
      · rw [hWz (da_mem_ZK_of_norm_eq_one a₀ hunit)]
        exact kill L hn hϖ D.ψ hψ δ hq a P hev' hP a₀ hunit hdeep
      · by_contra h0
        obtain ⟨u, hu, hne'⟩ := hshift v (da a₀) h0
        obtain ⟨k, hk, hk'⟩ := hsupp _ hne'
        refine hunit (norm_eq_one_of_mem_centerMulCompact hn δ ⟨u, hu⟩ a₀ ?_)
        have : cj (dg δ) ⟨u, hu⟩ * da a₀ = k := by
          rw [unipotentConj_apply, mul_assoc, ← e2, ← mul_assoc, hk', inv_mul_cancel_right]
        rw [this]; exact hk

end ArtinGalois.EllipticWhittakerLocal
