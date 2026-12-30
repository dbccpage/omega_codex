import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitSums.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.FourierExpansion

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.D
noncomputable section
variable {p : ℕ} [Fact p.Prime] {e : ℚ_[p] → ℂ_[p]}

theorem level_comp_smul {ι : Type} (f : LocallyConstant (Lat p ι) ℂ_[p]) (N : ℕ) (hf : Lev p f N)
    (c : ℤ_[p]) : Lev p (fun x => f (c • x)) N := by
  intro x y hxy
  apply hf
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_sub, norm_mul]
  calc ‖c‖ * ‖x i - y i‖ ≤ 1 * ‖x i - y i‖ :=
        mul_le_mul_of_nonneg_right (PadicInt.norm_le_one c) (norm_nonneg _)
    _ ≤ InvPrimePow₂ p N := by rw [one_mul]; exact hxy i

theorem norm_div_pow_le_one_of_toZModPow_eq_zero (N : ℕ) (Z : ℤ_[p]) (hZ : PadicInt.toZModPow N Z = 0) :
    ‖(Z : ℚ_[p]) / (p : ℚ_[p]) ^ N‖ ≤ 1 := by
  have h1 : ‖Z‖ ≤ InvPrimePow₂ p N := by
    have := (d_norm_sub_le_iff Z 0 N).2 (by rw [hZ, map_zero])
    rwa [sub_zero] at this
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_div, Padic.norm_p_pow, PadicInt.padic_norm_e_of_padicInt,
    div_le_one (zpow_pos hpR _)]
  exact h1

theorem toZModPow_natCast_val₂ (N : ℕ) (a : ZMod (p ^ N)) :
    PadicInt.toZModPow N (((a.val : ℕ) : ℤ_[p])) = a := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem inner_fourier_sum_eq (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ)
    (f : LocallyConstant (Lat p ι) ℂ_[p]) (hf : Lev p f N)
    (c w : ℤ_[p]) (hcw : c * w = 1) (δ : ι → ZMod (p ^ N)) :
    ∑ y : ι → ZMod (p ^ N), f (c • (fun i => (((y i).val : ℕ) : ℤ_[p]))) *
        e (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ N) =
      ∑ y : ι → ZMod (p ^ N), f (fun i => (((y i).val : ℕ) : ℤ_[p])) *
        e ((w : ℚ_[p]) * (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p]))) /
          (p : ℚ_[p]) ^ N) := by
  set wb : ZMod (p ^ N) := PadicInt.toZModPow N w with hwb
  set cb : ZMod (p ^ N) := PadicInt.toZModPow N c with hcb
  have hcwb : cb * wb = 1 := by rw [hcb, hwb, ← map_mul, hcw, map_one]
  have hwcb : wb * cb = 1 := by rw [mul_comm]; exact hcwb
  let E : (ι → ZMod (p ^ N)) ≃ (ι → ZMod (p ^ N)) :=
    { toFun := fun y i => cb * y i, invFun := fun y i => wb * y i,
      left_inv := fun y => by funext i; simp only [← mul_assoc, hwcb, one_mul],
      right_inv := fun y => by funext i; simp only [← mul_assoc, hcwb, one_mul] }
  refine Fintype.sum_equiv E _ _ (fun y => ?_)
  have hE : ∀ i, (E y) i = cb * y i := fun i => rfl
  congr 1
  · apply hf
    intro i
    rw [d_norm_sub_le_iff]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, toZModPow_natCast_val₂, hE, ← hcb]
  · set Z : ℤ_[p] := ∑ i, (((δ i).val : ℕ) : ℤ_[p]) *
      ((((y i).val : ℕ) : ℤ_[p]) - w * ((((E y) i).val : ℕ) : ℤ_[p])) with hZ
    have hZ0 : PadicInt.toZModPow N Z = 0 := by
      rw [hZ, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      simp only [map_mul, map_sub, toZModPow_natCast_val₂, hE, ← hwb]
      rw [← mul_assoc, hwcb, one_mul, sub_self, mul_zero]
    have key : (w : ℚ_[p]) * (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((((E y) i).val : ℕ) : ℚ_[p]))) /
          (p : ℚ_[p]) ^ N =
        -(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ N +
          (Z : ℚ_[p]) / (p : ℚ_[p]) ^ N := by
      rw [← add_div]
      congr 1
      have hZc : (Z : ℚ_[p]) = ∑ i, (((δ i).val : ℕ) : ℚ_[p]) *
          ((((y i).val : ℕ) : ℚ_[p]) - (w : ℚ_[p]) * ((((E y) i).val : ℕ) : ℚ_[p])) := by
        show (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) Z = _
        rw [hZ, map_sum]
        simp only [map_mul, map_sub, map_natCast]
        rfl
      rw [hZc]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_neg]
      have : ∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((w : ℚ_[p]) * ((((E y) i).val : ℕ) : ℚ_[p])) =
          ∑ i, (w : ℚ_[p]) * ((((δ i).val : ℕ) : ℚ_[p]) * ((((E y) i).val : ℕ) : ℚ_[p])) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]
      ring
    rw [key, he.1, (he.2 _).2 (norm_div_pow_le_one_of_toZModPow_eq_zero N Z hZ0), mul_one]

theorem fourier_mass_comp_smul_eq_sum_character (he : IsAddCharWithIntegerKernel p e) {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Dist p (Lat p ι))
    (hμ : AbsoluteGrothendieck.ScaledProcyclicMoments.HasPadicIntFourier p μ) (N : ℕ) (f : LocallyConstant (Lat p ι) ℂ_[p]) (hf : Lev p f N)
    (hq : ∀ x, ∃ q : ℚ_[p], f x = algebraMap ℚ_[p] ℂ_[p] q) :
    ∃ (T : Type) (s : Finset T) (z : T → ℚ_[p]) (n : T → ℤ), ∀ c w : ℤ_[p], c * w = 1 →
      ∀ g : LocallyConstant (Lat p ι) ℂ_[p], (∀ x, g x = f (c • x)) →
        μ g = ∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) *
          e ((w : ℚ_[p]) * (n t : ℚ_[p]) / (p : ℚ_[p]) ^ N) := by
  classical
  let χ : (ι → ZMod (p ^ N)) → LocallyConstant (Lat p ι) ℂ_[p] := fun δ =>
    Classical.choose (existsLevelCharacters_holds (p := p) e he ι N δ)
  have hχ : ∀ δ, (∀ x, χ δ x =
      e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ N)) ∧
      χ δ 0 = 1 ∧ ∀ x y, χ δ (x + y) = χ δ x * χ δ y :=
    fun δ => Classical.choose_spec (existsLevelCharacters_holds (p := p) e he ι N δ)
  let zz : (ι → ZMod (p ^ N)) → ℤ_[p] := fun δ => Classical.choose (hμ (χ δ) (hχ δ).2.1 (hχ δ).2.2)
  have hzz : ∀ δ, μ (χ δ) = algebraMap ℚ_[p] ℂ_[p] (zz δ : ℚ_[p]) :=
    fun δ => Classical.choose_spec (hμ (χ δ) (hχ δ).2.1 (hχ δ).2.2)
  let fq : (ι → ZMod (p ^ N)) → ℚ_[p] := fun y => Classical.choose (hq (fun i => (((y i).val : ℕ) : ℤ_[p])))
  have hfq : ∀ y, f (fun i => (((y i).val : ℕ) : ℤ_[p])) = algebraMap ℚ_[p] ℂ_[p] (fq y) :=
    fun y => Classical.choose_spec (hq (fun i => (((y i).val : ℕ) : ℤ_[p])))
  refine ⟨(ι → ZMod (p ^ N)) × (ι → ZMod (p ^ N)), Finset.univ,
    fun t => ((p : ℚ_[p]) ^ (Fintype.card ι * N))⁻¹ * fq t.2 * (zz t.1 : ℚ_[p]),
    fun t => -(∑ i, (((t.1 i).val : ℕ) : ℤ) * (((t.2 i).val : ℕ) : ℤ)), ?_⟩
  intro c w hcw g hg
  have hgl : Lev p g N := by
    have := level_comp_smul f N hf c
    intro x y hxy
    rw [hg x, hg y]
    exact this x y hxy
  rw [levelFourierExpansion_holds (p := p) e he ι μ N g hgl χ (fun δ x => (hχ δ).1 x)]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro δ _
  have hin := inner_fourier_sum_eq he N f hf c w hcw δ
  have hgv : ∀ y : ι → ZMod (p ^ N), g (fun i => (((y i).val : ℕ) : ℤ_[p])) =
      f (c • fun i => (((y i).val : ℕ) : ℤ_[p])) := fun y => hg _
  simp only [hgv]
  rw [hin]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [hfq y, hzz δ, map_mul, map_mul, map_inv₀, map_pow, map_natCast]
  have harg : (w : ℚ_[p]) * (((-(∑ i, (((δ i).val : ℕ) : ℤ) * (((y i).val : ℕ) : ℤ)) : ℤ)) : ℚ_[p]) =
      (w : ℚ_[p]) * (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p]))) := by
    push_cast; ring
  rw [harg]
  ring

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
