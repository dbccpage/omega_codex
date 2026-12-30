import Gln.Functoriality.SmallRank.PadicGroups.GindikinKarpelevich.SphericalIntertwining
import Gln.Functoriality.SmallRank.PadicGroups.GindikinKarpelevich.CasselmanShalikaAverage
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {χ : ZZ 𝔉}
theorem laurent_yS (h1 : ∀ j, ‖χ j‖ = 1) (du : Bool) (w : Ov v) (i : Fin n) :
    LocalFactorsTheory.Laurent (residueCardAbove v) fun z => yS 𝔉 du χ z w i := by
  have hq := one_lt_placeResidueCard v
  have q0 : (residueCardAbove v : ℂ) ≠ 0 := by exact_mod_cast (residueCardAbove_pos₂ v).ne'
  cases du
  · have : (fun z => yS 𝔉 false χ z w i) = fun z => χ ⟨w, (𝔉 w).β.blk i⟩ * (LocalFactorsTheory.powerPoint (residueCardAbove v) z ⟨w, (𝔉 w).β.blk i⟩)⁻¹ :=
      funext fun z => by simp [yS, yV, Fam.y, zc, qv_placeOver_eq_qE, LocalFactorsTheory.powerPoint, Complex.cpow_neg]
    rw [this]; exact (LocalFactorsTheory.Laurent.const _).mul (LocalFactorsTheory.Laurent.inv_var hq _)
  · have : (fun z => yS 𝔉 true χ z w i) = fun z => (χ ⟨cO w, (𝔉 (cO w)).β.blk i⟩)⁻¹ *
        MvPolynomial.eval (LocalFactorsTheory.powerPoint (residueCardAbove v) z) (MvPolynomial.X ⟨cO w, (𝔉 (cO w)).β.blk i⟩) :=
      funext fun z => by simp [yS, yD, yV, Fam.y, zc, residueCard_conjPlace₅, qv_placeOver_eq_qE, LocalFactorsTheory.powerPoint, Complex.cpow_neg, mul_comm]
    rw [this]; exact (LocalFactorsTheory.Laurent.const _).mul (LocalFactorsTheory.Laurent.poly _)
theorem norm_yS_le_rpow (h1 : ∀ j, ‖χ j‖ = 1) (du : Bool) {B : ℝ} {z₀ : ZZ 𝔉} (hz : ∀ j, |(z₀ j).re| ≤ B) (s : ℂ)
    (w : Ov v) (i : Fin n) : ‖yS 𝔉 du χ (fun j => z₀ j + s) w i‖ ≤ residueCardAbove v ^ (B - dualSignReal du * s.re) := by
  have hq := one_lt_placeResidueCard v
  cases du
  · rw [show yS 𝔉 false χ (fun j => z₀ j + s) w i = yV 𝔉 χ (fun j => z₀ j + s) w i from rfl, norm_satakeParameter h1]
    refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
    have := abs_le.1 (hz ⟨w, (𝔉 w).β.blk i⟩)
    simp [dualSignReal]; linarith
  · rw [show yS 𝔉 true χ (fun j => z₀ j + s) w i = (yV 𝔉 χ (fun j => z₀ j + s) (cO w) i)⁻¹ from rfl, norm_inv,
      norm_satakeParameter h1, ← Real.rpow_neg (residueCardAbove_pos₂ v).le, neg_neg]
    refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
    have := abs_le.1 (hz ⟨cO w, (𝔉 (cO w)).β.blk i⟩)
    simp [dualSignReal]; linarith
theorem norm_yS_mul_yS_lt_one (h1 : ∀ j, ‖χ j‖ = 1) (du : Bool) {B : ℝ} {z₀ : ZZ 𝔉} (hz : ∀ j, |(z₀ j).re| ≤ B) {s : ℂ}
    (hs : B < dualSignReal du * s.re) (w w' : Ov v) (i j : Fin n) :
    ‖yS 𝔉 du χ (fun j => z₀ j + s) w i * yS 𝔉 du χ (fun j => z₀ j + s) w' j‖ < 1 := by
  rw [norm_mul]
  have p := Real.rpow_pos_of_pos (residueCardAbove_pos₂ v) (B - dualSignReal du * s.re)
  calc _ ≤ residueCardAbove v ^ (B - dualSignReal du * s.re) * residueCardAbove v ^ (B - dualSignReal du * s.re) :=
        mul_le_mul (norm_yS_le_rpow h1 du hz s w i) (norm_yS_le_rpow h1 du hz s w' j) (norm_nonneg _) p.le
    _ = residueCardAbove v ^ ((B - dualSignReal du * s.re) + (B - dualSignReal du * s.re)) := (Real.rpow_add (residueCardAbove_pos₂ v) _ _).symm
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_placeResidueCard v) (by linarith)
theorem one_sub_ne' {x : ℂ} (h : ‖x‖ < 1) : 1 - x ≠ 0 := fun e => by
  have : x = 1 := (sub_eq_zero.1 e).symm
  rw [this, norm_one] at h; exact lt_irrefl _ h
end UnitaryLift.SphericalIntertwiner
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {χ : ZZ 𝔉}
theorem signedSatakeParameter_ne_zero (h1 : ∀ j, ‖χ j‖ = 1) (du : Bool) (z : ZZ 𝔉) (w : Ov v) (i : Fin n) : yS 𝔉 du χ z w i ≠ 0 := by
  cases du
  · exact satakeParameter_ne_zero₂ h1 z w i
  · exact inv_ne_zero (satakeParameter_ne_zero₂ h1 z _ i)
theorem exists_bd (z₀ : ZZ 𝔉) : ∃ B : ℝ, ∀ j, |(z₀ j).re| ≤ B :=
  ⟨∑ j, |(z₀ j).re|, fun j => Finset.single_le_sum (f := fun j => |(z₀ j).re|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ j)⟩
theorem far (du : Bool) (B : ℝ) : B < dualSignReal du * (((dualSignReal du * (B + 1) : ℝ)) : ℂ).re := by
  rw [Complex.ofReal_re, ← mul_assoc, dualSignReal_mul_self, one_mul]; linarith
theorem stMsph (h : IsUnramifiedAdditiveDatum ψ) (hFl : StFlat ψ 𝔉) (hC : CasselmanShalikaFamilies ψ 𝔉) (hS : StSec ψ 𝔉) (hR : StRat ψ 𝔉) : SphericalIntertwiningFactor ψ 𝔉 := by
  intro ho hU χ hχ h1 du
  obtain ⟨⟨Λ, hΛ⟩, hF⟩ := hFl
  have hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ := fun du => ⟨hF Λ hΛ du, hS Λ (hF Λ hΛ) du⟩
  obtain ⟨d⟩ := dat_exists h ho hU hχ h1 hΛ hA hR hC du
  by_cases hs : Split v
  swap
  · obtain ⟨mn, md, hmn, hmd, h0, hn, H⟩ := core h h1 d
    exact ⟨mn, md, hmn, hmd, h0, hn, fun hs' => absurd hs' hs, H⟩
  have eA : ∀ z, invAsaiLValueAtOne (yS 𝔉 du χ z) = ∏ i, ∏ j,
      (1 - yS 𝔉 du χ z (chosenPlaceAbove₂ v) i * yS 𝔉 du χ z (cO (chosenPlaceAbove₂ v)) j * (residueCardAbove v : ℂ)⁻¹) := fun z => by
    simp only [invAsaiLValueAtOne, if_pos hs, div_eq_mul_inv]
  have q1 : ∀ x : ℂ, ‖x‖ < 1 → ‖x * (residueCardAbove v : ℂ)⁻¹‖ < 1 := fun x hx => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (residueCardAbove_pos₂ v).le]
    have := one_lt_placeResidueCard v
    calc ‖x‖ * (residueCardAbove v)⁻¹ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ this.le) (norm_nonneg _)
      _ < 1 := by simpa using hx
  refine ⟨fun z => invAsaiLValueAtOne (yS 𝔉 du χ z), fun z => ∏ i, ∏ j,
      (1 - yS 𝔉 du χ z (chosenPlaceAbove₂ v) i * yS 𝔉 du χ z (cO (chosenPlaceAbove₂ v)) j), ?_, ?_, ?_, ?_, fun _ z => ⟨rfl, rfl⟩, fun B => ?_⟩
  · simp only [eA]
    exact LC.laurent_finset_prod₂ _ fun i _ => LC.laurent_finset_prod₂ _ fun j _ => SymplecticTransfer.LocalZetaIntegrals.lsub (LocalFactorsTheory.Laurent.const 1)
      (((laurent_yS h1 du _ i).mul (laurent_yS h1 du _ j)).mul (LocalFactorsTheory.Laurent.const _))
  · exact LC.laurent_finset_prod₂ _ fun i _ => LC.laurent_finset_prod₂ _ fun j _ => SymplecticTransfer.LocalZetaIntegrals.lsub (LocalFactorsTheory.Laurent.const 1)
      ((laurent_yS h1 du _ i).mul (laurent_yS h1 du _ j))
  · intro e
    have := congrFun e (fun j => (0 : ZZ 𝔉) j + ((dualSignReal du * (0 + 1) : ℝ) : ℂ))
    rw [Pi.zero_apply, eA] at this
    refine Finset.prod_ne_zero_iff.2 (fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => one_sub_ne' (q1 _
      (norm_yS_mul_yS_lt_one h1 du (B := 0) (fun j => by simp) (far du 0) _ _ i j))) this
  · intro z₀
    obtain ⟨B, hB⟩ := exists_bd z₀
    exact ⟨_, Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
      one_sub_ne' (norm_yS_mul_yS_lt_one h1 du hB (far du B) _ _ i j)⟩
  · obtain ⟨X, hX⟩ := int_dat h d B
    refine ⟨max B X, fun z₀ hz s hs' W f f' hW hf hf' x a => ?_⟩
    obtain rfl := isTensorCasselmanShalika_unique hW (d.casselmanShalikaValue₂ _)
    obtain rfl := d.uniq _ f hf
    have hi := hX z₀ hz s ((le_max_right _ _).trans_lt hs')
    exact ⟨hi x a, split_gindikinKarpelevich h ho hs (signedSatakeParameter_ne_zero h1 du _) (fun i j => norm_yS_mul_yS_lt_one h1 du hz
      ((le_max_left _ _).trans_lt hs') _ _ i j) (d.casselmanShalikaValue₂ _) (d.sph _) hf' hi x a⟩
end UnitaryLift.SphericalIntertwiner
namespace UnitaryLift
theorem tMsph : FlatFamiliesAll → CasselmanShalikaFamiliesAll → SectionPropertiesAll → IntertwiningRationalityAll → SphericalIntertwiningFactorAll := fun hF hC hS hR E _ _ _ n v ψ hn hok 𝔉 𝒲 =>
  SphericalIntertwiner.stMsph hok (hF E n v ψ hn hok 𝔉 𝒲) (hC E n v ψ hn hok 𝔉 𝒲) (hS E n v ψ hn hok 𝔉 𝒲) (hR E n v ψ hn hok 𝔉 𝒲)
end UnitaryLift
end
end
