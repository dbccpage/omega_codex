import Gln.Functoriality.SmallRank.PadicGroups.GindikinKarpelevich.PermutingSatakeParameters
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.WhittakerGrowthRationality
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.PolynomialFamilies
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalIntertwiner
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {χ : ZZ 𝔉} {du : Bool}
theorem re_boolSignComplex_mul (du : Bool) (s : ℂ) : (boolSignComplex du * s).re = dualSignReal du * s.re := by cases du <;> simp [boolSignComplex, dualSignReal]
theorem boolSignComplex_mul_self (du : Bool) : boolSignComplex du * boolSignComplex du = 1 := by cases du <;> simp [boolSignComplex]
theorem sphericalSection_add_const (h : IsUnramifiedAdditiveDatum ψ) (d : Dat ψ 𝔉 χ du) (z : ZZ 𝔉) (s : ℂ) (x a) :
    d.fo (fun j => z j + s) x a = (abA a : ℂ) ^ (boolSignComplex du * s) * ((LocalSiegelHeight x : ℂ) ^ (boolSignComplex du * s) * d.fo z x a) :=
  sph_shift h (d.sph z) (d.sph _) (d.line z s) x a
theorem int_tw (h : IsUnramifiedAdditiveDatum ψ) (d : Dat ψ 𝔉 χ du) (B : ℝ) : ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ t : ℂ,
    X < t.re → ∀ x a, Integrable (fun b => (LocalSiegelHeight ((w0 n _)⁻¹ * nH b * x) : ℂ) ^ t *
      d.fo z₀ ((w0 n _)⁻¹ * nH b * x) a) (volU n v) := by
  obtain ⟨X, hX⟩ := tw_int h B (n := n)
  exact ⟨X, fun z₀ hz t ht x a => hX _ _ _ _ _ (d.sph z₀) (d.whittakerProperty z₀) (d.bd B z₀ hz) t ht x a⟩
theorem int_dat (h : IsUnramifiedAdditiveDatum ψ) (d : Dat ψ 𝔉 χ du) (B : ℝ) : ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ,
    X < dualSignReal du * s.re → ∀ x a, Integrable (fun b => d.fo (fun j => z₀ j + s) ((w0 n _)⁻¹ * nH b * x) a) (volU n v) := by
  obtain ⟨X, hX⟩ := int_tw h d B
  refine ⟨X, fun z₀ hz s hs x a => ?_⟩
  simp only [sphericalSection_add_const h d]
  exact (hX z₀ hz _ (by rw [re_boolSignComplex_mul]; exact hs) x a).const_mul _
def MM (d : Dat ψ 𝔉 χ du) (z : ZZ 𝔉) (a : LocalSiegelLevi n v) : ℂ := SiegelIntertwiningIntegral (d.fo z) 1 a
def RR (d : Dat ψ 𝔉 χ du) (z : ZZ 𝔉) (a : LocalSiegelLevi n v) : ℂ := dualWhittakerFunction₂ (d.Wd z) a
theorem MM_add_const_eq_cpow_mul_II (h : IsUnramifiedAdditiveDatum ψ) (d : Dat ψ 𝔉 χ du) (z : ZZ 𝔉) (s : ℂ) (a) : MM d (fun j => z j + s) a =
    (abA (dSign n _ * stU a) : ℂ) ^ (boolSignComplex du * s) * HeightTwistedIntegral (d.fo z) (dSign n _ * stU a) (boolSignComplex du * s) := by
  simp only [MM, SiegelIntertwiningIntegral, sphericalSection_add_const h d, HeightTwistedIntegral]
  exact integral_const_mul _ _
theorem dualSphericalFunction_add_const (d : Dat ψ 𝔉 χ du) (z : ZZ 𝔉) (s : ℂ) (a) : RR d (fun j => z j + s) a =
    (abA (dSign n _ * stU a) : ℂ) ^ (boolSignComplex du * s) * RR d z a := d.line z s _
theorem dualSphericalFunction_one (d : Dat ψ 𝔉 χ du) (z : ZZ 𝔉) : RR d z 1 = 1 := by
  have := congrFun (d.whittakerFamilyIntegralInvariant z _ signDiagonal_mem_integralGL) 1
  simp only [rt, one_mul] at this
  simp [RR, dualWhittakerFunction₂, this, d.one]
theorem exists_continuousAt_MM_add_const (h : IsUnramifiedAdditiveDatum ψ) (d : Dat ψ 𝔉 χ du) (B : ℝ) : ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s₁ : ℂ,
    X < dualSignReal du * s₁.re → ∀ a, ContinuousAt (fun s => MM d (fun j => z₀ j + s) a) s₁ := by
  obtain ⟨X, hX⟩ := int_tw h d B
  refine ⟨X, fun z₀ hz s₁ hs a => ?_⟩
  simp only [MM_add_const_eq_cpow_mul_II h d]
  have c1 : Continuous fun s : ℂ => boolSignComplex du * s := continuous_const.mul continuous_id
  refine ((Continuous.const_cpow c1 (.inl ?_)).continuousAt).mul ?_
  · exact_mod_cast (absDet_pos₃ _).ne'
  · refine ContinuousAt.comp (g := HeightTwistedIntegral (d.fo z₀) (dSign n _ * stU a)) ?_ c1.continuousAt
    exact continuousAt_heightTwistedIntegral h (W := d.Wd z₀) (fun t ht a => hX z₀ hz t ht 1 a) _ (by rw [re_boolSignComplex_mul]; exact hs)
theorem continuousAt_dualSphericalFunction (d : Dat ψ 𝔉 χ du) (z₀ : ZZ 𝔉) (a) (s₁ : ℂ) : ContinuousAt (fun s => RR d (fun j => z₀ j + s) a) s₁ := by
  simp only [dualSphericalFunction_add_const d]
  refine ((Continuous.const_cpow (continuous_const.mul continuous_id) (.inl ?_)).continuousAt).mul continuousAt_const
  exact_mod_cast (absDet_pos₃ _).ne'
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
  {𝔉 : FamilyOverPlaces n v} {χ : ZZ 𝔉} {du : Bool}
def Dom (z : ZZ 𝔉) : Prop := ∀ w, Antitone fun i => (zc z w i).re
theorem dom_line {z : ZZ 𝔉} (h : Dom z) (s : ℂ) : Dom fun j => z j + s := fun w a b hab => by
  have := h w hab; simp only [zc, Complex.add_re] at this ⊢; linarith
theorem add_assoc' (z₀ : ZZ 𝔉) (s₁ s : ℂ) :
    (fun j => z₀ j + (s₁ + s)) = fun j => (fun j => z₀ j + s₁) j + s := funext fun j => (add_assoc _ _ _).symm
theorem fo_TT_eq_fo (d : Dat ψ 𝔉 χ du) (π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)) (z : ZZ 𝔉) :
    d.fo (TT π χ z) = d.fo z := (d.uniq _ (d.fo z) (by rw [d.sym]; exact d.sph z)).symm
theorem MM_TT_eq_MM (d : Dat ψ 𝔉 χ du) (π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)) (z : ZZ 𝔉) :
    MM d (TT π χ z) = MM d z := by funext a; unfold MM; rw [fo_TT_eq_fo]
theorem RR_TT_eq_RR (d : Dat ψ 𝔉 χ du) (π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)) (z : ZZ 𝔉) :
    RR d (TT π χ z) = RR d z := by funext a; unfold RR; rw [d.sym]
theorem MM_eq_MM_one_mul_RR_of_dom (h : IsUnramifiedAdditiveDatum ψ) (d : Dat ψ 𝔉 χ du) (B : ℝ) : ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s₁ : ℂ,
    X < dualSignReal du * s₁.re → Dom (fun j => z₀ j + s₁) → ∀ a,
      MM d (fun j => z₀ j + s₁) a = MM d (fun j => z₀ j + s₁) 1 * RR d (fun j => z₀ j + s₁) a := by
  obtain ⟨X₁, h₁⟩ := d.dom B
  obtain ⟨X₂, h₂⟩ := exists_continuousAt_MM_add_const h d B
  refine ⟨max X₁ X₂, fun z₀ hz s₁ hs hd a => ?_⟩
  have c := PolynomialSectionFamilies.cancel_line (D := fun s => d.D (fun j => z₀ j + (s₁ + s)))
    (I := fun s => MM d (fun j => z₀ j + (s₁ + s)) a)
    (R := fun s => MM d (fun j => z₀ j + (s₁ + s)) 1 * RR d (fun j => z₀ j + (s₁ + s)) a) ?_ ?_ ?_ ?_ ?_
  · simpa using c
  · simp only [add_assoc']; exact SymplecticTransfer.LocalZetaIntegrals.ldiff (one_lt_placeResidueCard v) d.dl _
  · obtain ⟨s, hs⟩ := d.dn (fun j => z₀ j + s₁)
    exact ⟨s, by simpa only [add_assoc'] using hs⟩
  · exact (h₂ z₀ hz _ (by simpa using (le_max_right _ _).trans_lt hs) a).comp_of_eq
      (continuous_add_left s₁).continuousAt (by simp)
  · refine ContinuousAt.mul ?_ ?_
    · exact (h₂ z₀ hz _ (by simpa using (le_max_right _ _).trans_lt hs) 1).comp_of_eq
        (continuous_add_left s₁).continuousAt (by simp)
    · exact (continuousAt_dualSphericalFunction d z₀ a (s₁ + 0)).comp (continuous_add_left s₁).continuousAt
  · have o : ∀ᶠ s in 𝓝 (0 : ℂ), max X₁ X₂ < dualSignReal du * (s₁ + s).re := by
      have : ContinuousAt (fun s : ℂ => dualSignReal du * (s₁ + s).re) 0 := by fun_prop
      exact this.eventually (lt_mem_nhds (by simpa using hs))
    filter_upwards [o] with s hs'
    have hd' : Dom fun j => z₀ j + (s₁ + s) := by rw [add_assoc']; exact dom_line hd s
    have e1 := h₁ z₀ hz (s₁ + s) ((le_max_left _ _).trans_lt hs') hd' a
    have e2 := h₁ z₀ hz (s₁ + s) ((le_max_left _ _).trans_lt hs') hd' 1
    rw [show dualWhittakerFunction₂ (d.Wd fun j => z₀ j + (s₁ + s)) 1 = 1 from dualSphericalFunction_one d _, mul_one] at e2
    have N0 : (d.N : ℂ) ≠ 0 := by exact_mod_cast d.N0.ne'
    refine mul_left_cancel₀ N0 ?_
    simp only [MM, RR] at e1 e2 ⊢
    linear_combination e1 - dualWhittakerFunction₂ (d.Wd fun j => z₀ j + (s₁ + s)) a * e2
theorem intertwining_eq_mul_dualSphericalFunction (h : IsUnramifiedAdditiveDatum ψ) (h1 : ∀ j, ‖χ j‖ = 1) (d : Dat ψ 𝔉 χ du) (B : ℝ) : ∃ X : ℝ, ∀ z₀ : ZZ 𝔉,
    (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal du * s.re → ∀ a,
      MM d (fun j => z₀ j + s) a = MM d (fun j => z₀ j + s) 1 * RR d (fun j => z₀ j + s) a := by
  obtain ⟨X, hX⟩ := MM_eq_MM_one_mul_RR_of_dom h d B
  refine ⟨X, fun z₀ hz s hs a => ?_⟩
  obtain ⟨π, hπ⟩ := exists_dom z₀ h1 (𝔉 := 𝔉)
  have hz' : ∀ j, |(TT π χ z₀ j).re| ≤ B := fun j => by rw [cc_re' h1]; exact hz _
  have := hX _ hz' s hs (dom_line hπ s) a
  rw [← TT_line] at this
  simp only [MM_TT_eq_MM, RR_TT_eq_RR] at this
  exact this
theorem denominator_mul_intertwiner_eq (h1 : ∀ j, ‖χ j‖ = 1) (d : Dat ψ 𝔉 χ du) (B : ℝ) : ∃ X : ℝ, ∀ z₀ : ZZ 𝔉,
    (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal du * s.re → ∀ π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r),
      Dom (TT π χ z₀) → (d.N : ℂ) * d.D (TT π χ fun j => z₀ j + s) * MM d (fun j => z₀ j + s) 1 =
        d.L (TT π χ fun j => z₀ j + s) := by
  obtain ⟨X, hX⟩ := d.dom B
  refine ⟨X, fun z₀ hz s hs π hπ => ?_⟩
  have hz' : ∀ j, |(TT π χ z₀ j).re| ≤ B := fun j => by rw [cc_re' h1]; exact hz _
  have := hX _ hz' s hs (dom_line hπ s) 1
  rw [← TT_line] at this
  have e := dualSphericalFunction_one d (TT π χ fun j => z₀ j + s)
  simp only [RR] at e
  rw [e, mul_one] at this
  rw [← this, ← MM_TT_eq_MM d π]; rfl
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
  {𝔉 : FamilyOverPlaces n v} {χ : ZZ 𝔉} {du : Bool}
theorem TT_one {χ : ZZ 𝔉} (h1 : ∀ j, ‖χ j‖ = 1) (z : ZZ 𝔉) : TT (fun _ => 1) χ z = z := funext fun j => by
  have c0 : χ j ≠ 0 := fun e => by have := h1 j; rw [e, norm_zero] at this; exact zero_ne_one this
  simp [TT, cc, div_self c0]
theorem dom_const {z : ZZ 𝔉} (h : ∀ j, (z j).re = 0) : Dom z := fun w a b _ => by simp [zc, h]
theorem dualSignReal_mul_self (du : Bool) : dualSignReal du * dualSignReal du = 1 := by cases du <;> simp [dualSignReal]
def ScaledDenominator (d : Dat ψ 𝔉 χ du) (z : ZZ 𝔉) : ℂ := (d.N : ℂ) * d.D z
theorem laurent_QQ (d : Dat ψ 𝔉 χ du) : LocalFactorsTheory.Laurent (residueCardAbove v) (ScaledDenominator d) := (LocalFactorsTheory.Laurent.const _).mul d.dl
theorem scaledDenominator_ne_zero (d : Dat ψ 𝔉 χ du) : ScaledDenominator d ≠ 0 := fun e => SymplecticTransfer.LocalZetaIntegrals.ne_zero_of_nonzeroOnDiagonalLines d.dn (funext fun z => by
  have := congrFun e z
  simp only [ScaledDenominator, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero, d.N0.ne', false_or] at this
  exact this)
theorem scaledDenominator_mul_symm (h1 : ∀ j, ‖χ j‖ = 1) (d : Dat ψ 𝔉 χ du) (π : ∀ w : Ov v, Equiv.Perm (Fin (𝔉 w).β.r)) (z : ZZ 𝔉) :
    ScaledDenominator d (TT π χ z) * d.L z = d.L (TT π χ z) * ScaledDenominator d z := by
  obtain ⟨X, hX⟩ := denominator_mul_intertwiner_eq h1 d 0
  have hF : LocalFactorsTheory.Laurent (residueCardAbove v) fun z => ScaledDenominator d (TT π χ z) * d.L z - d.L (TT π χ z) * ScaledDenominator d z :=
    SymplecticTransfer.LocalZetaIntegrals.lsub ((laurent_comp_TT π χ (laurent_QQ d)).mul d.ll) ((laurent_comp_TT π χ d.ll).mul (laurent_QQ d))
  refine sub_eq_zero.1 (congrFun (laurent_eq_zero_of_vanish_on_re_eq (one_lt_placeResidueCard v) hF (dualSignReal du * (X + 1)) fun θ => ?_) z)
  set z₀ : ZZ 𝔉 := fun j => (θ j : ℂ) * Complex.I
  have hz₀ : ∀ j, (z₀ j).re = 0 := fun j => by simp [z₀]
  have hb : ∀ j, |(z₀ j).re| ≤ 0 := fun j => by simp [hz₀]
  have hs : X < dualSignReal du * ((dualSignReal du * (X + 1) : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re, ← mul_assoc, dualSignReal_mul_self, one_mul]; linarith
  have e : (fun j => ((dualSignReal du * (X + 1) : ℝ) : ℂ) + (θ j : ℂ) * Complex.I) =
      fun j => z₀ j + ((dualSignReal du * (X + 1) : ℝ) : ℂ) := funext fun j => add_comm _ _
  have e1 := hX z₀ hb _ hs π (dom_const fun j => by rw [cc_re' h1]; exact hz₀ _)
  have e2 := hX z₀ hb _ hs (fun _ => 1) (dom_const fun j => by rw [TT_one h1]; exact hz₀ j)
  rw [TT_one h1] at e2
  simp only [e, sub_eq_zero, ScaledDenominator, ← e1, ← e2]; ring
theorem low (h1 : ∀ j, ‖χ j‖ = 1) (d : Dat ψ 𝔉 χ du) : ∃ mn md : ZZ 𝔉 → ℂ, LocalFactorsTheory.Laurent (residueCardAbove v) mn ∧
    LocalFactorsTheory.Laurent (residueCardAbove v) md ∧ (∀ z, mn z * ScaledDenominator d z = md z * d.L z) ∧
    (∀ π z, mn z * ScaledDenominator d (TT π χ z) = md z * d.L (TT π χ z)) ∧ NonzeroOnDiagonalLines md := by
  obtain ⟨a, b, ha, hb, hab, hmin⟩ := SymplecticTransfer.LocalZetaIntegrals.reduce (one_lt_placeResidueCard v) d.ll (laurent_QQ d) (scaledDenominator_ne_zero d)
  have hT : ∀ π z, a z * ScaledDenominator d (TT π χ z) = b z * d.L (TT π χ z) := fun π => SymplecticTransfer.LocalZetaIntegrals.laurent_mul_left_cancel₂ (one_lt_placeResidueCard v)
    (laurent_QQ d) (scaledDenominator_ne_zero d) (ha.mul (laurent_comp_TT π χ (laurent_QQ d))) (hb.mul (laurent_comp_TT π χ d.ll)) fun z => by
      have := scaledDenominator_mul_symm h1 d π z
      linear_combination ScaledDenominator d (TT π χ z) * hab z + b z * this
  refine ⟨a, b, ha, hb, hab, hT, fun z₀ => ?_⟩
  obtain ⟨π, hπ⟩ := exists_dom z₀ h1 (𝔉 := 𝔉)
  obtain ⟨s, hs⟩ := d.dn (TT π χ z₀)
  refine ⟨s, (hmin _ _ (laurent_comp_TT π χ d.ll) (laurent_comp_TT π χ (laurent_QQ d)) (hT π) _).2 ?_⟩
  rw [TT_line]
  exact mul_ne_zero (by exact_mod_cast d.N0.ne') hs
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
  {𝔉 : FamilyOverPlaces n v} {χ : ZZ 𝔉} {du : Bool}
theorem denominator_mul_intertwining_eq_numerator (h : IsUnramifiedAdditiveDatum ψ) (h1 : ∀ j, ‖χ j‖ = 1) (d : Dat ψ 𝔉 χ du) {mn md : ZZ 𝔉 → ℂ} (hmn : LocalFactorsTheory.Laurent (residueCardAbove v) mn)
    (hmd : LocalFactorsTheory.Laurent (residueCardAbove v) md) (hT : ∀ π z, mn z * ScaledDenominator d (TT π χ z) = md z * d.L (TT π χ z)) (B : ℝ) :
    ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal du * s.re →
      md (fun j => z₀ j + s) * MM d (fun j => z₀ j + s) 1 = mn fun j => z₀ j + s := by
  obtain ⟨X₁, h₁⟩ := denominator_mul_intertwiner_eq h1 d B
  obtain ⟨X₂, h₂⟩ := exists_continuousAt_MM_add_const h d B
  refine ⟨max X₁ X₂, fun z₀ hz s hs => ?_⟩
  obtain ⟨π, hπ⟩ := exists_dom z₀ h1 (𝔉 := 𝔉)
  have c := PolynomialSectionFamilies.cancel_line (D := fun s' => ScaledDenominator d (TT π χ fun j => z₀ j + (s + s')))
    (I := fun s' => md (fun j => z₀ j + (s + s')) * MM d (fun j => z₀ j + (s + s')) 1)
    (R := fun s' => mn fun j => z₀ j + (s + s')) ?_ ?_ ?_ ?_ ?_
  · simpa using c
  · simp only [add_assoc']; exact SymplecticTransfer.LocalZetaIntegrals.ldiff (one_lt_placeResidueCard v) (laurent_comp_TT π χ (laurent_QQ d)) _
  · obtain ⟨s', hs'⟩ := d.dn (TT π χ fun j => z₀ j + s)
    refine ⟨s', ?_⟩
    rw [add_assoc', TT_line]
    exact mul_ne_zero (by exact_mod_cast d.N0.ne') hs'
  · refine ContinuousAt.mul ?_ ?_
    · simp only [add_assoc']
      exact ((SymplecticTransfer.LocalZetaIntegrals.ldiff (one_lt_placeResidueCard v) hmd _).continuous.continuousAt)
    · exact (h₂ z₀ hz _ (by simpa using (le_max_right _ _).trans_lt hs) 1).comp_of_eq
        (continuous_add_left s).continuousAt (by simp)
  · simp only [add_assoc']
    exact ((SymplecticTransfer.LocalZetaIntegrals.ldiff (one_lt_placeResidueCard v) hmn _).continuous.continuousAt)
  · have o : ∀ᶠ s' in 𝓝 (0 : ℂ), max X₁ X₂ < dualSignReal du * (s + s').re := by
      have : ContinuousAt (fun s' : ℂ => dualSignReal du * (s + s').re) 0 := by fun_prop
      exact this.eventually (lt_mem_nhds (by simpa using hs))
    filter_upwards [o] with s' hs'
    have e := h₁ z₀ hz (s + s') ((le_max_left _ _).trans_lt hs') π hπ
    have t := hT π (fun j => z₀ j + (s + s'))
    simp only [ScaledDenominator] at e t ⊢
    linear_combination (md fun j => z₀ j + (s + s')) * e - t
theorem intertwining_numerator_ne_zero (h : IsUnramifiedAdditiveDatum ψ) (h1 : ∀ j, ‖χ j‖ = 1) (d : Dat ψ 𝔉 χ du) {mn md : ZZ 𝔉 → ℂ}
    (hmd : LocalFactorsTheory.Laurent (residueCardAbove v) md) (hn : NonzeroOnDiagonalLines md)
    (H : ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ 0) → ∀ s : ℂ, X < dualSignReal du * s.re →
      md (fun j => z₀ j + s) * MM d (fun j => z₀ j + s) 1 = mn fun j => z₀ j + s) : mn ≠ 0 := by
  intro h0
  obtain ⟨X, hX⟩ := H
  obtain ⟨X', hX'⟩ := int_tw h d 0
  set z₀ : ZZ 𝔉 := 0
  have hz : ∀ j, |(z₀ j).re| ≤ 0 := fun j => by simp [z₀]
  set a' : LocalSiegelLevi n v := dSign n _ * stU 1
  have lim := tendsto_II_atTop h (d.sph z₀) (fun t ht a => hX' z₀ hz t ht 1 a) a'
  have w1 : d.Wd z₀ a' = 1 := dualSphericalFunction_one d z₀
  rw [w1] at lim
  have ev : ∀ᶠ σ : ℝ in atTop, HeightTwistedIntegral (d.fo z₀) a' σ ≠ 0 :=
    lim.eventually_ne one_ne_zero
  obtain ⟨S, hS⟩ := (ev.and (eventually_gt_atTop X)).exists_forall_of_atTop
  let F : ℂ → ℂ := fun s => md fun j => z₀ j + s
  have zero : ∀ σ : ℝ, S ≤ σ → F (boolSignComplex du * σ) = 0 := fun σ hσ => by
    have hs : X < dualSignReal du * (boolSignComplex du * (σ : ℂ)).re := by
      rw [re_boolSignComplex_mul, Complex.ofReal_re, ← mul_assoc, dualSignReal_mul_self, one_mul]; exact (hS σ hσ).2
    have e := hX z₀ hz _ hs
    rw [MM_add_const_eq_cpow_mul_II h d, show boolSignComplex du * (boolSignComplex du * (σ : ℂ)) = σ by rw [← mul_assoc, boolSignComplex_mul_self, one_mul],
      show abA a' = 1 by rw [absDet_signDiagonal_mul_outerInvolution, absDet_eq_one_of_mem_integralGL (one_mem _), inv_one],
      Complex.ofReal_one, Complex.one_cpow, one_mul, h0] at e
    exact (mul_eq_zero.1 e).resolve_right (hS σ hσ).1
  have an : AnalyticOnNhd ℂ F Set.univ :=
    (SymplecticTransfer.LocalZetaIntegrals.ldiff (one_lt_placeResidueCard v) hmd z₀).differentiableOn.analyticOnNhd isOpen_univ
  set p : ℂ := boolSignComplex du * ((S + 1 : ℝ) : ℂ)
  have fr : ∃ᶠ s in 𝓝[≠] p, F s = 0 := by
    have tend : Tendsto (fun t : ℝ => boolSignComplex du * ((S + 1 + t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => boolSignComplex du * ((S + 1 + t : ℝ) : ℂ) := by fun_prop
        simpa [p] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        intro e
        have s0 : boolSignComplex du ≠ 0 := by cases du <;> simp [boolSignComplex]
        have := mul_left_cancel₀ s0 e
        have := congrArg Complex.re this
        simp at this; linarith
    refine tend.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact zero _ (by linarith)
  have := an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial fr
  obtain ⟨s, hs⟩ := hn z₀
  exact hs (this trivial)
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
  {𝔉 : FamilyOverPlaces n v} {χ : ZZ 𝔉} {du : Bool}
theorem clause (h : IsUnramifiedAdditiveDatum ψ) (h1 : ∀ j, ‖χ j‖ = 1) (d : Dat ψ 𝔉 χ du) {mn md : ZZ 𝔉 → ℂ}
    (H : ∀ B : ℝ, ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal du * s.re →
      md (fun j => z₀ j + s) * MM d (fun j => z₀ j + s) 1 = mn fun j => z₀ j + s) :
    ∀ B : ℝ, ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal du * s.re → ∀ W f f',
      IsTensorCasselmanShalika ψ (yS 𝔉 du χ fun j => z₀ j + s) W → IsSph W f → IsSph (dualWhittakerFunction₂ W) f' → ∀ x a,
      Integrable (fun b => f ((w0 n _)⁻¹ * nH b * x) a) (volU n v) ∧
      md (fun j => z₀ j + s) * SiegelIntertwiningIntegral f x a = mn (fun j => z₀ j + s) * f' x a := by
  intro B
  obtain ⟨X₁, h₁⟩ := H B
  obtain ⟨X₂, h₂⟩ := int_dat h d B
  obtain ⟨X₃, h₃⟩ := intertwining_eq_mul_dualSphericalFunction h h1 d B
  refine ⟨max X₁ (max X₂ X₃), fun z₀ hz s hs W f f' hW hf hf' x a => ?_⟩
  have s1 : X₁ < dualSignReal du * s.re := (le_max_left _ _).trans_lt hs
  have s2 : X₂ < dualSignReal du * s.re := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs
  have s3 : X₃ < dualSignReal du * s.re := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hs
  obtain rfl := isTensorCasselmanShalika_unique hW (d.casselmanShalikaValue₂ _)
  obtain rfl := d.uniq _ f hf
  refine ⟨reduce_int h hf (fun a' => by simpa using h₂ z₀ hz s s2 1 a') x a, reduce h hf hf' (fun a' => ?_) x a⟩
  have e := h₃ z₀ hz s s3 a'
  simp only [MM, RR] at e
  rw [e, ← h₁ z₀ hz s s1]
  simp only [MM]; ring
theorem core (h : IsUnramifiedAdditiveDatum ψ) (h1 : ∀ j, ‖χ j‖ = 1) (d : Dat ψ 𝔉 χ du) : ∃ mn md : ZZ 𝔉 → ℂ,
    LocalFactorsTheory.Laurent (residueCardAbove v) mn ∧ LocalFactorsTheory.Laurent (residueCardAbove v) md ∧ mn ≠ 0 ∧ NonzeroOnDiagonalLines md ∧
    ∀ B : ℝ, ∃ X : ℝ, ∀ z₀ : ZZ 𝔉, (∀ j, |(z₀ j).re| ≤ B) → ∀ s : ℂ, X < dualSignReal du * s.re → ∀ W f f',
      IsTensorCasselmanShalika ψ (yS 𝔉 du χ fun j => z₀ j + s) W → IsSph W f → IsSph (dualWhittakerFunction₂ W) f' → ∀ x a,
      Integrable (fun b => f ((w0 n _)⁻¹ * nH b * x) a) (volU n v) ∧
      md (fun j => z₀ j + s) * SiegelIntertwiningIntegral f x a = mn (fun j => z₀ j + s) * f' x a := by
  obtain ⟨mn, md, hmn, hmd, -, hT, hn⟩ := low h1 d
  have H := denominator_mul_intertwining_eq_numerator h h1 d hmn hmd hT
  exact ⟨mn, md, hmn, hmd, intertwining_numerator_ne_zero h h1 d hmd hn (H 0), hn, clause h h1 d H⟩
end UnitaryLift.SphericalIntertwiner
end
end
