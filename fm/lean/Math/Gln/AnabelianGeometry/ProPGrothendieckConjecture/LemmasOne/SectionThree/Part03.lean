import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.LiftOnClasses
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.ParameterOfClass
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.ClassDistance
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.LiftExistence
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.DiscRestriction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ResidueFormula.LogarithmBound
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.LogarithmTorsion
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.EquivariantMapVanishing
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.Logarithm

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open scoped Classical

theorem ultrametric_norm_le_iff_of_norm_sub_le {S : Type} [SeminormedAddCommGroup S] [IsUltrametricDist S] {u v : S} {δ : ℝ} (h : ‖u - v‖ ≤ δ) : ‖u‖ ≤ δ ↔ ‖v‖ ≤ δ := by
  constructor
  · intro hu
    calc ‖v‖ = ‖(v - u) + u‖ := by rw [sub_add_cancel]
      _ ≤ max ‖v - u‖ ‖u‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ δ := max_le (by rw [norm_sub_rev]; exact h) hu
  · intro hv
    calc ‖u‖ = ‖(u - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ max ‖u - v‖ ‖v‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ δ := max_le h hv

theorem intUnit_smul_mem_iff {A : Type} [AddCommGroup A] (H : AddSubgroup A) (ε : ℤˣ) (g : A) : (ε : ℤ) • g ∈ H ↔ g ∈ H := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε)

theorem gamma_eq_singleton_zero : E.D.Γ = {(0, 0)} := E.ok.2.2.2.2.2.1.1

theorem radius_pos_lt_one_inv_le (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) : 0 < ρ ∧ ρ < 1 ∧ (l : ℝ)⁻¹ ≤ ρ :=
  ⟨lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 (Fact.out : l.Prime).pos)) P.ul.2.2.1, P.ul.2.2.2.1, P.ul.2.2.1⟩

def levelParameter (x : E.toSv.Z) (n : ℕ) : ℂ_[l] := Classical.choose (exists_eq_class_pt_of_mem_filtration_one Pf.hN1 E.C (gamma_eq_singleton_zero E) (x.1 n).2)

theorem norm_levelParameter_lt_one (x : E.toSv.Z) (n : ℕ) : ‖levelParameter E x n‖ < 1 := (Classical.choose_spec (exists_eq_class_pt_of_mem_filtration_one Pf.hN1 E.C (gamma_eq_singleton_zero E) (x.1 n).2)).1

theorem level_eq_class_levelParameter (x : E.toSv.Z) (n : ℕ) : E.toSv.at x n = E.C.toCe.cl (E.C.pt 0 (levelParameter E x n)) :=
  (Classical.choose_spec (exists_eq_class_pt_of_mem_filtration_one Pf.hN1 E.C (gamma_eq_singleton_zero E) (x.1 n).2)).2

def levelAddHom (n : ℕ) : E.toSv.Z →+ E.C.toCe.Q :=
  (E.C.toCe.G 1).subtype.comp ((Pi.evalAddMonoidHom (fun _ : ℕ => E.C.toCe.G 1) n).comp (CompatibleDivisionSequences l (E.C.toCe.G 1)).subtype)

theorem at_sub_cl_mem_iff_norm_levelParameter_sub_le (x : E.toSv.Z) (n : ℕ) {w : ℂ_[l]} (hw : ‖w‖ < 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    E.toSv.at x n - E.C.toCe.cl (E.C.pt 0 w) ∈ E.C.toCe.G δ ↔ ‖levelParameter E x n - w‖ ≤ δ := by
  rw [level_eq_class_levelParameter E x n]
  exact class_pt_sub_mem_filtration_iff Pf.hN1 E.C (gamma_eq_singleton_zero E) (norm_levelParameter_lt_one E x n) hw hδ

theorem at_sub_at_mem_iff_norm_levelParameter_sub_le (x y : E.toSv.Z) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    E.toSv.at x n - E.toSv.at y n ∈ E.C.toCe.G δ ↔ ‖levelParameter E x n - levelParameter E y n‖ ≤ δ := by
  rw [level_eq_class_levelParameter E y n]
  exact at_sub_cl_mem_iff_norm_levelParameter_sub_le E x n (norm_levelParameter_lt_one E y n) hδ

theorem cl_pt_zero_eq_zero : E.C.toCe.cl (E.C.pt 0 0) = 0 := by
  have h : E.C.pt 0 (0 : ℂ_[l]) = 1 := by
    have := norm_discPoint_sub_one E.C (0 : ℂ_[l])
    rw [norm_zero, norm_eq_zero, sub_eq_zero] at this
    exact this
  rw [h]
  exact class_one_eq_zero _

theorem at_mem_iff_norm_levelParameter_le (x : E.toSv.Z) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : E.toSv.at x n ∈ E.C.toCe.G δ ↔ ‖levelParameter E x n‖ ≤ δ := by
  have h := at_sub_cl_mem_iff_norm_levelParameter_sub_le E x n (w := 0) (by simp) hδ
  rw [cl_pt_zero_eq_zero, sub_zero, sub_zero] at h
  exact h

theorem norm_levelParameter_map_sub_le_of_lf {s : ℂ_[l] → ℂ_[l]} (hs : IsApproximateHom s ρ) (ψ : E.toSv.Z →+ E.toSv.Z) (h : E.C.LiftsCoefficientMap E.C s ρ ψ) (x : E.toSv.Z) (n : ℕ)
    (h1 : ‖s (levelParameter E x n)‖ < 1) : ‖levelParameter E (ψ x) n - s (levelParameter E x n)‖ ≤ ρ :=
  (at_sub_cl_mem_iff_norm_levelParameter_sub_le E (ψ x) n h1 (radius_pos_lt_one_inv_le P).1.le).1 (lift_sub_class_pt_mem_filtration E.C E.C s hs ψ h x n (norm_levelParameter_lt_one E x n) (level_eq_class_levelParameter E x n))

theorem at_smul_add_mem_of_norm_le (y : E.toSv.Z) (d : ℚ_[l]) (i n : ℕ) {δ : ℝ} (hd : ‖d‖ ≤ (l : ℝ) ^ (-(i : ℤ))) (hy : E.toSv.at y n ∈ E.C.toCe.G δ) :
    E.toSv.at (d • y) (n + i) ∈ E.C.toCe.G δ := by
  have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have e1 : d • y = (l ^ i : ℕ) • ((d / (l : ℚ_[l]) ^ i) • y) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, Nat.cast_pow]
    congr 1
    field_simp
  have e2 : ‖d / (l : ℚ_[l]) ^ i‖ ≤ 1 := by
    rw [norm_div, Padic.norm_p_pow, div_le_one (zpow_pos (Nat.cast_pos.2 (Fact.out : l.Prime).pos) _)]
    exact hd
  have e3 : E.toSv.at ((l ^ i : ℕ) • ((d / (l : ℚ_[l]) ^ i) • y)) (n + i) = E.toSv.at ((d / (l : ℚ_[l]) ^ i) • y) n := by
    exact (ce_at_nsmul E.C.toCe _ _ _).trans (splitting_at_eq_pow_nsmul_at_add E.C.toCe ((d / (l : ℚ_[l]) ^ i) • y) i n).symm
  rw [e1, e3]
  exact E.V.md.2.1 _ y n δ e2 hy

theorem norm_levelParameter_smul_le (y : E.toSv.Z) (c : ℚ_[l]) (n : ℕ) (hc : ‖c‖ ≤ 1) : ‖levelParameter E (c • y) n‖ ≤ ‖levelParameter E y n‖ :=
  (at_mem_iff_norm_levelParameter_le E _ n (norm_nonneg _)).1 (E.V.md.2.1 c y n _ hc ((at_mem_iff_norm_levelParameter_le E y n (norm_nonneg _)).2 le_rfl))

theorem norm_levelParameter_smul_eq (y : E.toSv.Z) (c : ℚ_[l]) (n : ℕ) (hc : ‖c‖ = 1) : ‖levelParameter E (c • y) n‖ = ‖levelParameter E y n‖ := by
  refine le_antisymm (norm_levelParameter_smul_le E y c n hc.le) ?_
  have h0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc; exact zero_ne_one hc
  have := norm_levelParameter_smul_le E (c • y) c⁻¹ n (by rw [norm_inv, hc, inv_one])
  rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at this

theorem norm_levelParameter_smul_succ_le (y : E.toSv.Z) (c : ℚ_[l]) (n : ℕ) (hc : ‖c‖ < 1) : ‖levelParameter E (c • y) (n + 1)‖ ≤ ‖levelParameter E y n‖ := by
  have h1 : ‖c‖ ≤ (l : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one c (-1)).2 (by simpa using hc)
    simpa using this
  exact (at_mem_iff_norm_levelParameter_le E _ _ (norm_nonneg _)).1 (at_smul_add_mem_of_norm_le E y c 1 n h1 ((at_mem_iff_norm_levelParameter_le E y n (norm_nonneg _)).2 le_rfl))

theorem nh_of_norm_preserving {σ : Au l} (hσ : ∀ z, ‖σ z‖ = ‖z‖) (h0 : 0 ≤ ρ) : IsApproximateHom (σ : ℂ_[l] → ℂ_[l]) ρ :=
  ⟨by simpa using h0, fun x y _ _ => ⟨by rw [hσ]; exact le_max_left _ _, by simpa using h0, by simpa using h0⟩⟩

theorem norm_levelParameter_galois_sub_le {σ : Au l} (hσ : IsIsometryFixingField k σ) (x : E.toSv.Z) (n : ℕ) : ‖levelParameter E (E.V.g σ x) n - σ (levelParameter E x n)‖ ≤ ρ :=
  norm_levelParameter_map_sub_le_of_lf E (nh_of_norm_preserving hσ.1 (radius_pos_lt_one_inv_le P).1.le) (E.V.g σ).toAddMonoidHom (E.V.md.2.2.2.2 σ hσ) x n (by rw [hσ.1]; exact norm_levelParameter_lt_one E x n)

theorem norm_prime_lt_one_in_K : ‖(l : E.K)‖ < 1 := by
  have h := (bundledCover_splitting_padic_condition Pf.hL3 E.toSv).2.2 1
  rw [mul_one] at h
  rw [h]
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  rw [div_lt_one (by linarith)]
  exact lt_of_le_of_lt E.C.um.2.2.1 hl

theorem exists_lt_norm_levelParameter_of_ne_zero {x : E.toSv.Z} (hx : x ≠ 0) : ∃ m, ρ < ‖levelParameter E x m‖ := by
  by_contra hc
  push_neg at hc
  obtain ⟨y, -, hu⟩ := Pf.hN2 l E.K E.C.toCe ρ (fun _ => 0) Fact.out (norm_prime_lt_one_in_K E) (radius_pos_lt_one_inv_le P).1.le (radius_pos_lt_one_inv_le P).2.1
    (fun n => ⟨zero_mem _, by simp⟩)
  have h1 : x = y := hu x fun n => by
    rw [sub_zero]; exact (at_mem_iff_norm_levelParameter_le E x n (radius_pos_lt_one_inv_le P).1.le).2 (hc n)
  have h2 : (0 : E.toSv.Z) = y := hu 0 fun n => by
    rw [sub_zero]; exact zero_mem _
  exact hx (h1.trans h2.symm)

variable {B : Type} [NormedField B] [Algebra κ B] (Y : TiltedEllipticCover E B)
include Y

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem norm_levelParameter_le_iff_succ_pow_le (x : E.toSv.Z) (n : ℕ) {δ : ℝ} (hδ : ρ ≤ δ) : ‖levelParameter E x n‖ ≤ δ ↔ ‖levelParameter E x (n + 1)‖ ^ l ^ 2 ≤ δ := by
  have h0 : 0 ≤ δ := (radius_pos_lt_one_inv_le P).1.le.trans hδ
  have hL := (Pf.hG4 l f 0 k ρ R Ω κ Ω B P b a ε E Y).1
  have h1 := norm_levelParameter_map_sub_le_of_lf E (Nh_pow_prime_pow (radius_pos_lt_one_inv_le P).2.2 (radius_pos_lt_one_inv_le P).1.le 2) _ hL x (n + 1)
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (norm_levelParameter_lt_one E x _) (pow_ne_zero _ (Fact.out : l.Prime).ne_zero))
  have h2 : E.toSv.at ((((ε : ℤ) * l) • AddMonoidHom.id E.toSv.Z) x) (n + 1) = (ε : ℤ) • E.toSv.at x n := by
    have e := prime_nsmul_component_succ E.C.toCe x n
    have e2 : (((ε : ℤ) * l) • AddMonoidHom.id E.toSv.Z) x = ((ε : ℤ) * l) • x := rfl
    show _ = (ε : ℤ) • E.C.toCe.at x n
    rw [← e, ← natCast_zsmul, smul_smul, e2]
    exact map_zsmul (levelAddHom E (n + 1)) _ x
  rw [← at_mem_iff_norm_levelParameter_le E x n h0, ← intUnit_smul_mem_iff _ ε, ← h2, at_mem_iff_norm_levelParameter_le E _ _ h0, ultrametric_norm_le_iff_of_norm_sub_le (h1.trans hδ), norm_pow]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem norm_levelParameter_succ_pow (x : E.toSv.Z) (n : ℕ) (h : ρ < ‖levelParameter E x n‖) : ‖levelParameter E x (n + 1)‖ ^ l ^ 2 = ‖levelParameter E x n‖ := by
  refine le_antisymm ((norm_levelParameter_le_iff_succ_pow_le E Y x n h.le).1 le_rfl) ?_
  by_contra hc
  push_neg at hc
  have := (norm_levelParameter_le_iff_succ_pow_le E Y x n (le_max_left ρ (‖levelParameter E x (n + 1)‖ ^ l ^ 2))).2 (le_max_right _ _)
  exact absurd this (not_le.2 (max_lt h hc))

theorem norm_levelParameter_add_pow (x : E.toSv.Z) (m : ℕ) (h : ρ < ‖levelParameter E x m‖) (i : ℕ) :
    ‖levelParameter E x (m + i)‖ ^ l ^ (2 * i) = ‖levelParameter E x m‖ ∧ ρ < ‖levelParameter E x (m + i)‖ := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have h1 := norm_levelParameter_succ_pow E Y x (m + i) ih.2
    have h2 : ‖levelParameter E x (m + (i + 1))‖ ^ l ^ 2 = ‖levelParameter E x (m + i)‖ := h1
    refine ⟨?_, ?_⟩
    · rw [show l ^ (2 * (i + 1)) = l ^ 2 * l ^ (2 * i) by ring, pow_mul, h2, ih.1]
    · refine lt_of_lt_of_le ih.2 ?_
      rw [← h2]
      exact pow_le_of_le_one (norm_nonneg _) (norm_levelParameter_lt_one E x _).le (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
end
end ProPGrothendieck.ProPGrothendieckLemmas
