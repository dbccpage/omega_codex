import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.TeichmuellerRepresentatives
set_option autoImplicit false
open Filter Topology ArtinGalois.Fam
open scoped IntermediateField
noncomputable section
namespace ArtinGaloisProofs.F8R_O
open DworkFamily.St (Ql)
variable {B : Base}

theorem mem_Oof {Ep : IntermediateField ℚ_[B.p] (Ql B.p)} {x : Ql B.p} :
    x ∈ Oof B Ep ↔ x ∈ Ep ∧ ‖x‖ ≤ 1 := by
  refine and_congr Iff.rfl ?_
  show (Valued.v x : NNReal) ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe, PadicAlgCl.valuation_coe, NNReal.coe_one]

theorem norm_p : ‖(B.p : Ql B.p)‖ = (B.p : ℝ)⁻¹ := by
  have := PadicAlgCl.norm_extends B.p (B.p : ℚ_[B.p])
  simpa using this

theorem p_lt_one : ‖(B.p : Ql B.p)‖ < 1 := by
  rw [norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt)

theorem compact_Oof (Ep : IntermediateField ℚ_[B.p] (Ql B.p)) [FiniteDimensional ℚ_[B.p] Ep] :
    IsCompact (Oof B Ep : Set (Ql B.p)) := by
  let V : Submodule ℚ_[B.p] (Ql B.p) := Ep.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[B.p] V := ‹FiniteDimensional ℚ_[B.p] Ep›
  have : ProperSpace V := FiniteDimensional.proper ℚ_[B.p] V
  have e : (Oof B Ep : Set (Ql B.p)) = Subtype.val '' (Metric.closedBall (0 : V) 1) := by
    ext x
    simp only [SetLike.mem_coe, mem_Oof, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨h, h'⟩ => ⟨⟨x, h⟩, h', rfl⟩, by rintro ⟨⟨y, hy⟩, h', rfl⟩; exact ⟨hy, h'⟩⟩
  rw [e]
  exact (isCompact_closedBall _ _).image continuous_subtype_val

theorem exists_good (Ep : IntermediateField ℚ_[B.p] (Ql B.p)) [FiniteDimensional ℚ_[B.p] Ep] :
    ∃ π, Good (Oof B Ep) π := by
  have hc := (compact_Oof Ep).inter_right (IsUltrametricDist.isClosed_ball (0 : Ql B.p) 1)
  have hp : (B.p : Ql B.p) ∈ Oof B Ep := natCast_mem _ _
  obtain ⟨π, ⟨hπ, hπ1⟩, hmax⟩ := hc.exists_isMaxOn
    ⟨(B.p : Ql B.p), hp, by simpa using p_lt_one⟩ continuous_norm.continuousOn
  rw [mem_ball_zero_iff] at hπ1
  have hpp : 0 < ‖(B.p : Ql B.p)‖ := by rw [norm_p]; have := B.fp.out.pos; positivity
  have hmax' : ∀ x ∈ Oof B Ep, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖ := fun x hx h1 =>
    hmax (show x ∈ _ ∩ _ from ⟨hx, mem_ball_zero_iff.2 h1⟩)
  have hpos : 0 < ‖π‖ := hpp.trans_le (hmax' _ hp p_lt_one)
  refine ⟨π, (compact_Oof Ep).isComplete, fun x hx => (mem_Oof.1 hx).2, hπ, hpos, hπ1, fun x hx h1 => ?_, fun x hx h1 => ?_⟩
  · exact mem_Oof.2 ⟨inv_mem (mem_Oof.1 hx).1, by simp [h1]⟩
  · refine mem_Oof.2 ⟨div_mem (mem_Oof.1 hx).1 (mem_Oof.1 hπ).1, ?_⟩
    rw [norm_div, div_le_one hpos]
    exact hmax' x hx h1

theorem finite_residue {Ep : IntermediateField ℚ_[B.p] (Ql B.p)} [FiniteDimensional ℚ_[B.p] Ep]
    {π : Ql B.p} (h : Good (Oof B Ep) π) [IsLocalRing (Oof B Ep)] :
    Finite (IsLocalRing.ResidueField (Oof B Ep)) := by
  obtain ⟨s, hs, hfin, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (compact_Oof Ep).totallyBounded 1 one_pos
  have := hfin.to_subtype
  refine Finite.of_surjective (fun y : s => IsLocalRing.residue (Oof B Ep) ⟨y.1, hs y.2⟩) fun z => ?_
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov x.2)
  refine ⟨⟨y, hy⟩, (sub_eq_zero.1 ?_).symm⟩
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h.isUnit_iff]
  exact ((dist_eq_norm _ _).symm.trans_lt hxy).ne

theorem pow_card_sub {A : Type} [CommRing A] [IsLocalRing A] (p : ℕ) [Fact p.Prime]
    [Finite (IsLocalRing.ResidueField A)] (hp : (p : A) ∈ IsLocalRing.maximalIdeal A) :
    ∃ f : ℕ, f ≠ 0 ∧ ∀ x : A, x ^ p ^ f - x ∈ IsLocalRing.maximalIdeal A := by
  let _ : Fintype (IsLocalRing.ResidueField A) := Fintype.ofFinite _
  have : CharP (IsLocalRing.ResidueField A) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (IsLocalRing.residue A), IsLocalRing.residue_eq_zero_iff]; exact hp)
  obtain ⟨f, -, hf⟩ := FiniteField.card (IsLocalRing.ResidueField A) p
  refine ⟨f, f.pos.ne', fun x => ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, sub_eq_zero, ← hf, FiniteField.pow_card]

theorem Oof_teich {Ep : IntermediateField ℚ_[B.p] (Ql B.p)} [FiniteDimensional ℚ_[B.p] Ep]
    {π : Ql B.p} (h : Good (Oof B Ep) π) (x : Oof B Ep) :
    ∃ t : Oof B Ep, IsTeichmuellerElement B.p (t : Ql B.p) ∧ (⟨π, h.mem⟩ : Oof B Ep) ∣ x - t := by
  have := h.isDiscreteValuationRing_of_good
  have := finite_residue h
  have hd : (⟨π, h.mem⟩ : Oof B Ep) ∣ (B.p : Oof B Ep) :=
    ⟨⟨_, h.div _ (natCast_mem _ B.p) p_lt_one⟩, Subtype.ext (by push_cast; exact (mul_div_cancel₀ _ h.ne).symm)⟩
  obtain ⟨f, hf, hx⟩ := pow_card_sub (A := Oof B Ep) B.p (by
    rw [h.maximalIdeal_eq, Ideal.mem_span_singleton]; exact hd)
  have hx' := hx x
  rw [h.maximalIdeal_eq, Ideal.mem_span_singleton] at hx'
  exact teich B.fp.out hf h.compl h.le_one (⟨π, h.mem⟩ : Oof B Ep) h.ne h.lt_one hd x hx'

theorem norm_aC (x : Ql B.p) : ‖algebraMap (Ql B.p) ℂ_[B.p] x‖ = ‖x‖ := PadicComplex.norm_extends B.p x

theorem isometry_aC : Isometry (algebraMap (Ql B.p) ℂ_[B.p]) :=
  AddMonoidHomClass.isometry_of_norm _ norm_aC

theorem IsTeichmuellerElement.aC {t : Ql B.p} (h : IsTeichmuellerElement B.p t) : IsTeichmuellerElement B.p (algebraMap (Ql B.p) ℂ_[B.p] t) := by
  rcases h with rfl | ⟨m, hm, h⟩
  · left; simp
  · exact .inr ⟨m, hm, by rw [← map_pow, h, map_one]⟩

theorem ball_teich {z : ℂ_[B.p]} (hz : ‖z‖ ≤ 1) : ∃ t, IsTeichmuellerElement B.p t ∧ ‖z - t‖ < 1 := by
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := Ql B.p)).exists_dist_lt z one_pos
  rw [dist_eq_norm, PadicComplex.coe_eq] at hy
  have hy1 : ‖y‖ ≤ 1 := by
    rw [← norm_aC]
    have := IsUltrametricDist.norm_add_le_max z (-(z - algebraMap (Ql B.p) ℂ_[B.p] y))
    rw [show z + -(z - algebraMap (Ql B.p) ℂ_[B.p] y) = algebraMap (Ql B.p) ℂ_[B.p] y by ring, norm_neg] at this
    exact this.trans (max_le hz hy.le)
  have hi : IsIntegral ℚ_[B.p] y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have := IntermediateField.adjoin.finiteDimensional hi
  obtain ⟨π, h⟩ := exists_good ℚ_[B.p]⟮y⟯
  obtain ⟨t, ht, c, hc⟩ := Oof_teich h ⟨y, mem_Oof.2 ⟨IntermediateField.mem_adjoin_simple_self _ _, hy1⟩⟩
  refine ⟨_, ht.aC, ?_⟩
  have h2 : ‖algebraMap (Ql B.p) ℂ_[B.p] y - algebraMap _ _ (t : Ql B.p)‖ < 1 := by
    rw [← map_sub, norm_aC, show y - t = π * c by simpa using congrArg Subtype.val hc, norm_mul]
    exact (mul_le_of_le_one_right h.pos.le (h.le_one _ c.2)).trans_lt h.lt_one
  have := IsUltrametricDist.norm_add_le_max (z - algebraMap (Ql B.p) ℂ_[B.p] y)
    (algebraMap (Ql B.p) ℂ_[B.p] y - algebraMap _ _ (t : Ql B.p))
  rw [sub_add_sub_cancel] at this
  exact this.trans_lt (max_lt hy h2)

end ArtinGaloisProofs.F8R_O
