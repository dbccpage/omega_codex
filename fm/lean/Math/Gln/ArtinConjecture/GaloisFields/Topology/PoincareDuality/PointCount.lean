import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.SmearedPoints
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FundamentalDomains.SlabUnfolding
import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.FundamentalClass
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z Topology
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.IntersectionSignPoincareDuality

lemma signedIntersection_cone {d : ℕ} (u : Fin (d + 1) → Vec d) :
    signedIntersection (fun l => sgn d l) u = (-1) ^ (d + 1) * ((SignType.sign (det' (u ∘ Fin.castSucc)) : SignType) : ℝ) *
      (if ∃ t : Fin d → ℝ, (∀ l, 0 < t l) ∧ u (Fin.last d) = ∑ l, t l • u (Fin.castSucc l) then 1 else 0) := by
  have hd : rel u (Fin.last d) = (-1) ^ d * det' (u ∘ Fin.castSucc) := by rw [rel, Fin.succAbove_last]; rfl
  set Δ := det' (u ∘ Fin.castSucc)
  have s0 : ∀ l : Fin d, sgn d (Fin.castSucc l) = 1 := fun l => if_pos l.isLt
  have s1 : sgn d (Fin.last d) = -1 := if_neg (lt_irrefl d)
  rcases eq_or_ne (rel u (Fin.last d)) 0 with h0 | h0
  · have hΔ : Δ = 0 := by simpa [hd] using h0
    have a : ¬ ∀ l, 0 < sgn d l * rel u l := fun h => by simpa [h0] using h (Fin.last d)
    have b : ¬ ∀ l, sgn d l * rel u l < 0 := fun h => by simpa [h0] using h (Fin.last d)
    simp [signedIntersection, a, b, hΔ]
  have hne : ¬ ((∀ l, 0 < sgn d l * rel u l) ∧ ∀ l, sgn d l * rel u l < 0) := fun h => lt_asymm (h.1 0) (h.2 0)
  set R := rel u (Fin.last d) with hR
  have hiff : (∃ t : Fin d → ℝ, (∀ l, 0 < t l) ∧ u (Fin.last d) = ∑ l, t l • u (Fin.castSucc l)) ↔
      ∀ l : Fin d, 0 < -rel u (Fin.castSucc l) / R := by
    constructor
    · rintro ⟨t, ht, e⟩ l
      let v : Fin (d + 1) → ℝ := fun i => rel u i - R * (Fin.snoc (fun l => -t l) 1 : Fin (d + 1) → ℝ) i
      have hv : v = 0 := ker_unique u (Fin.last d) h0 v (by
        simp only [v, sub_smul, Finset.sum_sub_distrib, rel_sum, mul_smul, ← Finset.smul_sum, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last, one_smul, neg_smul, Finset.sum_neg_distrib, ← e]
        rw [neg_add_cancel, smul_zero, sub_zero]
        exact (Fin.sum_univ_castSucc (fun i => rel u i • u i)).symm.trans (rel_sum u))
        (by simp [v, hR])
      have := congrFun hv (Fin.castSucc l)
      simp only [v, Fin.snoc_castSucc, Pi.zero_apply] at this
      rw [show -rel u (Fin.castSucc l) / R = t l by field_simp; linarith]
      exact ht l
    · intro h
      refine ⟨fun l => -rel u (Fin.castSucc l) / R, h, ?_⟩
      have := rel_sum u
      rw [Fin.sum_univ_castSucc, add_eq_zero_iff_eq_neg', ← hR] at this
      apply smul_right_injective (Vec d) h0
      simp only [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ h0, neg_smul, Finset.sum_neg_distrib]
      exact this
  have hall : ∀ p : ℝ → Prop, (∀ l, p (sgn d l * rel u l)) ↔ (∀ l : Fin d, p (rel u (Fin.castSucc l))) ∧ p (-R) := by
    intro p
    constructor
    · exact fun h => ⟨fun l => by simpa [s0] using h (Fin.castSucc l), by simpa [s1] using h (Fin.last d)⟩
    · intro h l
      induction l using Fin.lastCases with
      | last => simpa [s1] using h.2
      | cast l => simpa [s0] using h.1 l
  simp only [signedIntersection, hall (fun x => 0 < x), hall (fun x => x < 0), hiff]
  have hΔR : Δ = (-1) ^ d * R := by rw [hd, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨d, rfl⟩, one_mul]
  rw [hΔR, pow_succ]
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have e1 : ∀ x, 0 < -x / R ↔ 0 < x := fun x => by
      rw [neg_div, neg_pos, div_neg_iff]
      constructor
      · rintro (h | h); exacts [h.1, absurd h.2 (lt_asymm hneg)]
      · exact fun h => Or.inl ⟨h, hneg⟩
    simp only [e1, neg_pos, hneg, and_true, show ¬ -R < 0 by linarith, and_false, if_false]
    rcases neg_one_pow_eq_or (R := ℝ) d with e | e <;> simp [e, hneg]
  · have e1 : ∀ x, 0 < -x / R ↔ x < 0 := fun x => by
      rw [div_pos_iff_of_pos_right hpos, neg_pos]
    simp only [e1, neg_lt_zero, hpos, and_true, show ¬ 0 < -R by linarith, and_false, if_false]
    rcases neg_one_pow_eq_or (R := ℝ) d with e | e <;> simp [e, hpos] <;> split_ifs <;> simp

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

abbrev oX : Fin (Fintype.card X.ι) ≃ X.ι := (Fintype.equivFin X.ι).symm

def seq {d : ℕ} (σ : Fin d → X.Z) : ℕ → X.H := fun i => if h : i < d then (σ ⟨i, h⟩).1 else 0

def moved {d : ℕ} (g : GL (Fin N) K) (σ : Fin d → X.Z) : ℕ → X.H := fun i => X.act g⁻¹ (seq X σ i)

def ChainValueAtComponent (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (f : (ℕ → X.H) → ℂ) : ℂ :=
  ∑ σ ∈ ch.support, (ch σ : ℂ) *
    ∑ᶠ g : GL (Fin N) K, if iK K N g • q = X.tag σ then f (moved X g σ) else 0

lemma orient_det (σ : Fin (Fintype.card X.ι) → X.Z) :
    (X.orient (oX X) σ : ℝ) = ((SignType.sign (det' fun j => co X (σ j).1) : SignType) : ℝ) := by
  rw [ArtinGaloisProofs.OrientationInvariance.orient_eq, Module.Basis.det_apply]
  have : (Module.Basis.ofEquivFun (ArtinGaloisProofs.OrientationInvariance.coordE X (oX X))).toMatrix (fun j => (σ j).1) =
      Matrix.of fun i j => co X (σ j).1 i := by
    ext i j; rfl
  rw [this, det']
  cases SignType.sign (Matrix.of fun i j => co X (σ j).1 i).det <;> simp

lemma Jc_point_eq_orient_mul_integral (σ : Fin (Fintype.card X.ι) → X.Z) (y : ℕ → X.H) (hy : ∀ j : Fin (Fintype.card X.ι), y j = (σ j).1)
    (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    AveragedIntersectionCount X (Fintype.card X.ι) y (fun _ : Fin 1 => ν0 X q) =
      (-1) ^ (Fintype.card X.ι + 1) * X.orient (oX X) σ * ∫ x in X.openSimplexCone σ, bump X q x := by
  obtain ⟨hc, hs, hn, hsub, hi⟩ := bump_spec X q
  haveI := (ν0_good X q).prob
  have key : ∀ x : X.H, SignedConeIntersection X (Fintype.card X.ι) (cat X (Fintype.card X.ι) y (fun _ : Fin 1 => x)) =
      (-1) ^ (Fintype.card X.ι + 1) * X.orient (oX X) σ * (X.openSimplexCone σ).indicator 1 x := fun x => by
    have h1 : ∀ l : Fin (Fintype.card X.ι), cat X (Fintype.card X.ι) y (fun _ : Fin 1 => x) (Fin.castSucc l).val = (σ l).1 :=
      fun l => (cat_lo X y _ l.isLt).trans (hy l)
    have h2 : cat X (Fintype.card X.ι) y (fun _ : Fin 1 => x) (Fin.last (Fintype.card X.ι)).val = x :=
      cat_hi X y (fun _ : Fin 1 => x) le_rfl (by simp)
    rw [SignedConeIntersection]
    refine (signedIntersection_cone _).trans ?_
    simp only [Function.comp_def, h1, h2, orient_det]
    congr 1
    rw [Set.indicator_apply, Pi.one_apply]
    have hiff : (∃ t : Fin (Fintype.card X.ι) → ℝ, (∀ l, 0 < t l) ∧ co X x = ∑ l, t l • co X (σ l).1) ↔ x ∈ X.openSimplexCone σ := by
      simp only [← map_smul, ← map_sum, (co X).injective.eq_iff]
      exact ⟨fun ⟨t, a, b⟩ => ⟨t, a, b⟩, fun ⟨t, a, b⟩ => ⟨t, a, b⟩⟩
    simp only [hiff]
  have hmp := measurePreserving_funUnique (ν0 X q) (Fin 1)
  have e : Measure.pi (fun _ : Fin 1 => ν0 X q) = (ν0 X q).map (fun x _ => x) := (hmp.symm _).map_eq.symm
  rw [AveragedIntersectionCount, e, integral_map (φ := fun (x : X.H) (_ : Fin 1) => x) (CompatibilityTheory.measurable_pi_lambda _ fun _ => measurable_id).aemeasurable
    (meas_Is X _ _).aestronglyMeasurable, ν0,
    integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [key, ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  rw [← integral_indicator (ArtinGaloisProofs.SlabIntegralUnfolding.openSimplexCone_meas X σ), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Set.indicator_apply, Pi.one_apply]
  split_ifs <;> ring

end ArtinGaloisProofs.IntersectionSignPoincareDuality
