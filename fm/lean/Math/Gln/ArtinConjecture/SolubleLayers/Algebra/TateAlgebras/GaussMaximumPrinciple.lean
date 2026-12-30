import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open MvPolynomial IsLocalRing
namespace ArtinSoluble.TateAlg
set_option linter.unusedSectionVars false
variable {K Z A σ ι : Type} [NormedField K] [IsUltrametricDist K] [NormedCommRing A] [NormedAlgebra K A]

variable (K) in
def O : Subring K := (NormedField.valuation (K := K)).integer

instance : IsLocalRing (O K) := ValuationSubring.isLocalRing (NormedField.valuation (K := K)).valuationSubring

theorem mem_O {c : K} : c ∈ O K ↔ ‖c‖ ≤ 1 := Iff.rfl

theorem residue_eq_zero (c : O K) : residue _ c = 0 ↔ ‖c.1‖ < 1 :=
  (residue_eq_zero_iff c).trans (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := NormedField.valuation (K := K)))

theorem mem_of_integral {t : K} (h : IsIntegral (O K) t) : t ∈ O K :=
  (Valuation.integer.integers (NormedField.valuation (K := K))).mem_of_integral h

theorem norm_root {P : Polynomial K} (hP : P.Monic) (h : ∀ i, ‖P.coeff i‖ ≤ 1) {t : K} (k : P.eval t = 0) : ‖t‖ ≤ 1 := by
  obtain ⟨Q, rfl, -, hQ⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap (O K) K)
    ((Polynomial.lifts_iff_coeff_lifts P).2 fun i => ⟨⟨_, h i⟩, rfl⟩) hP
  exact mem_of_integral ⟨Q, hQ, by rwa [← Polynomial.eval_map]⟩

instance [IsAlgClosed K] : IsAlgClosed (ResidueField (O K)) := .of_exists_root _ fun P hP hi => by
  obtain ⟨Q, rfl, d, hQ⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective _ residue_surjective P) hP
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_aeval_eq_zero K Q (d.trans_ne hi.degree_pos.ne')
  let s : O K := ⟨t, mem_of_integral ⟨Q, hQ, ht⟩⟩
  refine ⟨residue _ s, ?_⟩
  rw [Polynomial.eval_map_apply, show Q.eval s = 0 from Subtype.ext ((Polynomial.eval₂_hom (algebraMap (O K) K) s).symm.trans ht), map_zero]

theorem exists_primitive (P : MvPolynomial σ K) :
    ∃ (c : K) (Q : MvPolynomial σ (O K)), Q.map (residue _) ≠ 0 ∧ P = c • Q.map (algebraMap _ K) := by
  obtain rfl | h := eq_or_ne P 0
  · exact ⟨0, 1, by simp⟩
  obtain ⟨m, hm, mx⟩ := P.support.exists_max_image (‖P.coeff ·‖) (support_nonempty.2 h)
  rw [CompatibilityTheory.MvPolynomial.mem_support_iff] at hm
  obtain ⟨Q, hQ⟩ : (P.coeff m)⁻¹ • P ∈ (MvPolynomial.map (algebraMap (O K) K)).range := by
    rw [congrArg ((P.coeff m)⁻¹ • ·) P.as_sum, Finset.smul_sum]
    refine sum_mem fun a ha => ⟨monomial a ⟨(P.coeff m)⁻¹ * P.coeff a, ?_⟩, by rw [map_monomial, smul_monomial]; rfl⟩
    rw [mem_O, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (mx a ha) (norm_nonneg _)
  have : Q.coeff m = 1 := by simpa [CompatibilityTheory.MvPolynomial.coeff_map, hm] using congrArg (coeff m) hQ
  exact ⟨P.coeff m, Q, CompatibilityTheory.MvPolynomial.ne_zero_iff.2 ⟨m, by simp [CompatibilityTheory.MvPolynomial.coeff_map, this]⟩, by rw [hQ, smul_inv_smul₀ hm]⟩

theorem norm_sum_lt [IsUltrametricDist A] {s : Finset ι} {f : ι → A} (h : ∀ i, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 :=
  Finset.sum_induction _ (‖·‖ < 1) (fun _ _ h k => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)) (by simp) fun i _ => h i

structure Gen (e : Z → A →ₐ[K] K) (x : σ → A) : Prop where
  sup : ∀ {f ε}, ‖f‖ ≤ ε ↔ ∀ z, ‖e z f‖ ≤ ε
  le_one : ∀ z i, e z (x i) ∈ O K
  onto : ∀ t : σ → O K, ∃ z, ∀ i, e z (x i) = t i
  dense : DenseRange (aeval (R := K) x)

theorem apply_aeval {φ : A →ₐ[K] K} {x : σ → A} {t : σ → O K} (k : ∀ i, φ (x i) = t i) (Q : MvPolynomial σ (O K)) :
    φ (aeval x Q) = eval t Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eval_C]; exact φ.commutes a.1
  | add P Q h k => simp [h, k]
  | mul_X P i h => simp [h, k]

namespace Gen
variable {e : Z → A →ₐ[K] K} {x : σ → A} (h : Gen e x) {Q : MvPolynomial σ (O K)} {f : A}
include h

theorem nonempty : Nonempty Z := (h.onto 0).nonempty
theorem le (z) (f : A) : ‖e z f‖ ≤ ‖f‖ := h.sup.1 le_rfl z

theorem ultra : IsUltrametricDist A := .isUltrametricDist_of_forall_norm_add_le_max_norm fun f g => h.sup.2 fun z => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (h.le z f) (h.le z g))

theorem exists_ne (f : A) (hf : f ≠ 0) : ∃ z, e z f ≠ 0 := by simpa [hf] using h.sup (f := f) (ε := 0)

theorem apply_eq (z) (Q : MvPolynomial σ (O K)) : e z (aeval x Q) = eval (fun i => ⟨_, h.le_one z i⟩) Q := apply_aeval (fun _ => rfl) Q

theorem norm_le (Q : MvPolynomial σ (O K)) : ‖aeval x Q‖ ≤ 1 := h.sup.2 fun z => by rw [h.apply_eq]; exact mem_O.1 (Subtype.prop _)

theorem norm_lt (k : Q.map (residue _) = 0) : ‖aeval x Q‖ < 1 := by
  have := h.ultra
  rw [Q.as_sum, map_sum]
  refine norm_sum_lt fun m => ?_
  rw [← mul_one (AddMonoidAlgebra.coeff Q m), ← smul_eq_mul, map_smul, map_smul, Subring.smul_def, norm_smul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ((residue_eq_zero _).1 (by rw [← MvPolynomial.coeff_map, k]; rfl)) (h.norm_le _)

variable [IsAlgClosed K]

theorem exists_norm_one [Finite ι] {Q : ι → MvPolynomial σ (O K)} (k : ∀ i, (Q i).map (residue _) ≠ 0) :
    ∃ z, ∀ i, ‖e z (aeval x (Q i))‖ = 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨t, ht⟩ := not_forall.1 (mt MvPolynomial.funext (Finset.univ.prod_ne_zero_iff.2 fun i _ => k i))
  obtain ⟨t, rfl⟩ := residue_surjective.comp_left t
  obtain ⟨z, hz⟩ := h.onto t
  refine ⟨z, fun i => (h.sup.1 (h.norm_le _) z).eq_of_not_lt fun n => ht ?_⟩
  rw [apply_aeval hz, ← residue_eq_zero, MvPolynomial.map_eval] at n
  rw [map_prod, map_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) n

theorem approx (hf : f ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : K) (Q : MvPolynomial σ (O K)), Q.map (residue _) ≠ 0 ∧ ‖c‖ = ‖f‖ ∧ ‖f - c • aeval x Q‖ < ε := by
  have := h.ultra
  obtain ⟨P, hP⟩ := h.dense.exists_dist_lt f (lt_min hε (norm_pos_iff.2 hf))
  obtain ⟨c, Q, hQ, rfl⟩ := exists_primitive P
  rw [map_smul, aeval_map_algebraMap, dist_eq_norm, lt_min_iff] at hP
  obtain ⟨z, hz⟩ := h.exists_norm_one fun _ : Unit => hQ
  refine ⟨c, Q, hQ, ?_, hP.1⟩
  rw [sub_eq_add_neg] at hP
  rw [IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_left hP.2), norm_neg, norm_smul,
    (h.norm_le Q).antisymm ((hz ()).ge.trans (h.le _ _)), mul_one]

theorem exists_max [Finite ι] (f : ι → A) : ∃ z, ∀ i, ‖e z (f i)‖ = ‖f i‖ := by
  choose c Q hQ hc k using fun i : {i // f i ≠ 0} => h.approx i.2 (norm_pos_iff.2 i.2)
  obtain ⟨z, hz⟩ := h.exists_norm_one hQ
  refine ⟨z, fun i => ?_⟩
  by_cases hi : f i = 0
  · simp [hi]
  have := (h.le z _).trans_lt (k ⟨i, hi⟩)
  rw [sub_eq_add_neg, map_add] at this
  rw [IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_right (this.trans_eq ?_))] <;> simp [hz, hc]

theorem isDomain : IsDomain A := by
  have := (e h.nonempty.some).toRingHom.domain_nontrivial
  have : NoZeroDivisors A := ⟨fun {f g} k => by
    obtain ⟨z, hz⟩ := h.exists_max ![f, g]
    simp only [Fin.forall_fin_two, Matrix.cons_val] at hz
    simpa [hz] using congrArg (‖e z ·‖) k⟩
  exact NoZeroDivisors.to_isDomain A

theorem lipschitz (f : A) {z w : Z} {δ : ℝ} (hδ : 0 < δ) (k : ∀ i, ‖e z (x i) - e w (x i)‖ ≤ δ) : ‖e z f - e w f‖ ≤ ‖f‖ * δ := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  have add {a b : K} {ε : ℝ} (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  have H (Q : MvPolynomial σ (O K)) : ‖e z (aeval x Q) - e w (aeval x Q)‖ ≤ δ := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [h.apply_eq]; simp [hδ.le]
    | add P Q h k => simpa [add_sub_add_comm] using add h k
    | mul_X P i ih =>
      simpa [mul_sub, sub_mul] using add ((norm_mul_le_of_le ih (mem_O.1 (h.le_one z i))).trans_eq (mul_one _))
        ((norm_mul_le_of_le (h.sup.1 (h.norm_le P) w) (k i)).trans_eq (one_mul _))
  obtain ⟨c, Q, -, hc, l⟩ := h.approx hf (mul_pos (norm_pos_iff.2 hf) hδ)
  simpa [mul_sub] using add (add (h.sup.1 l.le z) (norm_mul_le_of_le hc.le (H Q))) (h.sup.1 ((norm_sub_rev _ _).trans_le l.le) w)

end Gen
end ArtinSoluble.TateAlg
