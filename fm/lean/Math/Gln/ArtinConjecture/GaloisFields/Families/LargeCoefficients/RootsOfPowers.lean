import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeValueField
variable {p : ℕ} [Fact p.Prime]

def ReciprocalRootPolynomial (s : Multiset (DworkFamily.St.Ql p)) : (DworkFamily.St.Ql p)[X] := (s.map fun b => 1 - C b * X).prod

def PadicAlgClosureIntegers₃ (p : ℕ) [Fact p.Prime] : Subring (DworkFamily.St.Ql p) :=
  ((Valued.v : Valuation (DworkFamily.St.Ql p) NNReal).valuationSubring).toSubring

theorem mem_padicAlgClosureIntegers_iff {x : DworkFamily.St.Ql p} : x ∈ PadicAlgClosureIntegers₃ p ↔ ‖x‖ ≤ 1 := by
  simp [PadicAlgClosureIntegers₃, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]
  try rfl

theorem hp_eq (B : ArtinGalois.Fam.Base) (a : Multiset ℂ) : ArtinGalois.Fam.hp B a = ReciprocalRootPolynomial (a.map B.iC.symm) := by
  simp [ArtinGalois.Fam.hp, ReciprocalRootPolynomial, Multiset.map_map]

theorem hp_pow (B : ArtinGalois.Fam.Base) (a : Multiset ℂ) (f : ℕ) :
    ArtinGalois.Fam.hp B (a.map (· ^ f)) = ReciprocalRootPolynomial ((a.map B.iC.symm).map (· ^ f)) := by
  simp [ArtinGalois.Fam.hp, ReciprocalRootPolynomial, Multiset.map_map, map_pow]

theorem reciprocalRootPolynomial_coeff_mem (S : Subring (DworkFamily.St.Ql p)) (s : Multiset (DworkFamily.St.Ql p)) (hs : ∀ b ∈ s, b ∈ S) (j : ℕ) :
    (ReciprocalRootPolynomial s).coeff j ∈ S := by
  have hl : ReciprocalRootPolynomial s ∈ Polynomial.lifts S.subtype := by
    rw [Polynomial.lifts_iff_liftsRing]
    refine Subring.multiset_prod_mem _ _ fun q hq => ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hq
    refine Subring.sub_mem _ (Subring.one_mem _) (Subring.mul_mem _ ?_ ?_)
    · rw [← Polynomial.lifts_iff_liftsRing]
      exact ⟨C ⟨b, hs b hb⟩, by simp⟩
    · rw [← Polynomial.lifts_iff_liftsRing]
      exact Polynomial.X_mem_lifts _
  obtain ⟨x, hx⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hl j
  rw [← hx]
  exact x.2

theorem reciprocalRootPolynomial_coeff_zero (s : Multiset (DworkFamily.St.Ql p)) : (ReciprocalRootPolynomial s).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ReciprocalRootPolynomial, Polynomial.eval_multiset_prod]
  simp

theorem reciprocalRootPolynomial_natDegree_le (s : Multiset (DworkFamily.St.Ql p)) : (ReciprocalRootPolynomial s).natDegree ≤ Multiset.card s := by
  refine (Polynomial.natDegree_multiset_prod_le _).trans ?_
  rw [Multiset.map_map]
  calc (s.map (natDegree ∘ fun b => (1 : (DworkFamily.St.Ql p)[X]) - C b * X)).sum ≤ (s.map fun _ => 1).sum :=
        Multiset.sum_map_le_sum_map _ _ fun b _ => by
          show natDegree ((1 : (DworkFamily.St.Ql p)[X]) - C b * X) ≤ 1
          compute_degree
    _ = Multiset.card s := by simp

theorem reciprocalRootPolynomial_eval_inv (s : Multiset (DworkFamily.St.Ql p)) {g : DworkFamily.St.Ql p} (hg : g ∈ s) (h0 : g ≠ 0) : (ReciprocalRootPolynomial s).eval g⁻¹ = 0 := by
  rw [ReciprocalRootPolynomial, Polynomial.eval_multiset_prod]
  refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨g, hg, rfl⟩, ?_⟩)
  simp [h0]

theorem mem_integers_of_reciprocalRootPolynomial_coeff_mem (s : Multiset (DworkFamily.St.Ql p)) (hN : ∀ j, (ReciprocalRootPolynomial s).coeff j ∈ PadicAlgClosureIntegers₃ p) {g : DworkFamily.St.Ql p} (hg : g ∈ s) :
    g ∈ PadicAlgClosureIntegers₃ p := by
  by_contra hc
  rw [mem_padicAlgClosureIntegers_iff, not_le] at hc
  have h0 : g ≠ 0 := by rintro rfl; norm_num at hc
  set d := g⁻¹ with hd
  have hdn : ‖d‖ < 1 := by rw [hd, norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  have hdZ : d ∈ PadicAlgClosureIntegers₃ p := mem_padicAlgClosureIntegers_iff.2 hdn.le
  have hr := reciprocalRootPolynomial_eval_inv s hg h0
  rw [← hd, Polynomial.eval_eq_sum_range, Finset.sum_range_succ', reciprocalRootPolynomial_coeff_zero] at hr
  set T := ∑ i ∈ Finset.range (ReciprocalRootPolynomial s).natDegree, (ReciprocalRootPolynomial s).coeff (i + 1) * d ^ (i + 1) with hT
  have hT' : T = d * ∑ i ∈ Finset.range (ReciprocalRootPolynomial s).natDegree, (ReciprocalRootPolynomial s).coeff (i + 1) * d ^ i := by
    rw [hT, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hS : ∑ i ∈ Finset.range (ReciprocalRootPolynomial s).natDegree, (ReciprocalRootPolynomial s).coeff (i + 1) * d ^ i ∈ PadicAlgClosureIntegers₃ p :=
    Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hN _) (Subring.pow_mem _ hdZ _)
  have hTn : ‖T‖ < 1 := by
    rw [hT', norm_mul]
    calc ‖d‖ * _ ≤ ‖d‖ * 1 := by gcongr; exact mem_padicAlgClosureIntegers_iff.1 hS
      _ < 1 := by simpa using hdn
  have h1 : ‖T + 1‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hTn.ne)]
    simp [hTn.le]
  rw [pow_zero, mul_one] at hr
  rw [hr] at h1
  simp at h1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem deg_inv (F : IntermediateField ℚ_[p] (DworkFamily.St.Ql p)) [FiniteDimensional ℚ_[p] F] (s : Multiset (DworkFamily.St.Ql p))
    (f : ℕ) (hf : 0 < f) (hF : ∀ j, (ReciprocalRootPolynomial (s.map (· ^ f))).coeff j ∈ F) {g : DworkFamily.St.Ql p} (hg : g ∈ s) (h0 : g ≠ 0) :
    (minpoly ℚ_[p] g⁻¹).natDegree ≤ Module.finrank ℚ_[p] F * (Multiset.card s * f) := by
  set Q := ReciprocalRootPolynomial (s.map (· ^ f)) with hQ
  have hl : Q ∈ Polynomial.lifts (algebraMap F (DworkFamily.St.Ql p)) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, hF j⟩, rfl⟩
  obtain ⟨q0, hq0⟩ := hl
  set q := q0.comp (X ^ f) with hq
  have hmq : q.map (algebraMap F (DworkFamily.St.Ql p)) = Q.comp (X ^ f) := by
    have hq0' : q0.map (algebraMap F (DworkFamily.St.Ql p)) = Q := hq0
    rw [hq, Polynomial.map_comp, hq0']; simp
  have hroot : Polynomial.aeval g⁻¹ q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmq, Polynomial.eval_comp]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rw [inv_pow]
    exact reciprocalRootPolynomial_eval_inv _ (Multiset.mem_map.2 ⟨g, hg, rfl⟩) (pow_ne_zero _ h0)
  have hc0 : (Q.comp (X ^ f)).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp [zero_pow hf.ne', ← Polynomial.coeff_zero_eq_eval_zero, hQ, reciprocalRootPolynomial_coeff_zero]
  have hq0' : q ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at hmq
    have := congrArg (fun r => Polynomial.coeff r 0) hmq
    simp [hc0] at this
  have hint : IsIntegral F g⁻¹ := (IsAlgebraic.isIntegral ⟨q, hq0', hroot⟩)
  have hdq : (minpoly F g⁻¹).natDegree ≤ Multiset.card s * f := by
    refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd F _ hroot) hq0').trans ?_
    rw [← Polynomial.natDegree_map (algebraMap F (DworkFamily.St.Ql p)), hmq]
    refine Polynomial.natDegree_comp_le.trans ?_
    have h1 := reciprocalRootPolynomial_natDegree_le (s.map (· ^ f))
    rw [Multiset.card_map] at h1
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
    exact Nat.mul_le_mul_right _ h1
  set M := IntermediateField.adjoin F ({g⁻¹} : Set (DworkFamily.St.Ql p)) with hM
  have : FiniteDimensional F M := IntermediateField.adjoin.finiteDimensional hint
  have hMr : Module.finrank F M = (minpoly F g⁻¹).natDegree := IntermediateField.adjoin.finrank hint
  have : FiniteDimensional ℚ_[p] M := Module.Finite.trans F M
  have hmem : g⁻¹ ∈ M := IntermediateField.mem_adjoin_simple_self F g⁻¹
  have : IsScalarTower ℚ_[p] M (DworkFamily.St.Ql p) := IsScalarTower.of_algebraMap_eq fun x => rfl
  have e1 : minpoly ℚ_[p] g⁻¹ = minpoly ℚ_[p] (⟨g⁻¹, hmem⟩ : M) :=
    minpoly.algebraMap_eq (A := ℚ_[p]) (B := M) (algebraMap M (DworkFamily.St.Ql p)).injective ⟨g⁻¹, hmem⟩
  rw [e1]
  refine (minpoly.natDegree_le _).trans ?_
  rw [← Module.finrank_mul_finrank ℚ_[p] F M, hMr]
  exact Nat.mul_le_mul_left _ hdq

theorem alg_main (F E0 : IntermediateField ℚ_[p] (DworkFamily.St.Ql p)) [FiniteDimensional ℚ_[p] F] (d m fb : ℕ)
    (hd : Module.finrank ℚ_[p] F * (m * fb) ≤ d) (hE0 : ∀ α : DworkFamily.St.Ql p, (minpoly ℚ_[p] α).natDegree ≤ d → α ∈ E0)
    (s : Multiset (DworkFamily.St.Ql p)) (hs : Multiset.card s ≤ m) (f : ℕ) (hf : 0 < f) (hfb : f ≤ fb)
    (hF : ∀ j, (ReciprocalRootPolynomial (s.map (· ^ f))).coeff j ∈ F) (hN : ∀ j, ‖(ReciprocalRootPolynomial (s.map (· ^ f))).coeff j‖ ≤ 1) (j : ℕ) :
    (ReciprocalRootPolynomial s).coeff j ∈ F ⊔ E0 ∧ ‖(ReciprocalRootPolynomial s).coeff j‖ ≤ 1 := by
  have hg : ∀ g ∈ s, g ∈ F ⊔ E0 ∧ g ∈ PadicAlgClosureIntegers₃ p := by
    intro g hg
    refine ⟨?_, ?_⟩
    · refine le_sup_right (a := F) ?_
      by_cases h0 : g = 0
      · rw [h0]; exact E0.zero_mem
      · have := hE0 _ ((deg_inv F s f hf hF hg h0).trans (le_trans (Nat.mul_le_mul_left _
          (Nat.mul_le_mul hs hfb)) hd))
        simpa using E0.inv_mem this
    · have h1 := mem_integers_of_reciprocalRootPolynomial_coeff_mem (s.map (· ^ f)) (fun j => mem_padicAlgClosureIntegers_iff.2 (hN j)) (Multiset.mem_map.2 ⟨g, hg, rfl⟩)
      rw [mem_padicAlgClosureIntegers_iff, norm_pow] at h1
      exact mem_padicAlgClosureIntegers_iff.2 ((pow_le_one_iff_of_nonneg (norm_nonneg _) hf.ne').1 h1)
  have := reciprocalRootPolynomial_coeff_mem ((F ⊔ E0).toSubalgebra.toSubring ⊓ PadicAlgClosureIntegers₃ p) s (fun g hg' => Subring.mem_inf.2 (hg g hg')) j
  exact ⟨(Subring.mem_inf.1 this).1, mem_padicAlgClosureIntegers_iff.1 (Subring.mem_inf.1 this).2⟩

end ArtinGaloisProofs.SatakeValueField
