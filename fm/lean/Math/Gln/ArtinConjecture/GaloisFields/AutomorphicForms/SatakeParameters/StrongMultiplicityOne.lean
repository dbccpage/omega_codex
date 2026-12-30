import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StrongMultiplicityOnePairs
open ArtinGalois.Pair
variable {F : Type} [Field F] [NumberField F]

theorem one_le_q (v : RamanujanSelberg.Pl F) : (1 : ℝ) ≤ RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem bd_mono {a : Dat F} {t t' : ℝ} (h : t' ≤ t) (ha : Bd t a) : Bd t' a := by
  obtain ⟨C, hC⟩ := ha
  refine ⟨max C 0, fun v m hm => (hC v m hm).trans ?_⟩
  refine mul_le_mul (le_max_left _ _) ?_ (Real.rpow_nonneg (zero_le_one.trans (one_le_q v)) _) (le_max_right _ _)
  exact Real.rpow_le_rpow_of_exponent_le (one_le_q v)
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m))

theorem bd_zero : Bd (F := F) 1 0 := ⟨0, fun v m _ => by simp⟩

theorem bd_sum {ι : Type} [Fintype ι] (a : ι → Dat F) (c : ι → ℂ) (t : ℝ) (h : ∀ i, Bd t (a i)) :
    Bd t (fun v m => ∑ i, c i * a i v m) := by
  choose C hC using h
  refine ⟨∑ i, ‖c i‖ * C i, fun v m hm => ?_⟩
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC i v m hm) (norm_nonneg _)

theorem term_sum {ι : Type} [Fintype ι] (a : ι → Dat F) (c : ι → ℂ) (b : Dat F) (z : ℂ)
    (p : RamanujanSelberg.Pl F × ℕ) :
    term (fun v m => ∑ i, c i * a i v m) b z p = ∑ i, c i * term (a i) b z p := by
  unfold term
  rw [Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem term_swap (a b : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) :
    ‖term a b z p‖ = ‖term b a z p‖ := by
  simp only [term, norm_div, norm_mul, norm_star]
  ring

theorem norm_term_le (a b : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) :
    ‖term a b z p‖ ≤ ‖term a a z p‖ + ‖term b b z p‖ := by
  simp only [term, norm_div, norm_mul, norm_star]
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  nlinarith [sq_nonneg (‖a p.1 (p.2 + 1)‖ - ‖b p.1 (p.2 + 1)‖),
    norm_nonneg (a p.1 (p.2 + 1)), norm_nonneg (b p.1 (p.2 + 1))]

theorem summable_pair {a b : Dat F} (ha : Conv a) (hb : Conv b) {x : ℝ} (hx : 0 < x) :
    Summable (term a b (x : ℂ)) :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le a b _)
    ((ha x hx).add (hb x hx))

theorem conv_sum {ι : Type} [Fintype ι] (a : ι → Dat F) (c : ι → ℂ) (h : ∀ i, Conv (a i)) :
    Conv (fun v m => ∑ i, c i * a i v m) := by
  intro x hx
  set A : Dat F := fun v m => ∑ i, c i * a i v m with hA
  refine Summable.of_nonneg_of_le (f := fun p => ∑ i, ‖c i‖ * ∑ j, ‖c j‖ *
    (‖term (a j) (a j) (x : ℂ) p‖ + ‖term (a i) (a i) (x : ℂ) p‖))
    (fun _ => norm_nonneg _) (fun p => ?_) ?_
  · rw [show term A A (x : ℂ) p = ∑ i, c i * term (a i) A (x : ℂ) p from term_sum a c A _ p]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, term_swap,
      show term A (a i) (x : ℂ) p = ∑ j, c j * term (a j) (a i) (x : ℂ) p from term_sum a c _ _ p]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_term_le _ _ _ _) (norm_nonneg _)
  · exact summable_sum fun i _ => (summable_sum fun j _ =>
      ((h j x hx).add (h i x hx)).mul_left _).mul_left _

theorem pair_sum {ι : Type} [Fintype ι] (a : ι → Dat F) (c d : ι → ℂ) (b : Dat F) (hb : Conv b)
    (h : ∀ i, Pair (a i) b (d i)) :
    Pair (fun v m => ∑ i, c i * a i v m) b (∑ i, c i * d i) := by
  refine ⟨conv_sum a c fun i => (h i).1, hb, ?_⟩
  refine (tendsto_finsetSum Finset.univ fun i _ => ((h i).2.2).const_mul (c i)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (0 : ℝ) < x := hx
  simp only [Z, term_sum]
  rw [Summable.tsum_finsetSum fun i _ => (summable_pair (h i).1 hb hx').mul_left (c i),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_mul_left, mul_div_assoc]

theorem pair_zero {b : Dat F} {c : ℂ} (h : Pair 0 b c) : c = 0 := by
  refine tendsto_nhds_unique h.2.2 (tendsto_const_nhds.congr fun x => ?_)
  simp [Z, term]

end ArtinGaloisProofs.StrongMultiplicityOnePairs

open ArtinGalois.Pair in
theorem ArtinGalois.EN.strongMultiplicityOneReduction_holds : ArtinGalois.EN.StrongMultiplicityOneReduction := by
  intro hO hL hA F _ _ r f c hS hAE i
  have hb : ∀ j, ∃ t : ℝ, 0 < t ∧ Bd t (cuspFormDatum (f j)) := fun j => hL F (f j) (hS j)
  choose t ht hbd using hb
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i, Finset.mem_univ i⟩
  set T := min 1 (Finset.univ.inf' hne t)
  have hT : 0 < T := lt_min one_pos ((Finset.lt_inf'_iff hne).2 fun j _ => ht j)
  have hTb : ∀ j, Bd T (cuspFormDatum (f j)) := fun j =>
    ArtinGaloisProofs.StrongMultiplicityOnePairs.bd_mono ((min_le_right _ _).trans (Finset.inf'_le t (Finset.mem_univ j))) (hbd j)
  have hP := ArtinGaloisProofs.StrongMultiplicityOnePairs.pair_sum (fun j => cuspFormDatum (f j)) c _ (cuspFormDatum (f i))
    (hO F (f i) (f i) (hS i) (hS i)).2.1 fun j => (hO F (f j) (f i) (hS j) (hS i)).2
  have h0 := ArtinGaloisProofs.StrongMultiplicityOnePairs.pair_zero ((hA F F).2.2.2.2 _ 0 (cuspFormDatum (f i)) _ T hT
    (ArtinGaloisProofs.StrongMultiplicityOnePairs.bd_sum _ c T hTb) (ArtinGaloisProofs.StrongMultiplicityOnePairs.bd_mono (min_le_left _ _) ArtinGaloisProofs.StrongMultiplicityOnePairs.bd_zero)
    (hTb i) hAE hP)
  rw [← h0, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : Near (f i) (f j) ↔ Near (f j) (f i) := by
    constructor <;> intro h <;> filter_upwards [h] with v hv m hm <;> exact (hv m hm).symm
  by_cases h : Near (f i) (f j)
  · rw [if_pos h, if_pos (hs.1 h), mul_one]
  · rw [if_neg h, if_neg fun h' => h (hs.2 h'), mul_zero]
