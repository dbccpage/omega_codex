import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeParameterCrudeBound₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

theorem root_bound (a : Multiset ℂ) (E : ℝ) (hE : ∀ i ≤ a.card, ‖a.esymm i‖ ≤ E) (z : ℂ) (hz : z ∈ a) (h1 : 1 ≤ ‖z‖) :
    ‖z‖ ≤ a.card * E := by
  have h := congrArg (Polynomial.eval z) (Multiset.prod_X_sub_X_eq_sum_esymm a)
  have h0 : Polynomial.eval z (a.map fun t => Polynomial.X - Polynomial.C t).prod = 0 := by
    rw [Polynomial.eval_multiset_prod]
    apply Multiset.prod_eq_zero
    simp only [Multiset.mem_map]
    exact ⟨_, ⟨z, hz, rfl⟩, by simp⟩
  rw [h0, Polynomial.eval_finsetSum, Finset.sum_range_succ'] at h
  have e0 : a.esymm 0 = 1 := by simp [Multiset.esymm]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, pow_zero, one_mul, e0, Nat.sub_zero] at h
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 (Nat.zero_le _))
  have hpos : 0 < a.card := Multiset.card_pos_iff_exists_mem.2 ⟨z, hz⟩
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans_le h1
  have h2 : z ^ a.card = -∑ j ∈ Finset.range a.card, (-1) ^ (j + 1) * (a.esymm (j + 1) * z ^ (a.card - (j + 1))) := by
    linear_combination -h
  have h3 : ‖z‖ ^ a.card ≤ a.card * (E * ‖z‖ ^ (a.card - 1)) := by
    rw [← norm_pow, h2, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (E * ‖z‖ ^ (a.card - 1)) fun j hj => ?_).trans (by simp)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hj' := Finset.mem_range.1 hj
    exact mul_le_mul (hE _ hj') (pow_le_pow_right₀ h1 (by omega)) (by positivity) hE0
  have h4 : ‖z‖ ^ a.card = ‖z‖ * ‖z‖ ^ (a.card - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [h4, ← mul_assoc] at h3
  exact le_of_mul_le_mul_right h3 (by positivity)

theorem sup_bound {X : Type} (φ : X → ℂ) (hne : φ ≠ 0) (hb : ∃ C, ∀ g, ‖φ g‖ ≤ C) (K N : ℝ) (hN : 0 ≤ N)
    (h : ∀ C, (∀ g, ‖φ g‖ ≤ C) → ∀ g, K * ‖φ g‖ ≤ N * C) : K ≤ N := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨C, hC⟩ := hb
  have bdd : BddAbove (Set.range fun g => ‖φ g‖) := ⟨C, by rintro _ ⟨g, rfl⟩; exact hC g⟩
  have hs : ∀ g, ‖φ g‖ ≤ ⨆ g, ‖φ g‖ := le_ciSup bdd
  obtain ⟨g0, hg0⟩ : ∃ g, φ g ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have spos : 0 < ⨆ g, ‖φ g‖ := (norm_pos_iff.2 hg0).trans_le (hs g0)
  have Kpos : 0 < K := hN.trans_lt hlt
  have h5 : (⨆ g, ‖φ g‖) ≤ N * (⨆ g, ‖φ g‖) / K := by
    have : Nonempty X := ⟨g0⟩
    exact ciSup_le fun g => by rw [le_div_iff₀ Kpos, mul_comm]; exact h _ hs g
  rw [le_div_iff₀ Kpos] at h5
  nlinarith

variable {k : Type} [Field k] [NumberField k]

theorem hecke_bound (hcos : SymmetricFunctions.St_cos) (v : Pl k) (hq : 1 ≤ q v) (n i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ n)
    (φ : G k n → ℂ) (C : ℝ) (hC : ∀ g, ‖φ g‖ ≤ C) (g : G k n) :
    ‖hecke v (blockScalarDiagonal i ϖ) φ g‖ ≤ (2 ^ n * q v ^ (n ^ 2)) * C := by
  obtain ⟨U, hU, hbij⟩ := hcos k v n i ϖ hϖ hi
  set T : Finset (Finset (Fin n) × GL (Fin n) (v.adicCompletion k)) :=
    (Finset.powersetCard i Finset.univ).biUnion fun I => (U I).image fun u => (I, u) with hTd
  have hT : (T : Set _) = {x : Finset (Fin n) × GL (Fin n) (v.adicCompletion k) | x.1.card = i ∧ x.2 ∈ U x.1} := by
    ext ⟨I, u⟩
    simp only [hTd, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe,
      Finset.mem_powersetCard, Prod.mk.injEq, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨J, ⟨_, hJ⟩, w, hw, rfl, rfl⟩; exact ⟨hJ, hw⟩
    · rintro ⟨h1, h2⟩; exact ⟨I, ⟨Finset.subset_univ _, h1⟩, u, h2, rfl, rfl⟩
  have himg := hbij.image_eq
  rw [← hT, ← Finset.coe_image] at himg
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC g)
  unfold hecke
  rw [← himg, finsum_mem_coe_finset]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun _ _ => hC _).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hC0
  have c1 : ((Finset.image (fun x : Finset (Fin n) × GL (Fin n) (v.adicCompletion k) =>
      ((x.2 * dg fun j => if j ∈ x.1 then ϖ else 1 : GL (Fin n) _) : _ ⧸ KO v n)) T).card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  have c2 : (T.card : ℝ) ≤ ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)), ((U I).card : ℝ) := by
    have : T.card ≤ ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)), (U I).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun I _ => Finset.card_image_le)
    exact_mod_cast this
  have c3 : ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)), ((U I).card : ℝ) ≤ 2 ^ n * q v ^ (n ^ 2) := by
    refine (Finset.sum_le_card_nsmul _ _ (q v ^ (n ^ 2)) fun I _ => ?_).trans ?_
    · rw [(hU I).1]
      refine pow_le_pow_right₀ hq ((Finset.card_filter_le _ _).trans ?_)
      simp [sq]
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (Finset.powersetCard i (Finset.univ : Finset (Fin n))).card ≤ 2 ^ n := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; exact Nat.choose_le_two_pow _ _
      exact_mod_cast this
  exact c1.trans (c2.trans c3)

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → SymmetricFunctions.St_cos → RankinSelbergIntegrals.SatakeParameterPowerBound := by
  intro hq1 hpl hcos n
  refine ⟨((n ^ 2 + 2 * n : ℕ) : ℝ), fun k _ _ f v a hn hS z hz => ?_⟩
  subst hn
  rw [Real.rpow_natCast]
  obtain ⟨ϖ, hϖ⟩ := (hpl k f.n v).1
  have q2 : 2 ≤ q v := (hq1 k).1 v
  have q1 : 1 ≤ q v := by linarith
  have hE : ∀ i ≤ a.card, ‖a.esymm i‖ ≤ 2 ^ f.n * q v ^ (f.n ^ 2) := fun i hi => by
    rw [hS.1] at hi
    have s1 : 1 ≤ √(q v) := Real.one_le_sqrt.2 q1
    have s2 : (1 : ℝ) ≤ √(q v) ^ (i * (f.n - i)) := one_le_pow₀ s1
    have key : √(q v) ^ (i * (f.n - i)) * ‖a.esymm i‖ ≤ 2 ^ f.n * q v ^ (f.n ^ 2) := by
      refine sup_bound f.φ f.cusp.ne f.cusp.bdd _ _ (by positivity) fun C hC g => ?_
      have := hecke_bound hcos v q1 f.n i ϖ hϖ hi f.φ C hC g
      rw [hS.2.2 ϖ hϖ i hi g, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
      exact this
    exact (le_mul_of_one_le_left (norm_nonneg _) s2).trans key
  by_cases h1 : 1 ≤ ‖z‖
  · refine (root_bound a _ hE z hz h1).trans ?_
    rw [hS.1]
    have a1 : (f.n : ℝ) ≤ q v ^ f.n := by
      have : (f.n : ℝ) ≤ 2 ^ f.n := by exact_mod_cast Nat.lt_two_pow_self.le
      exact this.trans (pow_le_pow_left₀ (by norm_num) q2 _)
    have a2 : (2 : ℝ) ^ f.n ≤ q v ^ f.n := pow_le_pow_left₀ (by norm_num) q2 _
    calc (f.n : ℝ) * (2 ^ f.n * q v ^ (f.n ^ 2)) ≤ q v ^ f.n * (q v ^ f.n * q v ^ (f.n ^ 2)) := by gcongr
      _ = q v ^ (f.n ^ 2 + 2 * f.n) := by rw [← pow_add, ← pow_add]; congr 1; ring
  · exact (not_le.1 h1).le.trans (one_le_pow₀ q1)

end GeneralLinearForms.Proofs₂.SatakeParameterCrudeBound₂
