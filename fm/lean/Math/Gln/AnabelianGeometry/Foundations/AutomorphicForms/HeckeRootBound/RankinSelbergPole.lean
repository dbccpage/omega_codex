import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.WhittakerBound
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
open Cv
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
open B2
theorem deg_add (D D' : B.HDiv ka K) : (D + D').deg = D.deg + D'.deg := Finsupp.sum_add_index' (by simp) (by simp [add_mul])
theorem deg_single (V : P ka K) (n : ℤ) : B.HDiv.deg (Finsupp.single V n) = n * V.deg := Finsupp.sum_single_index (by simp)
theorem modulus_degree_add₂ (a b : Fin (k + 1) → B.HDiv ka K) : de (a + b) = de a + de b := by
  simp [de, deg_add, mul_add, Finset.sum_add_distrib]
theorem partial_divisor_sum_add (a b : Fin k → B.HDiv ka K) : hd (a + b) k = hd a k + hd b k := by
  simp [hd, deg_add, Finset.sum_add_distrib]
theorem de_eq_sum_single (a : Fin (k + 1) → B.HDiv ka K) (T : Finset (P ka K)) (h : ∀ i, (a i).support ⊆ T) : de a = ∑ V ∈ T, de fun i => Finsupp.single V (a i V) := by
  simp only [de, deg_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, B.HDiv.deg, Finsupp.sum_of_support_subset _ (h i) _ (by simp)]
theorem torus_element_add (pi : P ka K → Kˣ) (a b : Fin k → B.HDiv ka K) : tp pi (a + b) = tp pi a * tp pi b := funext fun _ => diagonalPow_add _ _ _
theorem isSch_map {R R' : Type} [Field R] [Field R'] (e : R →+* R') {A : Multiset R} {s : (Fin k → ℤ) → R} (h : SymmetricFunctionAlgebra.IsSch A s) : SymmetricFunctionAlgebra.IsSch (A.map e) (e ∘ s) := by
  refine ⟨by simp [h.1], fun a ha => by simp [h.2.1 a ha], fun a ha j => ?_⟩
  have := congrArg e (h.2.2 a ha j)
  rw [map_sum, map_mul] at this
  refine this.trans ?_
  congr 1
  simp [Multiset.esymm, map_multiset_sum, Multiset.powersetCard_map, map_multiset_prod]
theorem norm_finsum {ι : Type} (p : ι → Prop) (f : ι → ℂ) : ∃ X : Finset ι, (∀ a ∈ X, p a) ∧ ‖∑ᶠ (a) (_ : p a), f a‖ ≤ ∑ a ∈ X, ‖f a‖ := by
  by_cases h : ({a | p a} ∩ Function.support f).Finite
  · refine ⟨h.toFinset, fun a ha => (h.mem_toFinset.1 ha).1, ?_⟩
    rw [finsum_cond_eq_sum_of_cond_iff f (t := h.toFinset) (fun hx => by simp [hx])]
    exact norm_sum_le _ _
  · refine ⟨∅, by simp, ?_⟩
    have := finsum_mem_eq_zero_of_infinite h
    simp only [Set.mem_setOf_eq] at this
    simp [this]
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka ℂ} {pi : P ka K → Kˣ} {sq : ℂ}
theorem WhittakerTranslateFrame.whittaker_mul_tp_on_finset_eq_prod_mul (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S N A} {φ W : Fam ka K (k + 1) → ℂ} (h1 : IsHeckeEigenOffSet sq S N φ A) (hW : IsWhittakerFunction₂ om ψ φ W) (s : P ka K → (Fin (k + 1) → ℤ) → ℂ)
    (hs : ∀ V, V ∉ S → SymmetricFunctionAlgebra.IsSch (A V) (s V)) (g : Fam ka K (k + 1)) (ag : IsAdelicFamily g) (hg : ∀ V, V ∉ S → g V = tp pi (t0 k K0) V) (a : Fin (k + 1) → B.HDiv ka K)
    (T : Finset (P ka K)) (hT : ∀ V ∈ T, V ∉ S) : W (g * fun V => if V ∈ T then tp pi a V else 1) =
      sq ^ (-∑ V ∈ T, de fun i => Finsupp.single V (a i V)) * (∏ V ∈ T, s V fun i => a i V) * W g := by
  induction T using Finset.induction_on with
  | empty => simp [← Pi.one_def]
  | insert V T hV ih =>
    have hS := hT V (Finset.mem_insert_self _ _)
    have e : (fun U => if U ∈ insert V T then tp pi a U else 1) = (fun U => if U ∈ T then tp pi a U else 1) * Pi.mulSingle V (Lo.pw (pi V) fun i => a i V) := by
      ext1 U
      by_cases h : U = V
      · subst h; simp [hV, tp]
      · simp [h]
    rw [e, ← mul_assoc, E.p.sw ka K ℂ gen K0 om ψ k E.fr sq S N φ W A pi E.sq E.un h1 hW V hS _ (hs V hS) _ _
      (ad_mul ag (ad_off T fun U hU => if_neg hU)) (by simp [hV, hg V hS]), ih fun U hU => hT U (Finset.mem_insert_of_mem hU),
      Finset.sum_insert hV, Finset.prod_insert hV, neg_add, zpow_add₀ E.sq_ne]
    ring
theorem WhittakerTranslateFrame.whittaker_norm_sq_eq_mul_finprod (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S N A} {φ W : Fam ka K (k + 1) → ℂ} (h1 : IsHeckeEigenOffSet sq S N φ A) (hW : IsWhittakerFunction₂ om ψ φ W) (s : P ka K → (Fin (k + 1) → ℤ) → ℂ)
    (hs : ∀ V, V ∉ S → SymmetricFunctionAlgebra.IsSch (A V) (s V)) (b : Fin (k + 1) → B.HDiv ka K) (hb : ∀ V, V ∉ S → tp pi b V = tp pi (t0 k K0) V) (a : Fin (k + 1) → B.HDiv ka K)
    (ha : ∀ i, Off S (a i)) : (Nat.card ka : ℝ) ^ de (b + a) * ‖W (tp pi (b + a))‖ ^ 2 = (Nat.card ka : ℝ) ^ de b * ‖W (tp pi b)‖ ^ 2 *
      ‖∏ᶠ (V) (_ : V ∉ S), s V (fun i => a i V) * (starRingEnd ℂ) (s V fun i => a i V)‖ := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (P ka K), ∀ V, V ∉ T ↔ (fun i => a i V) = 0 := ⟨Finset.univ.biUnion fun i => (a i).support, fun V => by simp [funext_iff]⟩
  have hS : ∀ V ∈ T, V ∉ S := fun V h h' => (hT V).2 (funext fun i => (ha i).2 V h') h
  have e : tp pi a = fun V => if V ∈ T then tp pi a V else 1 := by
    ext1 V
    split_ifs with h
    · rfl
    · rw [tp, (hT V).1 h, diagonalPow_zero₂]
  have e2 : ∏ᶠ (V) (_ : V ∉ S), s V (fun i => a i V) * (starRingEnd ℂ) (s V fun i => a i V) = ∏ V ∈ T, s V (fun i => a i V) * (starRingEnd ℂ) (s V fun i => a i V) := by
    refine finprod_cond_eq_prod_of_cond_iff _ fun {V} h => ⟨fun h' => ?_, hS V⟩
    by_contra h2
    rw [(hT V).1 h2, (hs V h').1] at h
    simp at h
  have hq : (Nat.card ka : ℝ) = ‖sq‖ ^ 2 := by rw [← norm_pow, E.sq]; simp
  have h0 : ‖sq‖ ≠ 0 := by simpa using E.sq_ne
  rw [torus_element_add, e, E.whittaker_mul_tp_on_finset_eq_prod_mul h1 hW s hs _ (isAdelicFamily_tp b) hb a T hS, ← de_eq_sum_single a T (fun i V hV => by
    by_contra h; exact Finsupp.mem_support_iff.1 hV (congrFun ((hT V).1 h) i)), e2, modulus_degree_add₂, Finset.prod_mul_distrib, ← map_prod, hq, zpow_add₀ (pow_ne_zero _ h0)]
  simp only [norm_mul, norm_zpow, Complex.norm_conj, _root_.zpow_neg, norm_inv]
  rw [show (‖sq‖ ^ 2) ^ de a = (‖sq‖ ^ de a) ^ 2 by rw [pow_two, mul_zpow, pow_two]]
  have := zpow_ne_zero (de a) h0
  field_simp
theorem WhittakerTranslateFrame.exists_LS_mul_inv_recurrence_eq_const (E : WhittakerTranslateFrame gen K0 om ψ pi sq) {S} {A : Sat ka K ℂ} (hS : S.Nonempty) (hc : Cusp k sq (sS S) A) :
    ∃ (Q : ℕ → ℂ) (r n₁ : ℕ) (c : ℂ), c ≠ 0 ∧ ∀ n, n₁ ≤ n → ∑ i ∈ Finset.range (r + 1), Q i * (PartialLSeriesCoeff S (A.mul A.inv) (n - i) / (Nat.card ka : ℂ) ^ (n - i)) = c := by
  obtain ⟨B, B', h1, -, h3, h4⟩ := E.p.r3 ka K ℂ gen K0 om ψ k E.fr sq S A E.sq hS hc k A hc
  obtain ⟨e0, e1⟩ := E.p.e1 ka K ℂ gen K0 om ψ k E.fr S (A.mul A.inv)
  have hq : sq ^ 2 ∈ B' := by simpa using (h4 1).2 fun V _ => by simp [Sat.tw]
  have e2 : (PowerSeries.mk fun n => if n = 0 then 0 else (A.mul A.inv).sn (sS S) n) = pB B' - pB B := by
    ext n
    simp only [pB, map_sub, PowerSeries.coeff_mk]
    split_ifs with h
    · simp
    · exact h1.2 n (by omega)
  rw [e2] at e1
  have := pole _ B B' _ (pow_ne_zero 2 E.sq_ne) hq (h3 _ hq) (mul_eB_eq_eB_of_X_mul_derivative_eq _ B B' (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, e0]) e1)
  simpa only [PowerSeries.coeff_mk, E.sq] using this
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
