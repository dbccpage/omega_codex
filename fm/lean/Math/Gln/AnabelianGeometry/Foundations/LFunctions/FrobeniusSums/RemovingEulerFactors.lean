import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.CoverConductors
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RemovingEulerFactors
open HE HR CosetSums LocalFrobenius BrauerInductionTensorProduct TwistingFormula CoverConductors FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
variable {l p : ℕ} [Fact l.Prime] {K ka' K' : Type} [Field K] [Field ka'] [Field K'] [Algebra ka' K'] {H : Subgroup (GK K)} {χ : GK K → PadicAlgClosure₃ l}
  {j : Cl K' ≃+* Cl K} {i : GK K' ≃ₜ* H} {r : ℕ} {b : B.HPlace ka' K' ≃ {o : PlaceOrbitQuotient H // o.out ≠ ⊤}} {pi : B.HPlace ka' K' → K'ˣ}
  {M T : Finset (B.HPlace ka' K')} {ch : Ide ka' K' →* (PadicAlgClosure₃ l)ˣ} {Z : ValuationSubringSet K}
theorem exists_multiset_powerSum_nth_roots (h0 : F0) (hr : 1 ≤ r) (A : Multiset (PadicAlgClosure₃ l)) (hA : ∀ b ∈ A, ‖b‖ = 1) : ∃ B : Multiset (PadicAlgClosure₃ l), (∀ b ∈ B, ‖b‖ = 1) ∧ B.card = r * A.card ∧
    ∀ n, psm B n = if r ∣ n then r * psm A (n / r) else 0 := by
  obtain ⟨f1, -, f2⟩ := h0 l r hr
  have z : 0 ∉ A := fun h => by simpa using hA 0 h
  obtain ⟨B, c1, c2⟩ := f1 A z
  obtain ⟨c0, c3, c4, -⟩ := f2 A B z c1 c2
  refine ⟨B, fun b hb => ?_, c0, c4⟩
  have := hA _ ((c3 b).1 hb)
  rwa [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt hr)] at this
theorem lift {J} (h : IsOpenKernelRepresentation H J (o1 χ)) : ∃ μ : GK K → PadicAlgClosureIntegers₅ l, IsOpenKernelRepresentation H J (o1 μ) ∧ ∀ g ∈ H, up _ μ g = χ g := by
  obtain ⟨a, a0, ha⟩ := ord h
  choose! μ e using fun g (hg : g ∈ H) => show ∃ z : PadicAlgClosureIntegers₅ l, z.1 = χ g from
    ⟨⟨χ g, IsIntegral.of_pow (Nat.pos_of_ne_zero a0) (ha g hg ▸ isIntegral_one)⟩, rfl⟩
  have m := isMultiplicativeOn_rankOne_iff.1 h.1
  obtain ⟨N, n1, n2, -, n3, n4⟩ := ker h
  exact ⟨μ, isOpenKernelRepresentation_of_trivial_on ⟨isMultiplicativeOn_rankOne_iff.2 ⟨Subtype.ext ((e _ H.one_mem).trans m.1), fun x a y b => Subtype.ext (by
    rw [e _ (H.mul_mem a b), m.2 x a y b, ← e x a, ← e y b]; rfl)⟩, fun g hg => o1_one.2 (Subtype.ext ((e g (n2 hg)).trans (o1_one.1 (n3.2 g hg))))⟩
    n2 n1 fun g a b => n4 g a (h.2.2 g a b), e⟩
variable (b) in
theorem fa {A : Type} [AddCommMonoid A] (G : PlaceOrbitQuotient H → A) (h : ∀ o : PlaceOrbitQuotient H, o.out = ⊤ → G o = 0) : ∑ᶠ o, G o = ∑ᶠ x, G (b x).1 := by
  rw [finsum_comp_equiv b (f := fun y => G y.1), finsum_subtype_eq_finsum_cond]
  exact finsum_congr fun o => by by_cases e : o.out = ⊤ <;> simp [e, h]
variable (D : CoverFieldWithUniformizers l p H j i r b pi)
include D
theorem frobenius_sum_eq_ite_dvd (h : IsMultiplicativeOn₄ H (o1 χ)) (hr : 1 ≤ r) (hM : ∀ x, x ∈ M ↔ below (b x).1.out ∈ Z)
    (hR : MatchesFrobeniusOffPlaces p b pi M ch χ) (n : ℕ) : sn p H Z χ n = if r ∣ n then r * tS pi M (fun _ => 1) ch (n / r) else 0 := by
  have m := isMultiplicativeOn_rankOne_iff.1 h
  have pw : ∀ g ∈ H, ∀ k, χ (g ^ k) = χ g ^ k := fun g hg k => by
    induction k with
    | zero => simp [m.1]
    | succ k ih => rw [pow_succ, m.2 _ (H.pow_mem hg k) _ hg, ih, pow_succ]
  refine (fa b _ fun o e => finsum_eq_if.trans (if_neg fun a => a.1.1 e)).trans ?_
  show ∑ᶠ (x) (_ : IsPlaceOff Z (b x).1.out ∧ dg p H (b x).1.out ∣ n), dg p H (b x).1.out * χ ((fr p H (b x).1.out)⁻¹ ^ (n / dg p H (b x).1.out)) = _
  simp only [D.dg, finsum_eq_if]
  split_ifs with e
  · obtain ⟨n, rfl⟩ := e
    rw [tS, mul_finsum, Nat.mul_div_cancel_left _ hr]
    refine finsum_congr fun x => ?_
    rw [pw _ (H.inv_mem (fm D x)), Nat.mul_div_mul_left _ _ hr, finsum_eq_if]
    by_cases hx : x ∈ M
    · simp [hx, IsPlaceOff, ← hM]
    · simp [hx, IsPlaceOff, ← hM, (b x).2, Nat.mul_dvd_mul_iff_left hr, hR x hx, mul_assoc]
  · exact finsum_eq_zero_of_forall_eq_zero fun x => if_neg fun a => e (dvd_of_mul_right_dvd a.2)
theorem eul (h0 : F0) (hr : 1 ≤ r) (h : M ⊆ T) (hc : ∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1) : ∃ R : Multiset (PadicAlgClosure₃ l), (∀ b ∈ R, ‖b‖ = 1) ∧ R.card = ∑ x ∈ T \ M, x.deg ∧
    ∀ m, 1 ≤ m → tS pi M (fun _ => 1) ch m = tS pi T (fun _ => 1) ch m + psm R m := by
  obtain ⟨n, n0, hc⟩ := hc
  choose R r1 r2 r3 using fun x : B.HPlace ka' K' => exists_multiset_powerSum_nth_roots h0 (D.ba.2.2.2.2.2.2.1 x).1 {(ch (piE pi (Finsupp.single x 1)) : PadicAlgClosure₃ l)} fun y hy => by
    rw [Multiset.mem_singleton.1 hy, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) n0.ne', ← norm_pow, ← Units.val_pow_eq_pow_val, hc]; simp
  refine ⟨∑ x ∈ T \ M, R x, fun y hy => ?_, by simp [r2], fun m hm => ?_⟩
  · obtain ⟨x, -, hy⟩ := Multiset.mem_sum.1 hy
    exact r1 x y hy
  have q := (psm_and_pp_map_sum (T \ M) R id).1 m
  simp only [Multiset.map_id] at q
  have F : {x : B.HPlace ka' K' | x.deg ∣ m}.Finite := ((fin D.fn (Nat.mul_pos hr hm)).preimage (f := fun x => (b x).1)
      (Subtype.val_injective.comp b.injective).injOn).subset fun x hx => ⟨(b x).2, D.dg x ▸ mul_dvd_mul_left r hx⟩
  rw [q, ← finsum_mem_finset_eq_sum, tS, tS, ← finsum_add_distrib]
  · refine finsum_congr fun x => ?_
    simp only [finsum_eq_if, r3]
    by_cases a : x ∈ M
    · simp [a, h a]
    · by_cases c : x ∈ T <;> simp [a, c, psm]
  · exact F.subset fun o ho => by_contra fun h => ho (finsum_eq_if.trans (if_neg fun a => h a.2))
  · exact (T \ M).finite_toSet.subset fun o ho => by_contra fun h => ho (finsum_eq_if.trans (if_neg h))
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RemovingEulerFactors
