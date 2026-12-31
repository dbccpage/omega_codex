import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.PairAsymptotics
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
theorem esymm_map_pow_mem (E : IntermediateField ℚ HR.Qb) (A : Multiset HR.Qb) (h : ∀ i, A.esymm i ∈ E) (m i : ℕ) : (A.map (· ^ m)).esymm i ∈ E := by
  have := isAlgebraic_rat_Qb
  have : IsAlgClosure ℚ HR.Qb := ⟨inferInstance, this⟩
  have : IsGalois ℚ HR.Qb := {}
  have es : ∀ (σ : HR.Qb ≃ₐ[ℚ] HR.Qb) (B : Multiset HR.Qb) i, σ (B.esymm i) = (B.map σ).esymm i := fun σ B i => by
    simp [Multiset.esymm, map_multiset_sum, Multiset.powersetCard_map, map_multiset_prod]
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have e : A.map σ = A := by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (A.map σ), Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [← es, fun i => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ (h i), Multiset.card_map]
    rw [← Multiset.prod_X_sub_X_eq_sum_esymm, Polynomial.roots_multiset_prod_X_sub_C]
  rw [es]
  conv_rhs => rw [← e]
  simp
theorem term_val_frobenius_eq [Fact C.p.Prime] [CharP (Cl K) C.p] {σ : Type} (T : Term C 1 σ) (n : ℕ) (x : σ → Cl K) (hx : ∀ u, Fx C n (x u)) :
    T.val n (fun u => x u ^ C.p ^ (C.f * 1)) = T.val n x := by
  have ev : ∀ m, ∀ y ∈ T.L, ∀ v : σ ⊕ Fin T.M → Cl K, MvPolynomial.eval (fun u => v u ^ C.p ^ (C.f * m)) y.2 = MvPolynomial.eval v y.2 ^ C.p ^ (C.f * m) := by
    intro m y hy v
    have c : ∀ u, y.2.coeff u ^ C.p ^ (C.f * m) = y.2.coeff u := fun u => by
      induction m with
      | zero => simp
      | succ m ih => rw [mul_add, pow_add, pow_mul (y.2.coeff u), ih]; exact (T.hL y hy).2 u
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_pow, c, ← Finset.prod_pow]
    simp only [pow_right_comm _ (C.p ^ _)]
  unfold Term.val
  congr 1
  let e := iterateFrobeniusEquiv (Cl K) C.p (C.f * 1)
  rw [← finsum_comp_equiv (Equiv.piCongrRight fun _ : Fin T.M => e.toEquiv)]
  refine finsum_congr fun z => finsum_congr_Prop (propext (forall_congr' fun i => ?_)) fun hz => ?_
  · change e (z i) ^ _ = e (z i) ↔ _
    rw [← map_pow, e.injective.eq_iff]; rfl
  congr 1
  refine List.map_congr_left fun y hy => ?_
  have a1 := ev 1 y hy (Sum.elim x z)
  have a2 := ev n y hy (Sum.elim x z)
  rw [show (fun u => Sum.elim x z u ^ C.p ^ (C.f * n)) = Sum.elim x z by ext (u | u); exacts [hx u, hz u]] at a2
  rw [show Sum.elim (fun u => x u ^ C.p ^ (C.f * 1)) ((Equiv.piCongrRight fun _ : Fin T.M => e.toEquiv) z) = fun u => Sum.elim x z u ^ C.p ^ (C.f * 1) by ext (u | u) <;> rfl, a1]
  congr 1
  generalize MvPolynomial.eval (Sum.elim x z) y.2 = w at a2
  have b1 := Finset.sum_range_add (fun i => WittVector.teichmuller C.p (w ^ C.p ^ i)) (C.f * 1) (C.f * n)
  have b2 := Finset.sum_range_add (fun i => WittVector.teichmuller C.p (w ^ C.p ^ i)) (C.f * n) (C.f * 1)
  simp only [pow_add, pow_mul w, ← a2] at b1 b2
  rw [add_comm, b2, add_comm] at b1
  exact (add_left_cancel b1).symm
theorem apply_th_pair_eq_of_RP [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S) (av : PointsAndPlaces l ka C S) {g} (hg : IsFiniteSumOfTermsOnPoints C S 1 2 g) {n} (hn : 1 ≤ n) {x y} (hx : x ∈ RationalChartPoints C S n) (hy : y ∈ RationalChartPoints C S n) :
    g n ![th C 1 x, th C 1 y] = g n ![x, y] := by
  have := h.2.2.1
  have := Fintype.ofFinite ka
  have : CharP ka C.p := charP_of_card_eq_prime_pow (by rw [← h.2.1, Nat.card_eq_fintype_card])
  have : CharP K C.p := charP_of_injective_algebraMap (algebraMap ka K).injective _
  obtain ⟨L, hL⟩ := hg
  rw [hL n hn (one_dvd _) _ (by simp [frobeniusTwist_mem_rationalChartPoints av hn hx, frobeniusTwist_mem_rationalChartPoints av hn hy]), hL n hn (one_dvd _) _ (by simp [hx, hy])]
  congr 1
  refine List.map_congr_left fun T _ => ?_
  rw [← term_val_frobenius_eq T n (fun u => ![x, y] u.1 u.2) (by rintro ⟨a, i⟩; fin_cases a; exacts [hx.2 i, hy.2 i])]
  congr 1
  ext ⟨a, i⟩; fin_cases a <;> rfl
end PadicSections.G.FunctionFieldLanglands
