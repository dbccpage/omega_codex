import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.InertiaClusterPoint
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.WittCharacterOrthogonality
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.TestFunctionIndependence
open HE TestFunctionExceptionalSet IsCompactTestForm TestFunctionFixedPoints TestFunctionOrthogonality WittVector
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} [hp : Fact C.p.Prime] {S : ValuationSubringSet K} (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem fld {n : ℕ} (hn : 1 ≤ n) : ∃ (Φ : Subfield (Cl K)) (_ : Fintype Φ), (∀ x, x ∈ Φ ↔ Fx C n x) ∧ Fintype.card Φ = C.p ^ (C.f * n) := by
  have := cK h
  have := cp (p := C.p) (K := K)
  have h0 := (Nat.mul_pos (f_pos h) hn).ne'
  let Φ := RingHom.eqLocusField (iterateFrobenius (Cl K) C.p (C.f * n)) (RingHom.id _)
  have : Finite Φ := (finite_setOf_fixed_of_one_le h hn).to_subtype
  refine ⟨Φ, Fintype.ofFinite _, fun _ => Iff.rfl, ?_⟩
  have h1 := Polynomial.card_rootSet_eq_natDegree (K := Cl K) (galois_poly_separable (K := Cl K) C.p (C.p ^ (C.f * n)) (dvd_pow_self _ h0)) (IsAlgClosed.splits _)
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ h0 h.1.one_lt] at h1
  rw [← h1]
  refine @Fintype.card_congr _ _ (_) _ (Equiv.subtypeEquivRight fun x => ?_)
  rw [Polynomial.mem_rootSet_of_ne (FiniteField.X_pow_card_pow_sub_X_ne_zero _ h0 h.1.one_lt)]
  simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]; rfl

theorem rp (S' : ValuationSubringSet K) (u v : MvPolynomial (Fin C.m) ka) (hv : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S' n, aeval z v ≠ 0)
    (χ' : AddChar (WittVector C.p (Cl K)) HR.Qb) (hχ' : ∀ w ∈ J C.p (Cl K), χ' w = 1) :
    IsFiniteSumOfTermsOnPoints C S' 1 1 fun n x => χ' (∑ i ∈ Finset.range (C.f * n), teichmuller C.p ((aeval (x 0) u / aeval (x 0) v) ^ C.p ^ i)) := by
  have := cK h
  have := cp (p := C.p) (K := K)
  obtain ⟨χ, hχ, h1⟩ := exists_char (p := C.p) (Cl K) HR.Qb
  have hq : ((C.p : HR.Qb) ^ C.f) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 h.1.ne_zero)
  let e : Fin C.m → (Fin 1 × Fin C.m) ⊕ Fin 2 := fun i => Sum.inl (0, i)
  let T : Term C 1 (Fin 1 × Fin C.m) :=
    { a := 1, ga := (Units.mk0 _ hq)⁻¹, M := 2
      L := [(χ.mulShift C.p, MvPolynomial.map (algebraMap ka _) (X (Sum.inr 0) * (X (Sum.inr 1) * rename e v - 1))),
        (χ', MvPolynomial.map (algebraMap ka _) (rename e u * X (Sum.inr 1)))]
      ha := Subring.one_mem _
      hL := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, MvPolynomial.coeff_map]
        exact ⟨⟨⟨2, fun w => by rw [AddChar.mulShift_apply, mul_smul_comm]; exact sq_smul hχ _⟩, fun _ => Fx_algebraMap h _ _⟩, ⟨2, sq_smul hχ'⟩, fun _ => Fx_algebraMap h _ _⟩ }
  refine ⟨[T], fun n hn _ x hx => ?_⟩
  obtain ⟨Φ, _, hΦ, hc⟩ := fld h hn
  have hs : ∀ G : (Fin 2 → Cl K) → HR.Qb, ∑ᶠ (z : Fin 2 → Cl K) (_ : ∀ i, Fx C n (z i)), G z = ∑ w : Φ, ∑ y : Φ, G ![y, w] := by
    intro G
    rw [← Fintype.sum_prod_type', ← finsum_eq_sum_of_fintype, ← finsum_mem_univ (fun x : Φ × Φ => G ![x.2, x.1])]
    refine (finsum_mem_eq_of_bijOn (g := G) (t := {z | ∀ i, Fx C n (z i)}) (fun x : Φ × Φ => ![x.2.1, x.1.1]) ⟨fun x _ i => ?_, fun x _ y _ e => ?_, fun z hz => ?_⟩ fun _ _ => rfl).symm
    · fin_cases i
      · exact (hΦ _).1 x.2.2
      · exact (hΦ _).1 x.1.2
    · exact Prod.ext (Subtype.ext (congrFun e 1)) (Subtype.ext (congrFun e 0))
    · exact ⟨(⟨z 1, (hΦ _).2 (hz 1)⟩, ⟨z 0, (hΦ _).2 (hz 0)⟩), trivial, by ext i; fin_cases i <;> rfl⟩
  let v' : Φ := ⟨aeval (x 0) v, (hΦ _).2 (fixed_aeval_of_fixed h (hx 0).2 v)⟩
  have hv' : v' ≠ 0 := fun e => hv n hn _ (hx 0) (congrArg Subtype.val e)
  have he : ∀ z : Fin 2 → Cl K, Sum.elim (fun u : Fin 1 × Fin C.m => x u.1 u.2) z ∘ e = x 0 := fun _ => rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Term.val, T, List.prod_cons, List.prod_nil, mul_one, eval_map, ← aeval_def, Nat.div_one, one_mul]
  rw [hs]
  have e1 : ∀ y w : Φ, aeval (Sum.elim (fun u : Fin 1 × Fin C.m => x u.1 u.2) ![y.1, w.1]) (X (Sum.inr 0) * (X (Sum.inr 1) * rename e v - 1)) = ((y * (w * v' - 1) : Φ) : Cl K) := by
    intro y w; simp [aeval_rename, he, v']
  have e2 : ∀ y w : Φ, aeval (Sum.elim (fun u : Fin 1 × Fin C.m => x u.1 u.2) ![y.1, w.1]) (rename e u * X (Sum.inr 1)) = aeval (x 0) u * w := by
    intro y w; simp [aeval_rename, he]
  simp only [e1, e2, ← Finset.sum_mul, AddChar.mulShift_apply, orth hχ h1 Φ (Nat.mul_pos (f_pos h) hn) hc]
  rw [Finset.sum_eq_single v'⁻¹, if_pos (by simp [hv']), ← mul_assoc, div_eq_mul_inv]
  · have : (((Units.mk0 _ hq)⁻¹ : HR.Qbˣ) : HR.Qb) ^ n * (C.p : HR.Qb) ^ (C.f * n) = 1 := by
      rw [pow_mul, ← mul_pow]; simp [hq]
    rw [this, one_mul]; rfl
  · intro w _ hw
    rw [if_neg fun e => hw (eq_inv_of_mul_eq_one_left (sub_eq_zero.1 e)), zero_mul]
  · simp

omit h hp in
theorem indep {F ι : Type} [Field F] [Fintype ι] {b : ℕ} (x : Fin b → ι → F) (hx : Function.Injective x) (g : Fin b → F)
    (hg : ∀ φ : Fin b → Option ι, ∑ k, g k * ∏ j, (φ j).elim 1 (x k) = 0) (k : Fin b) : g k = 0 := by
  have hc : ∀ j, ∃ c : Option ι → F, (∑ o, c o * o.elim 1 (x k)) ≠ 0 ∧ (j ≠ k → (∑ o, c o * o.elim 1 (x j)) = 0) := by
    intro j
    by_cases e : j = k
    · exact ⟨Pi.single none 1, by simp [Fintype.sum_option], fun h => (h e).elim⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 (hx.ne e)
      refine ⟨fun o => o.elim (-x j i) (Pi.single i 1), ?_, fun _ => ?_⟩
      · simpa [Fintype.sum_option, Pi.single_apply, neg_add_eq_zero] using hi
      · simp [Fintype.sum_option, Pi.single_apply]
  choose c c1 c2 using hc
  have : ∑ k', g k' * ∏ j, ∑ o, c j o * o.elim 1 (x k') = 0 := by
    simp only [Finset.prod_univ_sum, Finset.mul_sum, Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun φ _ => ?_
    simp only [mul_left_comm (g _), ← Finset.mul_sum, hg, mul_zero]
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [Finset.prod_eq_zero (Finset.mem_univ j) (c2 j hj), mul_zero]) (by simp)] at this
  exact (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun j _ => c1 j)
end PadicSections.G.FunctionFieldLanglands.TestFunctionIndependence
