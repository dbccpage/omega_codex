import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.RegularityDefs
namespace ArtinAllFields.EisensteinContinuation₃.ConeAux
open MvPolynomial
variable {ι R : Type} [CommRing R] {τ : ι → R}

variable (τ) in
def IsInitialForm (k : ℕ) (x : R) (P : MvPolynomial ι (R ⧸ ideal τ)) : Prop :=
  ∃ Q : MvPolynomial ι R, Q.IsHomogeneous k ∧ eval τ Q = x ∧ map (Ideal.Quotient.mk _) Q = P

variable {k l : ℕ} {x y : R} {P Q : MvPolynomial ι (R ⧸ ideal τ)}

theorem IsInitialForm.zero : IsInitialForm τ k 0 0 := ⟨0, isHomogeneous_zero _ _ _, by simp, by simp⟩

theorem IsInitialForm.add (h : IsInitialForm τ k x P) (h' : IsInitialForm τ k y Q) : IsInitialForm τ k (x + y) (P + Q) := by
  obtain ⟨P, h, rfl, rfl⟩ := h
  obtain ⟨Q, h', rfl, rfl⟩ := h'
  exact ⟨_, h.add h', by simp, by simp⟩

theorem IsInitialForm.sub (h : IsInitialForm τ k x P) (h' : IsInitialForm τ k y Q) : IsInitialForm τ k (x - y) (P - Q) := by
  obtain ⟨P, h, rfl, rfl⟩ := h
  obtain ⟨Q, h', rfl, rfl⟩ := h'
  exact ⟨_, h.sub h', by simp, by simp⟩

theorem IsInitialForm.mul (h : IsInitialForm τ k x P) (h' : IsInitialForm τ l y Q) : IsInitialForm τ (k + l) (x * y) (P * Q) := by
  obtain ⟨P, h, rfl, rfl⟩ := h
  obtain ⟨Q, h', rfl, rfl⟩ := h'
  exact ⟨_, h.mul h', by simp, by simp⟩

theorem IsInitialForm.hom (h : IsInitialForm τ k x P) : P.IsHomogeneous k := by
  obtain ⟨P, h, rfl, rfl⟩ := h
  exact h.map _

theorem IsInitialForm.mem (h : IsInitialForm τ k x P) : x ∈ ideal τ ^ k := by
  obtain ⟨P, h, e, -⟩ := h
  exact (Ideal.mem_span_pow_iff_exists_isHomogeneous _ _).2 ⟨P, h, e⟩

theorem exists_in (h : x ∈ ideal τ ^ k) : ∃ P, IsInitialForm τ k x P := by
  obtain ⟨P, h, e⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous _ _).1 h
  exact ⟨_, P, h, e, rfl⟩

theorem IsInitialForm.mem_succ (h : IsInitialForm τ k x 0) : x ∈ ideal τ ^ (k + 1) := by
  obtain ⟨P, h, rfl, e⟩ := h
  rw [P.as_sum, map_sum, pow_succ']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [← mul_one (AddMonoidAlgebra.coeff P d), ← C_mul_monomial, map_mul, eval_C]
  refine Ideal.mul_mem_mul ?_ (IsInitialForm.mem ⟨_, isWeightedHomogeneous_monomial _ _ _ (h (MvPolynomial.mem_support_iff.1 hd)), rfl, rfl⟩)
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← MvPolynomial.coeff_map, e]; rfl

variable (τ) in
structure Std (I : Ideal R) (I' : Ideal (MvPolynomial ι (R ⧸ ideal τ))) : Prop where
  down : ∀ {k x P}, IsInitialForm τ k x P → x ∈ I ⊔ ideal τ ^ (k + 1) → P ∈ I'
  lift : ∀ P ∈ I', ∀ k, ∃ x ∈ I, IsInitialForm τ k x (homogeneousComponent k P)

theorem std_bot (h : IsFrame τ) : Std τ ⊥ ⊥ where
  down := by
    rintro k x P ⟨P, hP, rfl, rfl⟩ m
    rw [Ideal.mem_bot]
    ext d
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact h.coeff k P hP (by simpa using m) d
  lift := by simp [IsInitialForm.zero]

namespace Std
variable {I : Ideal R} {I' : Ideal (MvPolynomial ι (R ⧸ ideal τ))} (S : Std τ I I')
include S

theorem up (h : IsInitialForm τ k x P) (m : P ∈ I') : x ∈ I ⊔ ideal τ ^ (k + 1) := by
  obtain ⟨y, hy, e⟩ := S.lift P m k
  have := h.sub e
  rw [homogeneousComponent_of_mem h.hom, if_pos rfl, sub_self] at this
  exact Submodule.mem_sup.2 ⟨y, hy, _, this.mem_succ, by ring⟩

theorem cancel (pr : I'.IsPrime) (h : IsInitialForm τ l y Q) (hQ : Q ∉ I') (m : x * y ∈ I ⊔ ideal τ ^ (k + l)) :
    x ∈ I ⊔ ideal τ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_right_comm] at m
    obtain ⟨i, hi, v, hv, rfl⟩ := Submodule.mem_sup.1
      (ih (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ _)) I m))
    obtain ⟨V, hV⟩ := exists_in hv
    rw [add_mul, Ideal.add_mem_iff_right _ (Ideal.mem_sup_left (I.mul_mem_right _ hi))] at m
    exact add_mem (Ideal.mem_sup_left hi) (S.up hV ((pr.mem_or_mem (S.down (hV.mul h) m)).resolve_right hQ))

theorem sup (pr : I'.IsPrime) (h : IsInitialForm τ l y Q) (hQ : Q ∉ I') :
    Std τ (Ideal.span {y} ⊔ I) (Ideal.span {Q} ⊔ I') where
  down := by
    intro k x P hx m
    rw [sup_assoc] at m
    obtain ⟨v, r, hr, rfl⟩ := Ideal.mem_span_singleton_sup.1 m
    rcases lt_or_ge k l with lt | le
    · exact Ideal.mem_sup_right (S.down hx (add_mem (Ideal.mul_mem_left _ _
        (Ideal.mem_sup_right (Ideal.pow_le_pow_right lt h.mem))) hr))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' le
    obtain ⟨i, hi, v, hv, rfl⟩ := Submodule.mem_sup.1 (S.cancel pr h hQ ((Ideal.add_mem_iff_left _
      (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ _)) I hr)).1 (Ideal.mem_sup_right hx.mem)))
    obtain ⟨V, hV⟩ := exists_in hv
    refine Ideal.mem_span_singleton_sup.2 ⟨V, _, S.down (hx.sub (hV.mul h)) ?_, by ring⟩
    rw [show (i + v) * y + r - v * y = i * y + r by ring]
    exact add_mem (Ideal.mem_sup_left (I.mul_mem_right _ hi)) hr
  lift := by
    intro P m k
    obtain ⟨V, r, hr, rfl⟩ := Ideal.mem_span_singleton_sup.1 m
    clear m
    obtain ⟨v, hv⟩ : ∃ v, IsInitialForm τ k (v * y) (homogeneousComponent k (V * Q)) := by
      induction V using MvPolynomial.induction_on' with
      | monomial d a =>
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        have := IsInitialForm.mul ⟨_, isHomogeneous_monomial (d := d) a rfl, rfl, map_monomial _ _ _⟩ h
        rw [homogeneousComponent_of_mem this.hom]
        split_ifs with e
        · exact ⟨_, e ▸ this⟩
        · exact ⟨0, by simp [IsInitialForm.zero]⟩
      | add V W hV hW =>
        obtain ⟨v, hv⟩ := hV
        obtain ⟨w, hw⟩ := hW
        exact ⟨v + w, by simpa only [add_mul, map_add] using hv.add hw⟩
    obtain ⟨x, hx, e⟩ := S.lift r hr k
    exact ⟨_, Ideal.mem_span_singleton_sup.2 ⟨v, x, hx, rfl⟩, by rw [map_add]; exact hv.add e⟩

theorem isPrime [IsNoetherianRing R] [IsLocalRing R] (ne : ideal τ ≠ ⊤) (pr : I'.IsPrime) : I.IsPrime := by
  have krull : ∀ x, (∀ k : ℕ, x ∈ I ⊔ ideal τ ^ k) → x ∈ I := fun x h => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot R,
      ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ ne, Submodule.mem_iInf]
    intro k
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.Quotient.algebraMap_eq,
      Ideal.mem_quotient_iff_mem_sup, sup_comm]
    exact h k
  refine ⟨fun h => pr.one_notMem (S.down ⟨1, isHomogeneous_one _ _, rfl, map_one _⟩ (by simp [h])),
    fun {x y} m => or_iff_not_imp_left.2 fun hx => krull _ fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨i, hi, v, hv, rfl⟩ := Submodule.mem_sup.1 ih
    obtain ⟨V, hV⟩ := exists_in hv
    rw [mul_add, Ideal.add_mem_iff_right _ (I.mul_mem_left _ hi)] at m
    exact add_mem (Ideal.mem_sup_left hi) (S.up hV (by_contra fun h =>
      hx (krull _ fun _ => S.cancel pr hV h (Ideal.mem_sup_left m))))

theorem primary (pr : I'.IsPrime) (le : I ≤ ideal τ) (hy : y ∉ ideal τ) (m : y * x ∈ I ⊔ ideal τ ^ k) :
    x ∈ I ⊔ ideal τ ^ k := by
  obtain ⟨V, hV⟩ := exists_in (τ := τ) (k := 0) (x := y) (by simp)
  exact S.cancel pr hV (fun h => hy (by simpa [le] using S.up hV h)) (by rwa [mul_comm])

end Std
end ArtinAllFields.EisensteinContinuation₃.ConeAux
