import Mathlib

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E

def SatisfiesLeibniz {R M : Type} [CommRing R] [CommRing M] (f : R → M) (δ : R →+ M) : Prop := ∀ x y, δ (x * y) = f x * δ y + f y * δ x

variable {L B κ : Type} [CommRing L] [CommRing B] [Algebra L B] [Fintype κ] {g : ℕ}

theorem chain {M : Type} [CommRing M] (f : MvPolynomial κ L →+* M) (δ : MvPolynomial κ L →+ M) (h : SatisfiesLeibniz f δ) (h0 : ∀ l, δ (C l) = 0)
    (p : MvPolynomial κ L) : δ p = ∑ j, f (pderiv j p) * δ (X j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [h0]
  | add p q a b => simp only [map_add, a, b, add_mul, Finset.sum_add_distrib]
  | mul_X p i a =>
    have e : ∀ j, f (pderiv j (p * X i)) * δ (X j) = f (X i) * (f (pderiv j p) * δ (X j)) + if i = j then f p * δ (X j) else 0 := fun j => by
      rw [pderiv_mul, map_add, map_mul, map_mul]
      by_cases hj : i = j
      · subst hj
        rw [pderiv_X_self, map_one, if_pos rfl]
        ring
      · rw [pderiv_X_of_ne hj, map_zero, if_neg hj]
        ring
    rw [h, a]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    ring

theorem chain' {M : Type} [CommRing M] (u : κ → B) (f : B →+* M) (δ : B →+ M) (h : SatisfiesLeibniz f δ) (h0 : ∀ l, δ (algebraMap L B l) = 0)
    (p : MvPolynomial κ L) : δ (aeval u p) = ∑ j, f (aeval u (pderiv j p)) * δ (u j) := by
  have := chain (f.comp (aeval (R := L) u).toRingHom) (δ.comp (aeval (R := L) u).toRingHom.toAddMonoidHom)
    (fun x y => (congrArg δ (map_mul (aeval (R := L) u) x y)).trans (h _ _)) (fun l => (congrArg δ (aeval_C u l)).trans (h0 l)) p
  exact this.trans (Finset.sum_congr rfl fun j _ => congrArg (_ * δ ·) (aeval_X u j))

variable (L) in
abbrev GeneratorRelationIdeal (u : κ → B) : Ideal (MvPolynomial κ L) := RingHom.ker (aeval (R := L) u).toRingHom
def gr (u : κ → B) (p : MvPolynomial κ L) : κ → B := fun j => aeval u (pderiv j p)
def S1 (a : Fin g → κ → B) (s : B) : Prop := ∃ b : Fin g → κ → B, ∀ k l, ∑ j, b l j * a k j = if k = l then s else 0
variable (L) in
def S2 (u : κ → B) (a : Fin g → κ → B) (s : B) : Prop := ∀ c : κ → B, (∀ k, ∑ j, c j * a k j = 0) → ∃ f ∈ GeneratorRelationIdeal L u, gr u f = s • c
def S3 (u : κ → B) (s : MvPolynomial κ L) : Prop := ∀ f ∈ GeneratorRelationIdeal L u, gr u f = 0 → s * f ∈ GeneratorRelationIdeal L u ^ 2
variable (L) in
def IsVerticalDerivation (d : B →+ B) : Prop := SatisfiesLeibniz id d ∧ ∀ l, d (algebraMap L B l) = 0

variable {u : κ → B} {d : Fin g → B →+ B}

omit [Fintype κ] in
theorem gr_mul (p q : MvPolynomial κ L) : gr u (p * q) = aeval u p • gr u q + aeval u q • gr u p := by
  ext j
  simp [gr]

theorem IsVerticalDerivation.gr {d : B →+ B} (h : IsVerticalDerivation L d) (p : MvPolynomial κ L) : ∑ j, gr u p j * d (u j) = d (aeval u p) :=
  (chain' u (RingHom.id B) d h.1 h.2 p).symm

theorem red (b : Fin g → κ → B) {a : Fin g → κ → B} (hb : ∀ k l, ∑ j, b l j * a k j = if k = l then 1 else 0) (c : κ → B) (k : Fin g) :
    ∑ j, (c j - ∑ l, (∑ i, c i * a l i) * b l j) * a k j = 0 := by
  have e : ∀ t : Fin g → B, ∑ j, (∑ l, t l * b l j) * a k j = t k := fun t => by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hb]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [e, sub_self]

theorem om (hu : Function.Surjective (aeval (R := L) u)) (hd : ∀ k, IsVerticalDerivation L (d k)) (b : Fin g → κ → B)
    (hb : ∀ k l, ∑ j, b l j * d k (u j) = if k = l then 1 else 0) (h2 : S2 L u (fun k j => d k (u j)) 1)
    {M : Type} [CommRing M] (f : B →+* M) (δ : B →+ M) (h : SatisfiesLeibniz f δ) (h0 : ∀ l, δ (algebraMap L B l) = 0) :
    ∃ a : Fin g → M, ∀ x, δ x = ∑ k, a k * f (d k x) := by
  refine ⟨fun k => ∑ j, f (b k j) * δ (u j), fun x => ?_⟩
  obtain ⟨p, rfl⟩ := hu x
  obtain ⟨q, hq, e⟩ := h2 _ (red b hb (gr u p))
  have h1 := chain' u f δ h h0 q
  have e' : ∀ j, aeval u (pderiv j q) = gr u p j - ∑ l, d l (aeval u p) * b l j := fun j => by
    change gr u q j = _
    simpa only [one_smul, (hd _).gr] using congrFun e j
  rw [show aeval u q = 0 from hq, map_zero] at h1
  simp only [e', map_sub, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul] at h1
  rw [chain' u f δ h h0 p]
  refine (sub_eq_zero.1 h1.symm).trans ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem fsm (hu : Function.Surjective (aeval (R := L) u)) (hd : ∀ k, IsVerticalDerivation L (d k)) (h1 : S1 (fun k j => d k (u j)) 1)
    (h2 : S2 L u (fun k j => d k (u j)) 1) (h3 : S3 (L := L) u 1) : Algebra.FormallySmooth L B := by
  classical
  obtain ⟨b, hb⟩ := h1
  choose F hF e using fun i => h2 _ (red b hb (Pi.single i 1))
  let N : MvPolynomial κ L →ₐ[L] MvPolynomial κ L := aeval fun i => X i - F i
  have hN : (aeval u).comp N = aeval u := algHom_ext fun i => by
    have : aeval u (F i) = 0 := hF i
    simp [N, this]
  have hN' : ∀ p, aeval u (N p) = aeval u p := DFunLike.congr_fun hN
  have hk : ∀ p ∈ GeneratorRelationIdeal L u, N p ∈ GeneratorRelationIdeal L u ^ 2 := fun p hp => by
    rw [← one_mul (N p)]
    refine h3 _ ((hN' p).trans hp) (funext fun j => ?_)
    have h4 := chain (aeval (R := L) u).toRingHom (((aeval (R := L) u).toRingHom.toAddMonoidHom.comp
      (pderiv j).toLinearMap.toAddMonoidHom).comp N.toRingHom.toAddMonoidHom)
      (fun x y => by simp [hN']) (fun l => by simp) p
    refine Eq.trans h4 ?_
    have h5 : ∀ i, aeval u (pderiv j (N (X i))) = ∑ l, d l (u i) * b l j := fun i => by
      have := congrFun (e i) j
      simp only [gr, one_smul, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      simp only [N, aeval_X, map_sub, this, pderiv_X, Pi.single_apply, eq_comm (a := i)]
      split_ifs <;> simp
    change ∑ i, gr u p i * aeval u (pderiv j (N (X i))) = 0
    simp only [h5, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_mul, (hd l).gr, show aeval u p = 0 from hp, map_zero, zero_mul]
  let E := Ideal.quotientKerAlgEquivOfSurjective hu
  let G := Ideal.Quotient.liftₐ (GeneratorRelationIdeal L u) ((Ideal.Quotient.mkₐ L (GeneratorRelationIdeal L u ^ 2)).comp N) fun p hp => Ideal.Quotient.eq_zero_iff_mem.2 (hk p hp)
  refine Algebra.FormallySmooth.of_split (aeval (R := L) u) (G.comp E.symm.toAlgHom) (AlgHom.ext fun x => ?_)
  obtain ⟨p, rfl⟩ := hu x
  have : E.symm (aeval u p) = Ideal.Quotient.mk _ p := E.symm_apply_eq.2 rfl
  exact (congrArg (fun z => (aeval (R := L) u).kerSquareLift (G z)) this).trans (hN' p)

end MumfordTateTateForms.LG.LevelRing.E
