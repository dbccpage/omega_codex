import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheoremFamilies
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

set_option autoImplicit false
open Polynomial ArtinSoluble ArtinSoluble.Z
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.GenericPowerPolynomial

def gen {R : Type} [CommRing R] {d : ℕ} (f : ℕ) (a : Fin d → R) : R[X] :=
  ∏ i, (1 - C (a i ^ f) * X)

theorem gen_map {R S : Type} [CommRing R] [CommRing S] {d : ℕ} (φ : R →+* S) (f : ℕ) (a : Fin d → R) :
    (gen f a).map φ = gen f (fun i => φ (a i)) := by
  simp [gen, Polynomial.map_prod]

theorem gen_sym (d f i : ℕ) :
    ((gen f (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ)).coeff i).IsSymmetric := by
  intro e
  have h := gen_map ((MvPolynomial.rename (R := ℤ) (e : Fin d → Fin d)).toRingHom) f (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ)
  have h' : gen f (fun i => (MvPolynomial.rename (R := ℤ) (e : Fin d → Fin d)).toRingHom (MvPolynomial.X i)) =
      gen f (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ) := by
    simp only [gen, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
    exact Equiv.prod_comp e fun j => (1 - C ((MvPolynomial.X j : MvPolynomial (Fin d) ℤ) ^ f) * X)
  have h2 := congrArg (fun p => Polynomial.coeff p i) (h.trans h')
  simp only [Polynomial.coeff_map] at h2
  exact h2

theorem gen_one_coeff {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) (n : ℕ) :
    (gen 1 a).coeff n = (-1) ^ n * ∑ t ∈ Finset.powersetCard n Finset.univ, ∏ i ∈ t, a i := by
  classical
  have h : gen 1 a = ∑ t ∈ (Finset.univ : Finset (Fin d)).powerset, C (∏ i ∈ t, -a i) * X ^ t.card := by
    simp only [gen, pow_one, sub_eq_add_neg, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_prod, ← Finset.prod_const (s := t), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  rw [h, Polynomial.finsetSum_coeff, Finset.powersetCard_eq_filter, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases ht : t.card = n
  · subst ht
    simp [Finset.prod_neg]
  · simp [ht, Ne.symm ht]

theorem exists_univ (d f i : ℕ) : ∃ Ψ : MvPolynomial (Fin d) ℤ, ∀ (k : Type) [CommRing k] (a : Fin d → k),
    (gen f a).coeff i = MvPolynomial.eval₂ (Int.castRingHom k)
      (fun m : Fin d => (-1) ^ (m.val + 1) * (gen 1 a).coeff (m.val + 1)) Ψ := by
  classical
  obtain ⟨Ψ, hΨ⟩ := MvPolynomial.esymmAlgHom_fin_surjective ℤ (le_refl d) ⟨_, gen_sym d f i⟩
  refine ⟨Ψ, fun k _ a => ?_⟩
  have h1 : MvPolynomial.aeval (fun m : Fin d => MvPolynomial.esymm (Fin d) ℤ (m.val + 1)) Ψ =
      (gen f (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ)).coeff i := by
    rw [← MvPolynomial.esymmAlgHom_apply, hΨ]
  have h2 := congrArg (MvPolynomial.aeval a) h1
  rw [← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, gen_map] at h2
  simp only [AlgHom.coe_toRingHom, MvPolynomial.aeval_X, MvPolynomial.comp_aeval_apply] at h2
  rw [← h2, MvPolynomial.aeval_def, algebraMap_int_eq]
  congr 1
  funext m
  rw [gen_one_coeff, ← mul_assoc, ← mul_pow]
  simp [MvPolynomial.esymm]

theorem ofRoots_pad {k : Type} [Field k] (r : Multiset k) : ofRoots r = ofRoots (r.filter (· ≠ 0)) := by
  classical
  induction r using Multiset.induction with
  | empty => simp
  | cons x r ih =>
    rw [ofRoots] at ih ⊢
    by_cases hx : x = 0
    · simp [ofRoots, hx] at ih ⊢
      exact ih
    · simp [ofRoots, hx] at ih ⊢
      exact Or.inl ih

theorem natDegree_ofRoots {k : Type} [Field k] (r : Multiset k) (hr : ∀ x ∈ r, x ≠ 0) :
    (ofRoots r).natDegree = Multiset.card r := by
  have hd : ∀ x ∈ r, (1 - C x * X : k[X]).natDegree = 1 := by
    intro x hx
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt] <;> simp [hr x hx]
  rw [ofRoots, Polynomial.natDegree_multiset_prod, Multiset.map_map]
  · rw [Multiset.map_congr rfl (g := fun _ => 1) (by simpa using hd)]
    simp
  · intro h
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h
    simpa [e] using hd x hx

theorem filter_pow {k : Type} [Field k] [DecidableEq k] (f : ℕ) (hf : 0 < f) (r : Multiset k) :
    (r.map (· ^ f)).filter (· ≠ 0) = (r.filter (· ≠ 0)).map (· ^ f) := by
  rw [Multiset.filter_map]
  congr 1
  refine Multiset.filter_congr fun x _ => ?_
  simp [pow_eq_zero_iff hf.ne']

theorem exists_fun {k : Type} [Field k] (d f : ℕ) (hf : 0 < f) (r : Multiset k) (hr : (ofRoots r).natDegree ≤ d) :
    ∃ a : Fin d → k, ofRoots r = gen 1 a ∧ ofRoots (r.map (· ^ f)) = gen f a := by
  classical
  have hc : Multiset.card (r.filter (· ≠ 0)) ≤ d := by
    rw [← natDegree_ofRoots _ (by simp), ← ofRoots_pad]
    exact hr
  obtain ⟨s, hs⟩ : ∃ s, s = r.filter (· ≠ 0) + Multiset.replicate (d - Multiset.card (r.filter (· ≠ 0))) 0 := ⟨_, rfl⟩
  have hlen : s.toList.length = d := by
    rw [Multiset.length_toList, hs, Multiset.card_add, Multiset.card_replicate]; omega
  refine ⟨fun i => s.toList.get (i.cast hlen.symm), ?_, ?_⟩
  all_goals
    have key : ∀ g : k → k[X], (s.map g).prod = ∏ i : Fin d, g (s.toList.get (i.cast hlen.symm)) := by
      intro g
      rw [← Multiset.prod_map_toList, ← Fin.prod_univ_fun_getElem]
      exact (Equiv.prod_comp (finCongr hlen.symm) fun i => g (s.toList.get i)).symm
  · rw [gen, ofRoots_pad, ofRoots, ← key (fun x => 1 - C (x ^ 1) * X), hs]
    simp
  · rw [gen, ofRoots_pad, filter_pow f hf, ofRoots, ← key (fun x => 1 - C (x ^ f) * X), hs]
    simp [zero_pow hf.ne', Multiset.map_map]

theorem gen_natDegree_le {k : Type} [CommRing k] {d : ℕ} (f : ℕ) (a : Fin d → k) : (gen f a).natDegree ≤ d := by
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans (by simp))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

end ArtinGaloisProofs.GenericPowerPolynomial

namespace ArtinGalois.ZW
open ArtinGaloisProofs.GenericPowerPolynomial

theorem powPolyN_holds : ArtinGalois.ZW.PowPolyN := by
  unfold ArtinGalois.ZW.PowPolyN
  intro f d hf
  choose Ψ hΨ using fun i => exists_univ d f i
  refine ⟨fun i => MvPolynomial.aeval
    (fun m : Fin d => (-1) ^ (m.val + 1) * MvPolynomial.X m.succ) (Ψ i), ?_⟩
  intro R _ P hP k _ j r hr
  have hdeg : (ofRoots r).natDegree ≤ d := hr ▸ (Polynomial.natDegree_map_le).trans hP
  obtain ⟨a, h1, h2⟩ := exists_fun d f hf r hdeg
  have hc : ∀ i, j (MvPolynomial.eval₂ (Int.castRingHom R) (fun m : Fin (d + 1) => P.coeff m)
      (MvPolynomial.aeval (fun m : Fin d => (-1) ^ (m.val + 1) * MvPolynomial.X m.succ) (Ψ i))) =
      (gen f a).coeff i := by
    intro i
    rw [hΨ i k a, MvPolynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
      ← MvPolynomial.coe_eval₂Hom, ← RingHom.comp_apply, ← RingHom.comp_apply]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro z; simp
    · intro m
      simp [← h1, ← hr, Polynomial.coeff_map]
  rw [h2]
  ext n
  simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hn
  · exact hc n
  · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt]
    have := gen_natDegree_le f a
    have : d ≤ d * f := Nat.le_mul_of_pos_right d hf
    omega

end ArtinGalois.ZW
