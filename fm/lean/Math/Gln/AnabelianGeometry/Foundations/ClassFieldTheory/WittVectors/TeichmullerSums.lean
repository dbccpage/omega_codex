import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.ResidueEmbedding
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
theorem sum_range_mul_eq_sum_sum {A : Type} [AddCommMonoid A] (G : ℕ → A) (e d : ℕ) :
    ∑ k ∈ Finset.range (e * d), G k = ∑ u ∈ Finset.range e, ∑ m ∈ Finset.range d, G (u + e * m) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, add_comm (e * d)]
theorem pow_dvd_sum_wittVector_frobenius_iterate {p : ℕ} [hp : Fact p.Prime] {k ι : Type} [Field k] [CharP k p] [PerfectRing k p] (S : Finset ι)
    (D : ι → ℤ) (d : ι → ℕ) (c : ι → WittVector p k) (e j : ℕ)
    (h : ∀ i < j, (p : WittVector p k) ^ j ∣ ∑ x ∈ S, (D x : WittVector p k) *
      ∑ m ∈ Finset.range (d x), WittVector.teichmuller p ((c x).coeff i ^ (p ^ e) ^ m)) :
    (p : WittVector p k) ^ j ∣ ∑ x ∈ S, (D x : WittVector p k) * ∑ m ∈ Finset.range (e * d x), WittVector.frobenius^[m] (c x) := by
  have hZ : (p : WittVector p k) ^ j ∣ ∑ x ∈ S, (D x : WittVector p k) *
      ∑ m ∈ Finset.range (d x), WittVector.frobenius^[e * m] (c x) := by
    rcases j with _ | n
    · simp
    let ψ := fun i : ℕ => (((frobeniusEquiv k p).symm ^ i : k ≃+* k) : k →+* k)
    have h1 := Finset.dvd_sum (s := S) fun x _ => Dvd.dvd.mul_left (Finset.dvd_sum (s := Finset.range (d x)) fun m _ =>
      WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff (WittVector.frobenius^[e * m] (c x)) n) (D x : WittVector p k)
    have h2 := Finset.dvd_sum (s := Finset.Iic n) fun i hi => Dvd.dvd.mul_right
      (show (p : WittVector p k) ^ (n + 1) ∣ _ from by
        simpa only [map_pow (WittVector.map (ψ i)), map_natCast] using map_dvd (WittVector.map (p := p) (ψ i))
          (h i (Nat.lt_succ_of_le (Finset.mem_Iic.1 hi)))) ((p : WittVector p k) ^ i)
    convert dvd_add h1 h2 using 1
    simp only [Finset.sum_sub_distrib, mul_sub]
    rw [sub_add, eq_comm, sub_eq_self, sub_eq_zero]
    simp only [map_sum, map_mul, map_intCast, WittVector.map_teichmuller, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.Iic n)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, wittVector_frobenius_iterate_eq_map, WittVector.map_coeff, iterateFrobenius_def, pow_mul p]; rfl
  have h3 := Finset.dvd_sum (s := Finset.range e) fun u _ => (show (p : WittVector p k) ^ j ∣ _ from by
    simpa only [map_pow, map_natCast] using map_dvd (WittVector.map (p := p) (iterateFrobenius k p u)) hZ)
  convert h3 using 1
  simp only [sum_range_mul_eq_sum_sum, map_sum, map_mul, map_intCast, Function.iterate_add_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [wittVector_frobenius_iterate_eq_map]
section
variable {p : ℕ} [hp : Fact p.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] [CharP (Cl K) p]
theorem esymm_vs_mem_constantSubfield (D : B.HDiv ka K) (r : B.HPlace ka K → Cl K) (h : ∀ x ∈ D.support, r x ∈ ClosureConstantSubfield₃ p K) (i : ℕ) :
    (vs D r).esymm i ∈ ClosureConstantSubfield₃ p K := by
  refine multiset_sum_mem _ fun a ha => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 ha
  refine multiset_prod_mem _ fun b hb => ?_
  obtain ⟨x, hx, hb⟩ := (Multiset.mem_sum).1 (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hb)
  obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul hb)
  exact pow_mem (h x hx) _
omit [CharP (Cl K) p] in
theorem sum_teichmuller_vs_eq (D : B.HDiv ka K) (r : B.HPlace ka K → Cl K) :
    ((vs D r).map (WittVector.teichmuller p)).sum - ((vs (-D) r).map (WittVector.teichmuller p)).sum =
      ∑ x ∈ D.support, (D x : WittVector p (Cl K)) * ∑ m ∈ Finset.range x.deg, WittVector.teichmuller p (r x ^ Nat.card ka ^ m) := by
  have h : ∀ E : B.HDiv ka K, ((vs E r).map (WittVector.teichmuller p)).sum = ∑ x ∈ E.support,
      ((E x).toNat : WittVector p (Cl K)) * ∑ m ∈ Finset.range x.deg, WittVector.teichmuller p (r x ^ Nat.card ka ^ m) := fun E => by
    have := map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (WittVector.teichmuller p (R := Cl K))))
      (fun x => (E x).toNat • (Multiset.range x.deg).map fun i => r x ^ Nat.card ka ^ i) E.support
    refine this.trans (Finset.sum_congr rfl fun x _ => ?_)
    rw [map_nsmul, nsmul_eq_mul]
    congr 1
    simp only [AddMonoidHom.comp_apply, Multiset.coe_mapAddMonoidHom, Multiset.coe_sumAddMonoidHom, Multiset.map_map]
    rfl
  rw [h, h, Finsupp.support_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sub_mul, Finsupp.neg_apply]
  congr 1
  have := congrArg (Int.cast : ℤ → WittVector p (Cl K)) (Int.toNat_sub_toNat_neg (D x))
  simpa only [Int.cast_sub, Int.cast_natCast] using this
end

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
