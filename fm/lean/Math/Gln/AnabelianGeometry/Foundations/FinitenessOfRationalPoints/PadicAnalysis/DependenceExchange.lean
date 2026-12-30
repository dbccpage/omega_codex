import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.PadicAnalysis.StrassmannWronskianStatements

open Matrix

namespace PadicSections
namespace B

private theorem exists_relation_of_not_linearIndependent_triple {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (w a b : M)
    (h : ¬ LinearIndependent R ![w, a, b]) (hab : ∀ x y : R, x • a + y • b = 0 → x = 0 ∧ y = 0) :
    ∃ c x y : R, c ≠ 0 ∧ c • w + x • a + y • b = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨q, hs, i, hi⟩ := h
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hs
  refine ⟨q 0, q 1, q 2, ?_, by rw [add_assoc] at hs ⊢; exact hs⟩
  intro h0
  rw [h0, zero_smul, zero_add] at hs
  obtain ⟨h1, h2⟩ := hab _ _ hs
  fin_cases i <;> simp_all

private theorem exists_linearIndependent_exchange_fin_three {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [NoZeroSMulDivisors R M] (u : Fin 3 → M) (hu : LinearIndependent R u) (w : M) (hw : w ≠ 0) :
    ∃ k l : Fin 3, LinearIndependent R ![w, u k, u l] := by
  have hu3 : ∀ x y z : R, x • u 0 + y • u 1 + z • u 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro x y z hs
    have := Fintype.linearIndependent_iff.mp hu ![x, y, z] (by
      simpa [Fin.sum_univ_three] using hs)
    exact ⟨this 0, this 1, this 2⟩
  by_contra hne
  push Not at hne
  obtain ⟨c, x1, y1, hc, h1⟩ := exists_relation_of_not_linearIndependent_triple w (u 0) (u 1) (hne 0 1) (fun x y hs => by
    obtain ⟨a, b, -⟩ := hu3 x y 0 (by simpa using hs); exact ⟨a, b⟩)
  obtain ⟨d, x2, z2, hd, h2⟩ := exists_relation_of_not_linearIndependent_triple w (u 0) (u 2) (hne 0 2) (fun x y hs => by
    obtain ⟨a, -, b⟩ := hu3 x 0 y (by simpa using hs); exact ⟨a, b⟩)
  obtain ⟨e, y3, z3, he, h3⟩ := exists_relation_of_not_linearIndependent_triple w (u 1) (u 2) (hne 1 2) (fun x y hs => by
    obtain ⟨-, a, b⟩ := hu3 0 x y (by simpa using hs); exact ⟨a, b⟩)
  have e12 : (d * x1 - c * x2) • u 0 + (d * y1) • u 1 + (-(c * z2)) • u 2 = 0 := by
    linear_combination (norm := module) d • h1 - c • h2
  have e13 : (e * x1) • u 0 + (e * y1 - c * y3) • u 1 + (-(c * z3)) • u 2 = 0 := by
    linear_combination (norm := module) e • h1 - c • h3
  have hy1 : y1 = 0 := by
    have := (hu3 _ _ _ e12).2.1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd
    · exact h
  have hx1 : x1 = 0 := by
    have := (hu3 _ _ _ e13).1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h he
    · exact h
  rw [hx1, hy1, zero_smul, zero_smul, add_zero, add_zero] at h1
  rcases smul_eq_zero.mp h1 with h | h
  · exact hc h
  · exact hw h

theorem innerModuleRankThreePencil_holds : InnerModuleRankThreePencil := by
  intro p _ g Fg _ _ x Γ _ α ab ρ hab hadd hx hα Wl hWl hu3 h A hL hsc hus
  obtain ⟨u, huW, hu⟩ := hu3
  obtain ⟨c, hc0, hcW⟩ := hsc
  obtain ⟨us, husW, husLI⟩ := hus
  have hus0 : us ≠ 0 := by
    intro h0
    have := husLI.ne_zero 0
    simp [h0] at this
  obtain ⟨k, l, hkl⟩ := exists_linearIndependent_exchange_fin_three u hu us hus0
  have hvW : ∀ i, (![us, u k, u l] : Fin 3 → (Fin g × Bool → ℤ_[p])) i ∈ Wl := by
    intro i; fin_cases i <;> simp [husW, huW]
  set N : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p]) := Submodule.span ℤ_[p] (Set.range ![us, u k, u l])
    with hNdef
  have hNW : N ≤ Wl := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hvW i)
  obtain ⟨n, S⟩ := N.smithNormalForm (Pi.basisFun ℤ_[p] (Fin g × Bool))
  have hn : n = 3 := by
    have h1 := finrank_span_eq_card hkl
    have h2 := Module.finrank_eq_card_basis S.bN
    simp only [Fintype.card_fin] at h1 h2
    rw [← hNdef] at h1
    omega
  subst hn
  have ha : ∀ i, S.a i ≠ 0 := fun i h0 => S.bN.ne_zero i (by
    apply Subtype.ext; simp [S.snf i, h0])
  set e : Fin 3 → (Fin g × Bool → ℤ_[p]) := fun i => S.bM (S.f i) with he
  set j : ℕ := ∑ i, (S.a i).valuation with hj
  have hdiv : ∀ i, ∃ r : ℤ_[p], (p : ℤ_[p]) ^ j = r * S.a i := by
    intro i
    have hle : (S.a i).valuation ≤ j :=
      Finset.single_le_sum (f := fun i => (S.a i).valuation) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨v, hv⟩ : ∃ v : ℤ_[p]ˣ, S.a i = (v : ℤ_[p]) * (p : ℤ_[p]) ^ (S.a i).valuation :=
      ⟨_, PadicInt.unitCoeff_spec (ha i)⟩
    refine ⟨(p : ℤ_[p]) ^ q * ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), ?_⟩
    have hvv : ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (v : ℤ_[p]) = 1 := Units.inv_mul v
    rw [hq, pow_add]
    conv_rhs => rw [hv]
    linear_combination (-((p : ℤ_[p]) ^ q * (p : ℤ_[p]) ^ (S.a i).valuation)) * hvv
  have hpe : ∀ w ∈ Submodule.span ℤ_[p] (Set.range e), (p : ℤ_[p]) ^ j • w ∈ N := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      obtain ⟨r, hr⟩ := hdiv i
      rw [hr, mul_smul, he]
      show r • (S.a i • S.bM (S.f i)) ∈ N
      rw [← S.snf i]
      exact N.smul_mem r (S.bN i).2
    | zero => simp
    | add y z _ _ hy hz => rw [smul_add]; exact N.add_mem hy hz
    | smul r y _ hy => rw [smul_comm]; exact N.smul_mem r hy
  have usE : us ∈ Submodule.span ℤ_[p] (Set.range e) := by
    have hm : us ∈ N := Submodule.subset_span ⟨0, rfl⟩
    have h2 : us = ∑ i, S.bN.repr ⟨us, hm⟩ i • (S.bN i : Fin g × Bool → ℤ_[p]) := by
      have := congrArg Subtype.val (S.bN.sum_repr ⟨us, hm⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
      exact this.symm
    rw [h2]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
    rw [S.snf i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ab, ρ, e, j, h, A, hab, hadd, hx, hα, ?_, fun k => (hL k).1,
    fun k n hn => (hL k).2 n hn, ?_, ⟨us, usE, husLI⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro cc hcc k
    have hc' : ∀ k, PadicInt.toZMod (((cc k).val : ℕ) : ℤ_[p]) = cc k := by
      intro k; simp
    have hw : ∀ i, PadicInt.toZMod ((∑ k, (((cc k).val : ℕ) : ℤ_[p]) • e k) i) = 0 := by
      intro i
      have := congrFun hcc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hc']
      exact this
    have hy : ∀ i, ∃ y : ℤ_[p], (∑ k, (((cc k).val : ℕ) : ℤ_[p]) • e k) i = p * y := by
      intro i
      have hm : (∑ k, (((cc k).val : ℕ) : ℤ_[p]) • e k) i ∈ RingHom.ker PadicInt.toZMod :=
        RingHom.mem_ker.mpr (hw i)
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hm
      obtain ⟨y, hy⟩ := hm
      exact ⟨y, by rw [← hy, mul_comm]⟩
    choose y hy using hy
    have hwy : (∑ k, (((cc k).val : ℕ) : ℤ_[p]) • e k) = (p : ℤ_[p]) • y :=
      funext fun i => by rw [hy i]; rfl
    have hrep := congrArg (fun z => S.bM.repr z (S.f k)) hwy
    simp only [map_sum, map_smul, he, Module.Basis.repr_self] at hrep
    rw [Finsupp.finsetSum_apply] at hrep
    simp only [Finsupp.smul_apply, Finsupp.single_apply, S.f.injective.eq_iff, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hrep
    rw [← hc' k, hrep, map_mul]
    simp
  · intro w hw h0
    have h1 := hcW _ (hNW (hpe w hw))
    rw [Matrix.mulVec_smul, h0, smul_zero] at h1
    rcases smul_eq_zero.mp h1.symm with h2 | h2
    · exact absurd h2 hc0
    · rcases smul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
      · exact h3
  · intro w hw
    obtain ⟨γ, t, ht, hf⟩ := hWl _ (hNW (hpe w hw))
    exact ⟨γ, t, ht, hf⟩

end B
end PadicSections
