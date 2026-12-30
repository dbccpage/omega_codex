import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.KillsAlgebraicElements
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.AlgebraicDependence
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.RelationDescent

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsLeibnizOn {F : Type} [Field F] (S : Subfield F) (e : F → F) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, e (a + b) = e a + e b ∧ e (a * b) = a * e b + b * e a

open MvPolynomial in
theorem derivation_aeval_eq_sum_pderiv₂ {K F : Type} [Field K] [Field F] [Algebra K F] (S : Subfield F) (e : F → F)
    (he : IsLeibnizOn S e) (hK : ∀ c : K, algebraMap K F c ∈ S ∧ e (algebraMap K F c) = 0)
    (v : Fin 2 → F) (hv : ∀ j, v j ∈ S) (P : MvPolynomial (Fin 2) K) :
    aeval v P ∈ S ∧ e (aeval v P) = ∑ j, aeval v (pderiv j P) * e (v j) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact hK a
  | add P Q hP hQ =>
    rw [map_add]
    refine ⟨S.add_mem hP.1 hQ.1, ?_⟩
    rw [(he _ hP.1 _ hQ.1).1, hP.2, hQ.2]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X P n hP =>
    rw [map_mul, aeval_X]
    refine ⟨S.mul_mem hP.1 (hv n), ?_⟩
    rw [(he _ hP.1 _ (hv n)).2, hP.2]
    fin_cases n <;>
      simp [Fin.sum_univ_two, pderiv_mul, pderiv_X_self, pderiv_X_of_ne] <;> ring


open MvPolynomial in
theorem derivation_eq_zero_of_aeval_eq_zero {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F]
    [Algebra K F] [IsScalarTower K Ω F] (p : ℕ) (hp : p.Prime) [CharP K p] [IsAlgClosed Ω]
    (F₀ : Subfield F)
    (hlin : ∀ (n : ℕ) (x : Fin n → F), (∀ i, x i ∈ F₀) → LinearIndependent K x → LinearIndependent Ω x)
    (S : Subfield F) (e : F → F) (he : IsLeibnizOn S e)
    (hK : ∀ c : K, algebraMap K F c ∈ S ∧ e (algebraMap K F c) = 0)
    (dr : Derivation Ω F F) (t g : F) (ht : t ∈ F₀) (hg : g ∈ F₀) (htS : t ∈ S) (hgS : g ∈ S)
    (het : e t = 0) (hdt : dr t = 1) :
    ∀ n : ℕ, ∀ P : MvPolynomial (Fin 2) K, P.totalDegree ≤ n → P ≠ 0 → aeval ![t, g] P = 0 →
      e g = 0 := by
  have hv : ∀ j, ![t, g] j ∈ F₀ := fun j => by fin_cases j <;> simp [ht, hg]
  have hvS : ∀ j, ![t, g] j ∈ S := fun j => by fin_cases j <;> simp [htS, hgS]
  have hvT : ∀ j, ![t, g] j ∈ (⊤ : Subfield F) := fun j => Subfield.mem_top _
  have hdrD : IsLeibnizOn (⊤ : Subfield F) dr := fun a _ b _ =>
    ⟨map_add dr a b, by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]⟩
  have hdrK : ∀ c : K, algebraMap K F c ∈ (⊤ : Subfield F) ∧ dr (algebraMap K F c) = 0 := fun c =>
    ⟨Subfield.mem_top _, by rw [IsScalarTower.algebraMap_apply K Ω F, Derivation.map_algebraMap]⟩
  have he0 : e 0 = 0 := by
    have := (he 0 S.zero_mem 0 S.zero_mem).1
    rw [add_zero] at this
    simpa using this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hPn hP hPv
  have h1 := (derivation_aeval_eq_sum_pderiv₂ S e he hK ![t, g] hvS P).2
  rw [hPv, he0, Fin.sum_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, het, mul_zero, zero_add] at h1
  by_cases hA : aeval ![t, g] (pderiv 1 P) = 0
  · by_cases hB : pderiv 1 P = 0
    · have h2 := (derivation_aeval_eq_sum_pderiv₂ ⊤ dr hdrD hdrK ![t, g] hvT P).2
      rw [hPv, map_zero, Fin.sum_univ_two] at h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdt, mul_one, hA, zero_mul,
        add_zero] at h2
      by_cases hC : pderiv 0 P = 0
      · obtain ⟨P', h0', hv', hlt⟩ := exists_relation_totalDegree_lt p hp F₀ hlin ![t, g] hv P hP hPv
          (fun j => by fin_cases j <;> simp [hB, hC])
        exact ih _ (lt_of_lt_of_le hlt hPn) P' le_rfl h0' hv'
      · exact ih _ (lt_of_lt_of_le (totalDegree_pderiv_lt₃ P 0 hC) hPn) _ le_rfl hC h2.symm
    · exact ih _ (lt_of_lt_of_le (totalDegree_pderiv_lt₃ P 1 hB) hPn) _ le_rfl hB hA
  · exact (mul_eq_zero.mp h1.symm).resolve_left hA

def LeibnizKernelSubfield {F : Type} [Field F] (S : Subfield F) (e : F → F) (he : IsLeibnizOn S e) : Subfield F where
  carrier := {f | f ∈ S ∧ e f = 0}
  mul_mem' := fun {a b} ha hb => ⟨S.mul_mem ha.1 hb.1, by
    rw [(he a ha.1 b hb.1).2, ha.2, hb.2, mul_zero, mul_zero, add_zero]⟩
  one_mem' := ⟨S.one_mem, by
    have := (he 1 S.one_mem 1 S.one_mem).2
    rw [mul_one, one_mul] at this
    simpa using this⟩
  add_mem' := fun {a b} ha hb => ⟨S.add_mem ha.1 hb.1, by
    rw [(he a ha.1 b hb.1).1, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨S.zero_mem, by
    have := (he 0 S.zero_mem 0 S.zero_mem).1
    rw [add_zero] at this
    simpa using this⟩
  neg_mem' := fun {a} ha => ⟨S.neg_mem ha.1, by
    have h := (he a ha.1 (-a) (S.neg_mem ha.1)).1
    have h0 := (he 0 S.zero_mem 0 S.zero_mem).1
    rw [add_zero] at h0
    have h0' : e 0 = 0 := by simpa using h0
    rw [add_neg_cancel, h0', ha.2, zero_add] at h
    exact h.symm⟩
  inv_mem' := fun a ha => by
    by_cases h : a = 0
    · subst h; rw [inv_zero]; exact ha
    refine ⟨S.inv_mem ha.1, ?_⟩
    have h1 := (he a ha.1 a⁻¹ (S.inv_mem ha.1)).2
    have h2 := (he 1 S.one_mem 1 S.one_mem).2
    rw [mul_one, one_mul] at h2
    have h2' : e 1 = 0 := by simpa using h2
    rw [mul_inv_cancel₀ h, h2', ha.2, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left h


theorem leibnizOn_eq_zero_of_kills_parameter {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (L : IntermediateField K Ω) (e : C.F → C.F) (he : IsLeibnizOn (C.FunctionSubfieldOver L) e)
    (hL : ∀ a ∈ L, e (algebraMap Ω C.F a) = 0) (ht : e Δ.t₀ = 0) : ∀ f ∈ C.FunctionSubfieldOver L, e f = 0 := by
  obtain ⟨hchar, -, hac, -⟩ := hU
  have hlin := hC.2.2.2.2.2.1
  have hmemL : ∀ a ∈ L, algebraMap Ω C.F a ∈ C.FunctionSubfieldOver L := fun a ha =>
    Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  have hK : ∀ c : K, algebraMap K C.F c ∈ C.FunctionSubfieldOver L ∧ e (algebraMap K C.F c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply K Ω C.F]
    exact ⟨hmemL _ (L.algebraMap_mem c), hL _ (L.algebraMap_mem c)⟩
  have hF₀ : ∀ g ∈ C.F₀, g ∈ C.FunctionSubfieldOver L := fun g hg => Subfield.subset_closure (Or.inl hg)
  have hkill : ∀ g ∈ C.F₀, e g = 0 := by
    intro g hg
    obtain ⟨Q, hQ0, hQv⟩ := exists_mvPolynomial_aeval_pair_eq_zero hC.1 Δ.t₀ g
    have hv : ∀ j, ![Δ.t₀, g] j ∈ C.F₀ := fun j => by fin_cases j <;> simp [Δ.h₀, hg]
    obtain ⟨P, hP0, -, hPv⟩ := exists_relation_descent_of_linearDisjoint C.F₀ hlin ![Δ.t₀, g] hv Q hQ0 hQv
    exact derivation_eq_zero_of_aeval_eq_zero p hp C.F₀ hlin (C.FunctionSubfieldOver L) e he hK Δ.dr Δ.t₀ g Δ.h₀ hg (hF₀ _ Δ.h₀)
      (hF₀ g hg) ht Δ.h₁ _ P le_rfl hP0 hPv
  have hle : C.FunctionSubfieldOver L ≤ LeibnizKernelSubfield (C.FunctionSubfieldOver L) e he := by
    refine Subfield.closure_le.mpr ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact ⟨hF₀ x hx, hkill x hx⟩
    · exact ⟨hmemL a ha, hL a ha⟩
  exact fun f hf => (hle hf).2


end PadicSections.G.Mv
