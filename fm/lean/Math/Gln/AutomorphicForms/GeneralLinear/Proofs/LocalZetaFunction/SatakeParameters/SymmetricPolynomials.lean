import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.ElementarySymmetricExpression

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeSymmetricPolynomials
open GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction

def Good (i l : ℕ) (P : ℂ[X]) : Prop := ∃ (F : MvPolynomial ℕ ℂ) (Qt : MvPolynomial (ℕ ⊕ ℕ) ℂ),
  (∀ β : Multiset ℂ, β.card = i + l → MvPolynomial.eval (fun j => β.esymm j) F = ((β.powersetCard i).map fun I => P.eval I.prod).prod) ∧
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] (A B : ℕ → R), A 0 = 1 → B 0 = 1 → MvPolynomial.aeval (fun j => ∑ p ∈ ad i l j, A p.1 * B p.2) F = MvPolynomial.aeval (Sum.elim A B) Qt * Polynomial.aeval (A i) P

theorem good_mul (i l : ℕ) (P Q : ℂ[X]) (hP : Good i l P) (hQ : Good i l Q) : Good i l (P * Q) := by
  obtain ⟨F, Qt, h1, h2⟩ := hP
  obtain ⟨F', Qt', h1', h2'⟩ := hQ
  refine ⟨F * F', Qt * Qt', fun β hβ => ?_, fun R _ _ A B hA hB => ?_⟩
  · simp only [map_mul, h1 β hβ, h1' β hβ, Polynomial.eval_mul, Multiset.prod_map_mul]
  · rw [map_mul, map_mul, map_mul, h2 R A B hA hB, h2' R A B hA hB]; ring

theorem good_C (i l : ℕ) (c : ℂ) : Good i l (Polynomial.C c) := by
  have hN : 0 < (i + l).choose i := Nat.choose_pos (by omega)
  refine ⟨MvPolynomial.C (c ^ (i + l).choose i), MvPolynomial.C (c ^ ((i + l).choose i - 1)), fun β hβ => ?_, fun R _ _ A B hA hB => ?_⟩
  · simp [hβ, Multiset.map_const', Multiset.prod_replicate, Multiset.card_powersetCard]
  · rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.aeval_C, ← map_mul, ← pow_succ, Nat.sub_add_cancel hN]

theorem good_zero₃ (l : ℕ) (P : ℂ[X]) : Good 0 l P := by
  refine ⟨MvPolynomial.C (P.eval 1), 1, fun β hβ => ?_, fun R _ _ A B hA hB => ?_⟩
  · simp
  · rw [MvPolynomial.aeval_C, map_one, one_mul, hA, ← map_one (algebraMap ℂ R), Polynomial.aeval_algebraMap_apply]
    simp

theorem dvd_of (τ : Type) (t : τ) (r : ℂ) (H : MvPolynomial τ ℂ)
    (h : ∀ z : τ → ℂ, z t = r → MvPolynomial.eval z H = 0) : (MvPolynomial.X t - MvPolynomial.C r) ∣ H := by
  let φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
    MvPolynomial.aeval (fun s => if s = t then MvPolynomial.C r else MvPolynomial.X s)
  have h0 : φ H = 0 := by
    apply MvPolynomial.funext
    intro z
    have h3 : MvPolynomial.eval z (φ H) = MvPolynomial.eval (fun s => if s = t then r else z s) H := by
      rw [← ae, MvPolynomial.comp_aeval_apply, ← ae]
      congr 2; funext s; split_ifs <;> simp
    rw [h3, h _ (by simp)]; simp
  let I : Ideal (MvPolynomial τ ℂ) := Ideal.span {MvPolynomial.X t - MvPolynomial.C r}
  have h1 : (Ideal.Quotient.mkₐ ℂ I).comp φ = Ideal.Quotient.mkₐ ℂ I := by
    apply MvPolynomial.algHom_ext; intro s
    simp only [AlgHom.comp_apply, φ, MvPolynomial.aeval_X]
    split_ifs with hs
    · subst hs; symm; exact Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
    · rfl
  have h2 := DFunLike.congr_fun h1 H
  rw [AlgHom.comp_apply, h0, map_zero] at h2
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2.symm)

theorem good_lin (i l : ℕ) (hi : i ≠ 0) (r : ℂ) : Good i l (Polynomial.X - Polynomial.C r) := by
  obtain ⟨F, hF⟩ := ex1 (i + l) i (Polynomial.X - Polynomial.C r)
  let A' : ℕ → MvPolynomial (ℕ ⊕ ℕ) ℂ := fun j => if j = 0 then 1 else MvPolynomial.X (Sum.inl j)
  let B' : ℕ → MvPolynomial (ℕ ⊕ ℕ) ℂ := fun j => if j = 0 then 1 else MvPolynomial.X (Sum.inr j)
  let H : MvPolynomial (ℕ ⊕ ℕ) ℂ := MvPolynomial.aeval (fun j => ∑ p ∈ ad i l j, A' p.1 * B' p.2) F
  have key : (MvPolynomial.X (Sum.inl i) - MvPolynomial.C r) ∣ H := by
    apply dvd_of
    intro z hz
    obtain ⟨α, hα, hα'⟩ := GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.ex_esymm i (fun j => MvPolynomial.eval z (A' j)) (by simp [A'])
    obtain ⟨γ, hγ, hγ'⟩ := GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.ex_esymm l (fun j => MvPolynomial.eval z (B' j)) (by simp [B'])
    have h3 : MvPolynomial.eval z H = MvPolynomial.eval (fun j => (α + γ).esymm j) F := by
      simp only [H]
      rw [← ae, MvPolynomial.comp_aeval_apply, ← ae]
      congr 2; funext j
      rw [GeneralLinearForms.Proofs₂.SectionSatakeParameters.esymm_ad α γ i l j hα hγ, map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [ad, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [map_mul, hα' p.1 (by omega), hγ' p.2 (by omega)]
      rfl
    rw [h3, hF _ (by simp [hα, hγ])]
    apply Multiset.prod_eq_zero
    refine Multiset.mem_map.2 ⟨α, Multiset.mem_powersetCard.2 ⟨Multiset.le_add_right _ _, hα⟩, ?_⟩
    have h4 := hα' i le_rfl
    rw [← hα, esT, hα] at h4
    simp [h4, A', hi, hz]
  obtain ⟨Qt, hQt⟩ := key
  refine ⟨F, Qt, hF, fun R _ _ A B hA hB => ?_⟩
  have hA' : ∀ j, MvPolynomial.aeval (Sum.elim A B) (A' j) = A j := by
    intro j; by_cases hj : j = 0 <;> simp [A', hj, hA]
  have hB' : ∀ j, MvPolynomial.aeval (Sum.elim A B) (B' j) = B j := by
    intro j; by_cases hj : j = 0 <;> simp [B', hj, hB]
  have h5 := congrArg (MvPolynomial.aeval (Sum.elim A B)) hQt
  simp only [H] at h5
  rw [MvPolynomial.comp_aeval_apply] at h5
  simp only [map_sum, map_mul, hA', hB'] at h5
  rw [h5, mul_comm]
  simp

theorem good_all (i l : ℕ) (hi : i ≠ 0) : ∀ (d : ℕ) (P : ℂ[X]), P.natDegree = d → Good i l P := by
  intro d
  induction d with
  | zero =>
    intro P hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP]
    exact good_C i l _
  | succ d ih =>
    intro P hP
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P (Polynomial.degree_ne_of_natDegree_ne (n := 0) (by rw [hP]; exact Nat.succ_ne_zero d))
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 ha
    have hQ : Q ≠ 0 := by rintro rfl; simp at hP
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ, Polynomial.natDegree_X_sub_C] at hP
    exact good_mul i l _ _ (good_lin i l hi a) (ih Q (by omega))

theorem main : St_sym := by
  intro i l P
  by_cases hi : i = 0
  · subst hi; exact good_zero₃ l P
  · exact good_all i l hi _ P rfl

end GeneralLinearForms.Proofs₂.SatakeSymmetricPolynomials
