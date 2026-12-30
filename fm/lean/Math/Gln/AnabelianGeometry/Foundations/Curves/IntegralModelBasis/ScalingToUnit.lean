import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.FunctionFieldFinite
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]

theorem LtL_algClosed (b : ConstantFieldWithResidueMap l Ω κ) : IsAlgClosed Ω := by
  have : IsAlgClosed (algebraicClosure ℚ_[l] ℂ_[l]) := IsAlgClosure.isAlgClosed ℚ_[l]
  have hmem : ∀ c : Ω, b.j c ∈ algebraicClosure ℚ_[l] ℂ_[l] := fun c =>
    mem_algebraicClosure_iff.2 ((b.ok.2.2.2 _).1 (RingHom.mem_range.2 ⟨c, rfl⟩))
  let f : Ω →+* algebraicClosure ℚ_[l] ℂ_[l] := b.j.codRestrict _ hmem
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => b.j.injective (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨c, hc⟩ := RingHom.mem_range.1 ((b.ok.2.2.2 y.1).2 (mem_algebraicClosure_iff.1 y.2))
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective f hf).symm

theorem LtL_lin {b : ConstantFieldWithResidueMap l Ω κ} {t : F} {V : ValuationSubring F} (hG : LiesOverGaussPoint₂ b t V) (α : Ω) :
    ∃ c : Ω, V.valuation (t - algebraMap Ω F α) = V.valuation (algebraMap Ω F c) := by
  by_cases hα : α ∈ b.O
  · exact ⟨1, by rw [hG.2 α hα, map_one, map_one]⟩
  · refine ⟨α, ?_⟩
    have h1 : V.valuation t = 1 := by simpa using hG.2 0 b.O.zero_mem
    have h2 : 1 < V.valuation (algebraMap Ω F α) := lt_of_not_ge fun h =>
      hα ((hG.1 α).1 ((V.valuation_le_one_iff _).1 h))
    rw [Valuation.map_sub_eq_of_lt_right _ (h1 ▸ h2)]

theorem LtL_poly {b : ConstantFieldWithResidueMap l Ω κ} {t : F} {V : ValuationSubring F} (hG : LiesOverGaussPoint₂ b t V) (p : Polynomial Ω) : ∃ c : Ω, V.valuation (aeval t p) = V.valuation (algebraMap Ω F c) := by
  have := LtL_algClosed b
  have hprod : ∀ s : Multiset Ω, ∃ c : Ω,
      V.valuation (aeval t (s.map fun a => X - C a).prod) = V.valuation (algebraMap Ω F c) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | cons α s ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨d, hd⟩ := LtL_lin hG α
      exact ⟨d * c, by simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X,
        aeval_C, hc, hd]⟩
  obtain ⟨c, hc⟩ := hprod p.roots
  refine ⟨p.leadingCoeff * c, ?_⟩
  have hs := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  conv_lhs => rw [← hs]
  simp only [map_mul, aeval_C, hc]

theorem LtL_adj {b : ConstantFieldWithResidueMap l Ω κ} {t : F} {V : ValuationSubring F} (hG : LiesOverGaussPoint₂ b t V) (r : F)
    (hr : r ∈ Ω⟮t⟯) : ∃ c : Ω, V.valuation r = V.valuation (algebraMap Ω F c) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff Ω r).1 hr
  obtain ⟨cp, hcp⟩ := LtL_poly hG p
  obtain ⟨cq, hcq⟩ := LtL_poly hG q
  exact ⟨cp / cq, by rw [map_div₀, map_div₀, map_div₀, hcp, hcq]⟩

theorem LtL_powinj {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x y : Γ} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n = y ^ n) : x = y := (pow_left_inj hn).mp h

end

theorem LtL_holds {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F]
    [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (i : Fin M.n) (a : F) (ha : a ≠ 0) :
    ∃ c : Ω, (M.V i).valuation (algebraMap Ω F c * a) = 1 := by
  have := LtL_algClosed b
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  set v := (M.V i).valuation with hv
  have hK : ∀ x : Ω⟮M.t⟯, ∃ c : Ω, v (algebraMap Ω⟮M.t⟯ F x) = v (algebraMap Ω F c) :=
    fun x => LtL_adj hG _ x.2
  obtain ⟨P, hP0, hPa⟩ := (PadicSections.G.HR.of_transc M.ff.1 M.ff.2.1).1.isAlgebraic a
  set T : ℕ → F := fun k => algebraMap Ω⟮M.t⟯ F (P.coeff k) * a ^ k with hT
  have hsum : ∑ k ∈ P.support, T k = 0 := by
    rw [← hPa, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have hT0 : ∀ k ∈ P.support, v (T k) ≠ 0 := by
    intro k hk
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (by simpa using mem_support_iff.1 hk) (pow_ne_zero _ ha)
  have hS : P.support.Nonempty := nonempty_support_iff.2 hP0
  obtain ⟨j, hj, hmax⟩ := P.support.exists_max_image (fun k => v (T k)) hS
  have htwo : ∃ k ∈ P.support, k ≠ j ∧ v (T k) = v (T j) := by
    by_contra hne
    push Not at hne
    have hlt : ∀ k ∈ P.support.erase j, v (T k) < v (T j) := fun k hk =>
      lt_of_le_of_ne (hmax k (Finset.mem_of_mem_erase hk)) (hne k (Finset.mem_of_mem_erase hk)
        (Finset.ne_of_mem_erase hk))
    have h1 := Valuation.map_sum_lt v (hT0 j hj) hlt
    have h2 := Valuation.map_add_eq_of_lt_right v h1
    rw [Finset.sum_erase_add _ _ hj, hsum, map_zero] at h2
    exact hT0 j hj h2.symm
  obtain ⟨k, hk, hkj, hvk⟩ := htwo
  have hva : v a ≠ 0 := (Valuation.ne_zero_iff v).2 ha
  have key : ∀ j k, j ∈ P.support → k ∈ P.support → j < k → v (T k) = v (T j) →
      ∃ n, 0 < n ∧ ∃ e : Ω, v a ^ n = v (algebraMap Ω F e) := by
    intro j k hj hk hjk he
    have hcj : P.coeff j ≠ 0 := mem_support_iff.1 hj
    have hck : P.coeff k ≠ 0 := mem_support_iff.1 hk
    obtain ⟨e, he'⟩ := hK (P.coeff j / P.coeff k)
    refine ⟨k - j, Nat.sub_pos_of_lt hjk, e, ?_⟩
    rw [← he', map_div₀, map_div₀]
    have hk' : v a ^ k = v a ^ j * v a ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk.le]
    simp only [hT, map_mul, map_pow] at he
    rw [hk'] at he
    have hvk0 : v (algebraMap Ω⟮M.t⟯ F (P.coeff k)) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; simpa using hck
    rw [eq_div_iff hvk0]
    have hpj : v a ^ j ≠ 0 := pow_ne_zero _ hva
    apply mul_right_cancel₀ hpj
    rw [← he]; ac_rfl
  obtain ⟨n, hn, e, he⟩ : ∃ n, 0 < n ∧ ∃ e : Ω, v a ^ n = v (algebraMap Ω F e) := by
    rcases lt_or_gt_of_ne hkj with h | h
    · exact key k j hk hj h hvk.symm
    · exact key j k hj hk h hvk
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq e hn
  have hda : v (algebraMap Ω F d) = v a := by
    apply LtL_powinj hn.ne'
    rw [he, ← hd, map_pow, map_pow]
  have hd0 : d ≠ 0 := by
    rintro rfl; rw [map_zero, map_zero] at hda; exact hva hda.symm
  refine ⟨d⁻¹, ?_⟩
  rw [map_mul, map_inv₀, map_inv₀, hda, inv_mul_cancel₀ hva]

end PadicSections.G.LocalCurveModels
