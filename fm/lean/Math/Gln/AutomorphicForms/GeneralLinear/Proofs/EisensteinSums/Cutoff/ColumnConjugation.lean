import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MirabolicFourierCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.KirillovFiniteLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffBaseCase
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.KirillovFinitePlaces

variable {k : Type} [Field k] [NumberField k] {n l : ℕ}

theorem average_quotient_character_eq_ite {Λ : Type} [AddCommGroup Λ] (Λ' : AddSubgroup Λ) [Fintype (Λ ⧸ Λ')] (h χ : Λ → ℂ) (inv : ∀ o, ∀ t ∈ Λ', h (o + t) = h o)
    (eq : ∀ o o0, h (o + o0) = χ o0 * h o) :
    (Fintype.card (Λ ⧸ Λ') : ℂ)⁻¹ * ∑ j : Λ ⧸ Λ', h j.out = if ∀ o, χ o = 1 then h 0 else 0 := by
  split_ifs with c
  · have : ∀ o, h o = h 0 := fun o => by rw [← zero_add o, eq, c, one_mul]
    have ne : (Fintype.card (Λ ⧸ Λ') : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [this (Quotient.out _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ ne]
  · push Not at c
    obtain ⟨o0, c⟩ := c
    have : ∑ j : Λ ⧸ Λ', h j.out = χ o0 * ∑ j : Λ ⧸ Λ', h j.out := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (.addRight (QuotientAddGroup.mk o0)) _ _ fun j => ?_).symm
      obtain ⟨⟨t, a⟩, b⟩ := QuotientAddGroup.mk_out_eq_add Λ' (j.out + o0)
      rw [← eq, ← inv _ t a, ← b, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']; rfl
    rw [by_contra fun ne => c ((mul_eq_right₀ ne).1 this.symm), mul_zero]

theorem act_sum {H I : Type} [Group H] [Fintype I] (c : I → H) (b : I → ℂ) (F : H → ℂ) (g : H) :
    act (∑ j, Finsupp.single (c j) (b j)) F g = ∑ j, b j * F (g * c j) := by
  rw [act, ← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
  exact Finset.sum_congr rfl fun j _ => Finsupp.sum_single_index (by simp)
theorem supp_sum {H I : Type} [Fintype I] (c : I → H) (b : I → ℂ) {y} (h : y ∈ (∑ j, Finsupp.single (c j) (b j)).support) : ∃ j, y = c j := by
  obtain ⟨j, -, e⟩ := Finsupp.mem_support_finsetSum _ h
  exact ⟨j, Finset.mem_singleton.1 (Finsupp.support_single_subset e)⟩

theorem mat {R : Type} [CommRing R] (Q : MatApi R n) (ln : l + 1 < n) {g : GL (Fin n) R} (hg : IsUnipotentFromRow (l + 1) g) (x : Fin (l + 1) → R) :
    IsUnipotentTrivialColumns₂ (l + 1) (g * RankinSelbergDefinitions.col (l + 1) x * g⁻¹) ∧ ∀ p, sup p (g * RankinSelbergDefinitions.col (l + 1) x * g⁻¹) =
      if p < l + 1 then (fun i : Fin (l + 1) => g.val ⟨l, by omega⟩ (i.castLE ln.le)) ⬝ᵥ x else 0 := by
  obtain ⟨z, a, z1, rfl⟩ := (Q.qz _ ln.le g).1 hg
  obtain ⟨d1, d2⟩ := Q.cj (l + 1) ln.le a x
  have e : z * up ln.le a * RankinSelbergDefinitions.col (l + 1) x * (z * up ln.le a)⁻¹ = z * RankinSelbergDefinitions.col (l + 1) (a.val *ᵥ x) * z⁻¹ := by
    rw [mul_assoc z, d1]; group
  have s1 : ∀ p, sup p (1 : GL (Fin n) R) = 0 := fun p => by simpa using Q.sup p 1 1 (Q.zs 0).1.1 (Q.zs 0).1.1
  have zi := (Q.zs (l + 1)).2.2 z z1
  have cz := (Q.col (l + 1) (a.val *ᵥ x) 0).1
  rw [e]
  refine ⟨(Q.zs _).2.1 _ _ ((Q.zs _).2.1 _ _ z1 cz) zi, fun p => ?_⟩
  have s2 := Q.sup p z z⁻¹ z1.1 zi.1
  rw [mul_inv_cancel, s1] at s2
  rw [Q.sup p _ _ ((Q.zs _).2.1 _ _ z1 cz).1 zi.1, Q.sup p _ _ z1.1 cz.1, (Q.col _ _ 0).2.2, d2,
    show (fun i : Fin (l + 1) => (z * up ln.le a).val ⟨l, by omega⟩ (i.castLE ln.le)) = lastRow₄ a from funext fun i => (ent Q ln.le z1 a i).symm]
  simp only [ln, and_true]
  linear_combination -s2

end GeneralLinearForms.Proofs₂.CutoffBaseCase
