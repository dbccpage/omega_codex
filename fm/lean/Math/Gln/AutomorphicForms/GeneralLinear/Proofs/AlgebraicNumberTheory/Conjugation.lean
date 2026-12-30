import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ComplexConjugation₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.NumberFieldPlaces

theorem main : ComplexConjugationRules := by
  refine fun k K _ _ _ _ _ => ⟨fun _ x => ⟨_, fun φ => IsCMField.complexEmbedding_complexConj k φ x⟩, fun h x => ?_, fun _ h => ?_,
    fun s hs h1 h2 x => ?_⟩
  · obtain ⟨y, hy⟩ := h (algebraMap k K x)
    refine ⟨Algebra.trace k K y / Module.finrank k K, fun φ => ?_⟩
    let := φ.toAlgebra
    rw [map_div₀, map_natCast, show φ _ = _ from trace_eq_sum_embeddings ℂ, Finset.sum_congr rfl fun σ _ =>
      (hy σ.toRingHom).trans (congrArg conj (σ.commutes x)), Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
    rfl
  · have := isTotallyComplex_of_algebra k K
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 (IsCMField.complexConj_ne_one k)
    obtain ⟨δ, d0, d1⟩ : ∃ δ : K, δ ≠ 0 ∧ ∀ φ : K →+* ℂ, conj (φ δ) = -φ δ :=
      ⟨algebraMap k K (IsCMField.complexConj k x - x), (map_ne_zero _).2 (sub_ne_zero.2 hx), fun φ => by
        have := IsCMField.complexEmbedding_complexConj k (φ.comp (algebraMap k K)) x
        simp only [RingHom.comp_apply] at this
        simp [this]⟩
    have : Algebra.IsQuadraticExtension (maximalRealSubfield K) K := ⟨le_antisymm ((finrank_le_of_span_eq_top (v := ![1, δ])
      (eq_top_iff.2 fun z _ => by
        obtain ⟨y, hy⟩ := h z
        rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
        exact ⟨⟨(z + y) / 2, fun φ => by simp [hy, add_comm, map_ofNat]⟩, ⟨(z - y) / (2 * δ), fun φ => by
          simp [hy, d1, map_ofNat, div_neg, ← neg_div]⟩, by simp only [Subfield.smul_def, smul_eq_mul]; field_simp; ring⟩)).trans_eq
      (by simp)) (Nat.succ_le_of_lt (lt_of_le_of_ne Module.finrank_pos fun e => by
        obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one e.symm one_ne_zero δ
        obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
        have := d1 φ
        rw [Subfield.smul_def, smul_eq_mul, mul_one] at this d0
        exact d0 ((map_eq_zero φ).1 (self_eq_neg.1 ((c.2 φ).symm.trans this)))))⟩
    exact ⟨⟩
  · have : x ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
    induction this using Algebra.adjoin_induction with
    | mem x a => exact h1 x a
    | algebraMap r => exact (h2 r).elim fun y a => ⟨algebraMap k K y, fun φ => a (φ.comp (algebraMap k K))⟩
    | add x y _ _ a b => exact a.elim fun x' a => b.elim fun y' b => ⟨x' + y', fun φ => by simp [a, b]⟩
    | mul x y _ _ a b => exact a.elim fun x' a => b.elim fun y' b => ⟨x' * y', fun φ => by simp [a, b]⟩

end GeneralLinearForms.Proofs₂.ComplexConjugation₂
