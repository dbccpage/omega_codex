import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CharacterCongruence.Embeddings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharCongruenceEmbeddings
open NumberField IsDedekindDomain
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArtinAllFieldsProofs.ResidualEigenfunction
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {p : ℕ} [hp : Fact p.Prime]

private theorem pow_sub_pow_le (a b : AutomorphyLiftingStatement.Ql p) (N : ℕ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a ^ N - b ^ N‖ ≤ ‖a - b‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : a ^ (N + 1) - b ^ (N + 1) = a ^ N * (a - b) + (a ^ N - b ^ N) * b := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ih

theorem pow_near {w : Pl k} (hq : (SymplecticTransfer.qv w : ℝ) = (p : ℝ) ^ 2) (σ : Emb p w) {d : Fv k w}
    (hd : Valued.v d = 1) : IsNearOne₂ (ext σ d ^ (p ^ 2 - 1)) := by
  obtain ⟨y, hy⟩ : ∃ y : k, Valued.v (algebraMap k (Fv k w) y - d) < 1 := by
    have hU : {z : Fv k w | Valued.v (z - d) < 1} ∈ nhds d :=
      (Valued.mem_nhds).2 ⟨1, fun z hz => by simpa using hz⟩
    obtain ⟨z, hz, ⟨y, rfl⟩⟩ := mem_closure_iff_nhds.1 ((HeightOneSpectrum.denseRange_algebraMap k w) d) _ hU
    exact ⟨y, hz⟩
  have hvy : HeightOneSpectrum.valuation k w y ≤ 1 := by
    rw [← CharactersWithLocalConditions.valued_loc w y]
    have e : algebraMap k (Fv k w) y = (algebraMap k (Fv k w) y - d) + d := by ring
    rw [e]
    exact le_trans (Valued.v.map_add _ _) (max_le hy.le hd.le)
  obtain ⟨x, hx⟩ : ∃ a : 𝓞 k, Valued.v (algebraMap k (Fv k w) (a : k) - algebraMap k (Fv k w) y) < 1 := by
    obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_adicValued_sub_lt_of_adicValued_le_one k w
      (x := (WithVal.equiv (HeightOneSpectrum.valuation k w)).symm y) 1 hvy
    exact ⟨a, ha⟩
  have hdx : Valued.v (d - algebraMap k (Fv k w) (x : k)) < 1 := by
    have e : d - algebraMap k (Fv k w) (x : k) =
        -((algebraMap k (Fv k w) y - d) + (algebraMap k (Fv k w) (x : k) - algebraMap k (Fv k w) y)) := by ring
    rw [e, Valuation.map_neg]
    exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hy hx)
  have hxw : (x : 𝓞 k) ∉ w.asIdeal := by
    intro hmem
    have h1 : Valued.v (algebraMap k (Fv k w) (x : k)) < 1 := by
      rw [CharactersWithLocalConditions.valued_loc]
      exact (HeightOneSpectrum.valuation_lt_one_iff_mem w x).2 hmem
    have e : d = (d - algebraMap k (Fv k w) (x : k)) + algebraMap k (Fv k w) (x : k) := by ring
    have h2 : Valued.v d < 1 := by
      rw [e]
      exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hdx h1)
    rw [hd] at h2
    exact lt_irrefl _ h2
  have hN : Ideal.absNorm w.asIdeal = p ^ 2 := by
    have h : ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) = ((p ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact hq
    exact_mod_cast h
  have hF : (x : 𝓞 k) ^ (p ^ 2 - 1) - 1 ∈ w.asIdeal := by
    have := w.isMaximal
    let _ : Field (𝓞 k ⧸ w.asIdeal) := Ideal.Quotient.field _
    have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
    let _ := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
    have hc : Fintype.card (𝓞 k ⧸ w.asIdeal) = p ^ 2 := by
      rw [← hN, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, sub_eq_zero]
    have h0 : Ideal.Quotient.mk w.asIdeal (x : 𝓞 k) ≠ 0 := fun h => hxw (Ideal.Quotient.eq_zero_iff_mem.1 h)
    have := FiniteField.pow_card_sub_one_eq_one _ h0
    rwa [hc] at this
  have h4 : ‖σ.1 (x : k) ^ (p ^ 2 - 1) - 1‖ < 1 := by
    have hF' : (x : 𝓞 k) ^ (p ^ 2 - 1) - 1 ∈ (DefiniteUnitaryGroup.placeOfEmbedding₄ σ.1).asIdeal := by rw [σ.2]; exact hF
    have := (ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.mem_placeOfEmbedding_asIdeal_iff σ.1 ((x : 𝓞 k) ^ (p ^ 2 - 1) - 1)).1 hF'
    simpa using this
  have h5 : ‖ext σ d - σ.1 (x : k)‖ < 1 := by
    rw [← ext_alg σ (x : k), ← map_sub]
    exact ext_lt σ hdx
  have hn1 : ‖ext σ d‖ = 1 := ext_norm_one σ hd
  have hn2 : ‖σ.1 (x : k)‖ ≤ 1 := by
    have e : σ.1 (x : k) = ext σ d + -(ext σ d - σ.1 (x : k)) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn1.le ?_)
    rw [norm_neg]
    exact h5.le
  exact IsNearOne₂.of_near (b := σ.1 (x : k) ^ (p ^ 2 - 1)) h4
    (lt_of_le_of_lt (pow_sub_pow_le _ _ _ hn1.le hn2) h5)

end ArtinAllFieldsProofs.CharCongruenceEmbeddings
