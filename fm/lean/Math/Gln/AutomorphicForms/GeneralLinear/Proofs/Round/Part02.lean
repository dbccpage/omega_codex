import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Part05

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.Round
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Rq GaussianFoundations.Artin IsDedekindDomain.HeightOneSpectrum

namespace RoundPart02
variable {k : Type} [Field k] [NumberField k]

lemma pos {ξ : k} (h0 : ξ ≠ 0) (h : IsSquare (mixedEmbedding k ξ)) : Pos ξ := fun φ => by
  have hφ : ComplexEmbedding.IsReal (Complex.ofRealHom.comp φ) := by
    rw [ComplexEmbedding.isReal_iff]; ext x; simp
  have hw : (InfinitePlace.mk (Complex.ofRealHom.comp φ)).IsReal := InfinitePlace.isReal_mk_iff.2 hφ
  obtain ⟨y, hy⟩ := h
  have h1 : InfinitePlace.embedding_of_isReal hw ξ = y.1 ⟨_, hw⟩ * y.1 ⟨_, hw⟩ := congrArg (fun z => z.1 ⟨_, hw⟩) hy
  have h2 : InfinitePlace.embedding_of_isReal hw ξ = φ ξ := Complex.ofReal_injective (by
    rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hφ]; rfl)
  exact lt_of_le_of_ne (h2 ▸ h1 ▸ mul_self_nonneg _) ((map_ne_zero φ).2 h0).symm

lemma small (S : Finset (Pl k)) (n : ℕ) : ∃ m : k, m ≠ 0 ∧ ∀ v ∈ S, v.valuation k m ≤ WithZero.exp (-(n : ℤ)) := by
  obtain ⟨m, hm, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := ∏ v ∈ S, v.asIdeal ^ n)
    (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero n v.ne_bot)
  refine ⟨m, by simpa using h0, fun v hv => ?_⟩
  rw [show v.valuation k (m : k) = _ from v.valuation_of_algebraMap m, intValuation_le_pow_iff_mem]
  exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv) hm

end RoundPart02
open RoundPart02

theorem l_fin (hb : AdelicAnalysis.St_bas) (hk : Rq.Group01Def1) : ∀ (k : Type) [Field k] [NumberField k] (α : 𝓞 k) (S : Finset (Pl k)),
    (∀ v ∉ S, 2 * α ∉ v.asIdeal) → Gd α S → satakeSystemTheory.Cusp S (ch (leg α)) := fun k _ _ α S hS ⟨n, hn⟩ => by
  obtain ⟨m, h0, hm⟩ := small S (n + 1)
  have hl : ∀ v ∉ S, leg α v = sg α v := fun v hv => ite_eq_right fun e => hS v hv (Ideal.mul_mem_left _ _ e)
  have hval : ∀ (v : Pl k) (x : k), Valued.v (algebraMap k (v.adicCompletion k) x) = v.valuation k x := fun v x =>
    valuedAdicCompletion_eq_valuation' v x
  have hM : ∀ v : Pl k, RankinSelbergDefinitions.pv v (ru (Units.mk0 m h0)).val = algebraMap k _ m := ((hb k).alg m).2.1
  have h1 : WithZero.exp (-((n + 1 : ℕ) : ℤ)) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  refine hk k S (ru (Units.mk0 m h0)) _ (fun v hv => ?_) (fun v hv => ?_) fun ξ ⟨hξ, hsq, hξS⟩ => ?_
  · rw [hl v hv, sg]; split_ifs <;> simp
  · rw [hM, ← not_le, ← norm_one (α := v.adicCompletion k), (((hb k).nrm v _).2.2 _).1, hval, map_one, not_le]
    exact (hm v hv).trans_lt h1
  · have hc : ∀ v ∈ S, v.valuation k (ξ - 1) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := fun v hv => by
      have := hξS v hv
      rw [hM, ← map_one (algebraMap k (v.adicCompletion k)), ← map_sub, (((hb k).nrm v _).2.2 _).1, hval, hval] at this
      exact this.trans (hm v hv)
    rw [← hn ξ hξ (pos hξ hsq) fun v hv => (hc v hv).trans (WithZero.exp_le_exp.2 (by omega)), fa]
    refine finprod_congr fun v => ?_
    by_cases hv : v ∈ S
    · have := (v.valuation k).map_one_add_of_lt ((hc v hv).trans_lt h1)
      rw [add_sub_cancel] at this
      simp [hv, od, this]
    · rw [finprod_eq_if, ite_eq_left hv, hl v hv, ordv, hval, od]

end GeneralLinearForms.Proofs₂.Round
