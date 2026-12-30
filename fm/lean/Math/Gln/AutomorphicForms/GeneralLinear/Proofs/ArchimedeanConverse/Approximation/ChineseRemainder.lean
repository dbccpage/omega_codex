import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.Gluing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeepLevelChineseRemainder
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k]

theorem nat_le (hb : AdeleComponentProperties k) (v : Pl k) (r : ℕ) : ‖(r : v.adicCompletion k)‖ ≤ 1 :=
  ((hb.nrm v _).1).2 (natCast_mem _ r)

theorem nat_lt (hb : AdeleComponentProperties k) (v : Pl k) : ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion k)‖ < 1 := by
  have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k) ∈ v.asIdeal := Ideal.absNorm_mem _
  have h2 : v.valuation k (algebraMap (𝓞 k) k ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k)) < 1 := (v.valuation_lt_one_iff_mem _).2 h1
  have h3 : Valued.v (((algebraMap (𝓞 k) k ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k) : k)) : v.adicCompletion k) < 1 := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact h2
  have e : (((algebraMap (𝓞 k) k ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k) : k)) : v.adicCompletion k) = ((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion k) := by
    rw [map_natCast]; exact map_natCast (algebraMap k (v.adicCompletion k)) _
  rw [e] at h3
  by_contra hc
  have h4 : ‖(1 : v.adicCompletion k)‖ ≤ ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion k)‖ := by rw [norm_one]; exact not_lt.1 hc
  have := (((hb.nrm v (1 : v.adicCompletion k)).2.2 _).1).1 h4
  rw [map_one] at this
  exact absurd h3 (not_lt.2 this)

theorem deep (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, N ≠ 0 ∧ ∀ u ∈ S, ‖(N : u.adicCompletion k)‖ ≤ ε := by
  have hj : ∀ u : Pl k, ∃ j : ℕ, ‖((Ideal.absNorm u.asIdeal : ℕ) : u.adicCompletion k)‖ ^ j < ε := fun u => exists_pow_lt_of_lt_one hε (nat_lt hb u)
  choose j hj using hj
  refine ⟨∏ u ∈ S, Ideal.absNorm u.asIdeal ^ j u, Finset.prod_ne_zero_iff.2 fun u _ => pow_ne_zero _ (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact u.ne_bot), fun u hu => ?_⟩
  rw [← Finset.mul_prod_erase S _ hu]
  push_cast
  rw [norm_mul, norm_pow]
  have h2 : ‖∏ x ∈ S.erase u, ((Ideal.absNorm x.asIdeal : ℕ) : u.adicCompletion k) ^ j x‖ ≤ 1 := by
    have := nat_le hb u (∏ x ∈ S.erase u, Ideal.absNorm x.asIdeal ^ j x)
    push_cast at this; exact this
  calc _ ≤ ‖((Ideal.absNorm u.asIdeal : ℕ) : u.adicCompletion k)‖ ^ j u * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ ε := by rw [mul_one]; exact (hj u).le

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_sa → ChineseRemainderAtPlaces := by
  intro hbas hsa k _ _ S x ε hε
  have hb := hbas k
  obtain ⟨N, hN0, hN⟩ := deep hb S ε hε
  obtain ⟨X, _, hX⟩ := hb.ex 0 (fun u => if u ∈ S then x u else 0) (by
    have : ∀ᶠ u in cofinite, u ∉ S := S.finite_toSet.compl_mem_cofinite
    exact this.mono fun u hu => by simp [hu])
  have hNk : (N : k) ≠ 0 := by exact_mod_cast hN0
  obtain ⟨ξ, hξ, _⟩ := (hsa k).1 (algebraMap k (Ad k) (N : k)⁻¹ * X)
  have hI : ∀ u, ‖pv u (algebraMap k (Ad k) ξ + algebraMap k (Ad k) (N : k)⁻¹ * X)‖ ≤ 1 := hξ.2
  have hNu : ∀ u : Pl k, pv u (algebraMap k (Ad k) (N : k)) = (N : u.adicCompletion k) := fun u => by rw [map_natCast, map_natCast]
  have hinv : ∀ u : Pl k, pv u (algebraMap k (Ad k) (N : k)) * pv u (algebraMap k (Ad k) (N : k)⁻¹) = 1 := fun u => by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hNk, map_one, map_one]
  have key : ∀ u, cv u (-(N : k) * ξ) - pv u X = -((N : u.adicCompletion k) * pv u (algebraMap k (Ad k) ξ + algebraMap k (Ad k) (N : k)⁻¹ * X)) := fun u => by
    show pv u (algebraMap k (Ad k) (-(N : k) * ξ)) - _ = _
    rw [map_mul, map_neg, map_mul, map_neg, map_add, map_mul, ← hNu u]
    linear_combination (pv u X) * hinv u
  refine ⟨-(N : k) * ξ, fun u hu => ?_, fun u hu => ?_⟩
  · have := key u
    rw [hX u, if_pos hu] at this
    rw [this, norm_neg, norm_mul]
    calc _ ≤ ε * 1 := mul_le_mul (hN u hu) (hI u) (norm_nonneg _) hε.le
      _ = ε := mul_one _
  · have := key u
    rw [hX u, if_neg hu, sub_zero] at this
    rw [this, norm_neg, norm_mul]
    calc _ ≤ 1 * 1 := mul_le_mul (nat_le hb u N) (hI u) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one _

end GeneralLinearForms.Proofs₂.DeepLevelChineseRemainder
