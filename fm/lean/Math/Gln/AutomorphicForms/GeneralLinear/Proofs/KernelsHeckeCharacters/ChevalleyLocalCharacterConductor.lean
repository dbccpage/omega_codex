import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.PrescribedLocalBehaviour
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.UnitsAndPowers.Chevalley

open NumberField IsDedekindDomain Filter RamanujanSelberg Polynomial
open scoped Classical

noncomputable section

namespace GeneralLinearForms.Proofs₂.HeckeCharacterChevalleyCongruence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.KernelsHeckeCharacters

variable {k : Type} [Field k] [NumberField k]

lemma order_mul_of_ne_zero₃ (u : Pl k) {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) : ConverseTheoremPreliminaries.placeOrder₆ u (a * b) = ConverseTheoremPreliminaries.placeOrder₆ u a + ConverseTheoremPreliminaries.placeOrder₆ u b := by
  unfold ConverseTheoremPreliminaries.placeOrder₆
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

lemma order_pow_at_place (u : Pl k) (a : k) (n : ℕ) : ConverseTheoremPreliminaries.placeOrder₆ u (a ^ n) = n * ConverseTheoremPreliminaries.placeOrder₆ u a := by
  unfold ConverseTheoremPreliminaries.placeOrder₆
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

lemma deg_lt (N : ℕ) (hN : N.Prime) : 0 < Module.finrank k (CyclotomicField N k) ∧
    Module.finrank k (CyclotomicField N k) < N := by
  have : NeZero N := ⟨hN.ne_zero⟩
  have : NeZero (N : k) := ⟨by exact_mod_cast hN.ne_zero⟩
  have hζ := IsCyclotomicExtension.zeta_spec N k (CyclotomicField N k)
  refine ⟨Module.finrank_pos, ?_⟩
  rw [(hζ.powerBasis k).finrank, IsPrimitiveRoot.powerBasis_dim]
  have hd : minpoly k (IsCyclotomicExtension.zeta N k (CyclotomicField N k)) ∣ cyclotomic N k := by
    apply minpoly.dvd
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hζ.isRoot_cyclotomic hN.pos
  have := natDegree_le_of_dvd hd (cyclotomic_ne_zero N k)
  rw [natDegree_cyclotomic, Nat.totient_prime hN] at this
  have := hN.pos
  omega

theorem main : ConverseTheoremPreliminaries.SUnitsModPowersFinite → ConverseTheoremPreliminaries.PowerInExtensionOfPowerModAlmostAll → ChevalleyCongruencePrime := by
  intro hs hn k _ _ S N hNp
  have hN := hNp.pos
  obtain ⟨R, hRS, hRx⟩ := hs k S N hN
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (N : k) := ⟨by exact_mod_cast hN.ne'⟩
  have hζ := IsCyclotomicExtension.zeta_spec N k (CyclotomicField N k)
  have h1 := fun ρ : k => ChevalleyUnitCongruence.one_rho hn S (CyclotomicField N k) N hN _ hζ ρ
  choose Tf hTd hTf using h1
  refine ⟨R.biUnion Tf, (Finset.disjoint_biUnion_left _ _ _).2 (fun ρ _ => hTd ρ), ?_⟩
  intro x hx hT u
  obtain ⟨ρ, hρ, y, hy, rfl⟩ := hRx x hx
  obtain ⟨w, hw⟩ := hTf ρ y hy 1 (fun v hv => by
    rw [pow_one]; exact hT v (Finset.mem_biUnion.2 ⟨ρ, hρ, hv⟩))
  have hρ0 : ρ ≠ 0 := (hRS ρ hρ).1
  have e : (Algebra.norm k w) ^ N = ρ ^ Module.finrank k (CyclotomicField N k) := by
    rw [← map_pow, hw, Algebra.norm_algebraMap]
  have e2 := congrArg (ConverseTheoremPreliminaries.placeOrder₆ u) e
  rw [order_pow_at_place, order_pow_at_place] at e2
  obtain ⟨d0, dN⟩ := deg_lt (k := k) N hNp
  have hc : IsCoprime (N : ℤ) (Module.finrank k (CyclotomicField N k) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime, Nat.Prime.coprime_iff_not_dvd hNp]
    exact fun h => absurd (Nat.le_of_dvd d0 h) (by omega)
  have h3 : (N : ℤ) ∣ ConverseTheoremPreliminaries.placeOrder₆ u ρ := hc.dvd_of_dvd_mul_left ⟨_, e2.symm⟩
  rw [order_mul_of_ne_zero₃ u hρ0 (pow_ne_zero _ hy.1), order_pow_at_place]
  exact dvd_add h3 (dvd_mul_right _ _)

end GeneralLinearForms.Proofs₂.HeckeCharacterChevalleyCongruence
