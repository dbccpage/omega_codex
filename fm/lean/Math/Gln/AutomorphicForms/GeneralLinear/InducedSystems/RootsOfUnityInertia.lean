import Gln.AutomorphicForms.GeneralLinear.InducedSystems.TowerStatements
import Gln.AutomorphicForms.GeneralLinear.Group01.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.TowerIntegers

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.CyclotomicInertiaOrder

theorem pow_eq_one_of_mem {R : Type} [CommRing R] [IsDomain R] (P : Ideal R) {j : ℕ} {ζ : R} (hj : 0 < j)
    (hζ : IsPrimitiveRoot ζ j) (hP : (j : R) ∉ P) (i : ℕ) (h : ζ ^ i - 1 ∈ P) : ζ ^ i = 1 := by
  by_contra hne
  apply hP
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hr : ζ ^ i = ζ ^ (i % (n + 1)) := by
    conv_lhs => rw [← Nat.div_add_mod i (n + 1), pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hpos : i % (n + 1) ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hr
    exact hne hr
  have hlt : i % (n + 1) < n + 1 := Nat.mod_lt _ hj
  have hprod := hζ.prod_one_sub_pow_eq_order
  have hmem : i % (n + 1) - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hdvd := Finset.dvd_prod_of_mem (fun k => 1 - ζ ^ (k + 1)) hmem
  rw [hprod] at hdvd
  have h1 : (1 : R) - ζ ^ (i % (n + 1) - 1 + 1) ∈ P := by
    rw [show i % (n + 1) - 1 + 1 = i % (n + 1) by omega, ← hr, ← neg_sub]
    exact P.neg_mem h
  have := Ideal.mem_of_dvd P hdvd h1
  exact_mod_cast this

section
variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

theorem card_inertia_eq_ramificationIdx₂ [IsGalois k L] (W : Pl L) : Nat.card (W.asIdeal.inertia Gal(L/k)) = W.asIdeal.ramificationIdx (𝓞 k) := by
  have : W.asIdeal.LiesOver (W.under (𝓞 k)).asIdeal := ⟨rfl⟩
  have : W.asIdeal.IsPrime := W.isPrime
  have : (W.under (𝓞 k)).asIdeal.IsPrime := (W.under (𝓞 k)).isPrime
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/k)) (W.under (𝓞 k)).asIdeal W.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx (W.under (𝓞 k)).asIdeal W.asIdeal Gal(L/k)]

theorem int_root {n : ℕ} (hn : 0 < n) {ζ : L} (hζ : IsPrimitiveRoot ζ n) :
    ∃ z : 𝓞 L, IsPrimitiveRoot z n ∧ (z : L) = ζ :=
  ⟨⟨ζ, hζ.isIntegral hn⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 L) L) hζ
    (FaithfulSMul.algebraMap_injective _ _), rfl⟩

end

end GeneralLinearForms.Proofs₂.CyclotomicInertiaOrder
