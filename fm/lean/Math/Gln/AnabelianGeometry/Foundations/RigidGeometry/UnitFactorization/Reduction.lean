import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.Monomials
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem productPowerUnitFactorisation_of (hI : RationalUnitInverses) (hL : LogProductPowerNormalUnitForm) : ProductPowerUnitFactorisation := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' a ε E W n T α w hA hS
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have := W.C.um.1
  have h1n : ‖(1 : W.K)‖ ≤ 1 := W.C.um.2.2.1
  obtain ⟨N, v₁, u₁, v₂, u₂, x, x', y, y', hN, heq, hvu1, hvu2, hxx, hyy, hh1, hh2, hn1, hn2, hu1, hu2,
    hv1A, hu1A, hv2B, hu2B, hxA, hx'A, hxP, hx'P, hyB, hy'B⟩ :=
    hL l f r r' k ρ R P S S' W n w (fun i => ⟨(hA i).1, fun j m => ((hA i).2.1 j m).2⟩) hS
  choose β hβB hβU hβn hβα using fun i => (hA i).2.2.1
  set Ph := CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) with hPh
  have hwP : ∀ i, w i ∈ Ph := fun i j m j' n' => ((hA i).2.1 j m).2.2 j' n'
  have hαP : ∀ i, α i ∈ Ph := fun i j m j' n' => ((hA i).2.1 j m).1.2 j' n'
  have hw' : ∀ i, ∃ z' ∈ Ph, w i * z' = 1 ∧ ‖z'‖ ≤ 1 := fun i =>
    exists_inv_mem_subring_of_norm_sub_one_lt W.C _ _ (hwP i) (lt_of_le_of_lt (hA i).1 hρ1)
  choose w' hw'P hww' _ using hw'
  set mo' : (Fin (r' + 1) → ℤ) → W.K := DiscMonomial₃ W.C.toLr with hmo
  have hmoP : ∀ m, mo' m ∈ Ph := fun m => laurentMonomial_mem_subring W.C _ _ m
  have hmm : ∀ m, mo' m * mo' (-m) = 1 := fun m => discMonomial_mul_neg W.C.toLr m
  set e : Fin n → Fin (r' + 1) → ℤ := fun i j => ((T i).e j : ℤ) with he
  have hα : ∀ i, α i = mo' (e i) * β i * w i := hβα
  have hβP : ∀ i, β i ∈ Ph := by
    intro i
    have : β i = α i * mo' (-e i) * w' i := by
      rw [hα i]; linear_combination -(β i * w i * w' i) * hmm (e i) - (β i) * hww' i
    rw [this]; exact Ph.mul_mem (Ph.mul_mem (hαP i) (hmoP _)) (hw'P i)
  have hβ' : ∀ i, ∃ z ∈ Ph, β i * z = 1 := fun i => hI l f r r' k ρ R P S S' W (β i) (hβB i) (hβU i) (hβn i) (hβP i)
  choose β' hβ'P hββ' using hβ'
  have hβ'B : ∀ i, β' i ∈ W.C.B := by
    intro i
    obtain ⟨z, hz, hβz, _⟩ := hβU i
    have : β' i = z := by linear_combination (z) * hββ' i - (β' i) * hβz
    rw [this]; exact hz
  set ν : Fin (r' + 1) → ℤ := N • ∑ i, e i with hν
  set γ : W.K := (∏ i, α i) ^ N * x' with hγ
  set γ' : W.K := (∏ i, mo' (-e i) * β' i * w' i) ^ N * x with hγ'
  have hαα : ∀ i, α i * (mo' (-e i) * β' i * w' i) = 1 := by
    intro i; rw [hα i]
    linear_combination (β i * β' i * w i * w' i) * hmm (e i) + (β i * β' i) * hww' i + hββ' i
  have hγγ : γ * γ' = 1 := by
    rw [hγ, hγ', mul_mul_mul_comm, ← mul_pow, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun i _ => hαα i)]
    rw [Finset.prod_const_one, one_pow, one_mul, mul_comm]; exact hxx
  have hγu : IsUnit γ := ⟨⟨γ, γ', hγγ, by rw [mul_comm]; exact hγγ⟩, rfl⟩
  have hinv : Ring.inverse γ = γ' := by
    have h := Ring.mul_inverse_cancel γ hγu
    linear_combination (γ') * h - (Ring.inverse γ) * hγγ
  have hprod : (∏ i, α i) ^ N = mo' ν * (∏ i, β i) ^ N * (∏ i, w i) ^ N := by
    rw [Finset.prod_congr rfl (fun i _ => hα i), Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_pow, mul_pow,
      hmo, prod_laurentMonomial, laurentMonomial_pow]
  have hmo0 : mo W.C 0 = 1 := laurentMonomial_zero₂ W.C.toLr
  have hnv : ∀ v : W.K, ‖v - 1‖ ≤ ρ → ‖v‖ ≤ 1 := fun v hv => by
    have : v = (v - 1) + 1 := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv.trans hρ1.le) h1n)
  have hco : ∀ (U : Subring S.K) (hU : IsClosed (U : Set S.K)) (z : W.K), z ∈ CoeffSubringSeries W.C (RationalPart S U) (isClosed_rationalPart S U hU) → ‖z‖ ≤ 1 →
      ∀ j m, W.C.co z j m ∈ U ∧ S.CoverSeriesCondition (W.C.co z j m) := fun U hU z hz hn j m =>
    ⟨(hz j m).1, (norm_co_le_norm W.C.toLr z j m).trans hn, fun j' n' => (hz j m).2 j' n'⟩
  have hu2' : ‖mo' ν * u₂‖ ≤ 1 :=
    (norm_mul_le _ _).trans (mul_le_one₀ (norm_discMonomial_le_one₂ W.C.toLr ν) (norm_nonneg _) hu2)
  have hu2m : mo' ν * u₂ ∈ CoeffSubringSeries W.C (RationalPart S S.C.B) (isClosed_rationalPart_B S) :=
    Subring.mul_mem _ (laurentMonomial_mem_subring W.C _ _ ν) hu2B
  refine ⟨N, ν, γ, (∏ i, β i) ^ N * y, u₁, mo' ν * u₂, v₁, v₂, x', x, hN, ?_, ?_, hγu, ?_, ?_, ?_, ?_, rfl, hx'A, hxA, ?_⟩
  · refine ⟨hh1, hn1, ?_, fun j m => ⟨hco _ (isClosed_subring_A₂ S.C.toCe) u₁ hu1A hu1 j m, hco _ (isClosed_subring_A₂ S.C.toCe) v₁ hv1A (hnv v₁ hn1) j m⟩⟩
    rw [hmo0, mul_comm]; exact hvu1
  · refine ⟨hh2, hn2, ?_, fun j m => ⟨hco _ S.C.um.2.2.2 _ hu2m hu2' j m, hco _ S.C.um.2.2.2 v₂ hv2B (hnv v₂ hn2) j m⟩⟩
    show mo' ν * u₂ * v₂ = mo' ν
    rw [mul_assoc, mul_comm u₂, hvu2, mul_one]
  · exact W.C.B.mul_mem (W.C.B.pow_mem (W.C.B.prod_mem fun i _ => hβB i) N) hyB
  · refine ⟨(∏ i, β' i) ^ N * y', W.C.B.mul_mem (W.C.B.pow_mem (W.C.B.prod_mem fun i _ => hβ'B i) N) hy'B, ?_⟩
    rw [mul_mul_mul_comm, ← mul_pow, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun i _ => hββ' i),
      Finset.prod_const_one, one_pow, one_mul, hyy]
  · rw [hγ, hprod]
    linear_combination (mo' ν * (∏ i, β i) ^ N * x' * u₁ * u₂) * heq + (mo' ν * (∏ i, β i) ^ N * u₂ * y * v₁ * u₁) * hxx
      + (mo' ν * (∏ i, β i) ^ N * u₂ * y) * hvu1 - (mo' ν * (∏ i, β i) ^ N * (∏ i, w i) ^ N * x' * u₁) * hvu2
  · have hγP : γ ∈ Ph := Ph.mul_mem (Ph.pow_mem (Ph.prod_mem fun i _ => hαP i) N) hx'P
    have hγ'P : γ' ∈ Ph := Ph.mul_mem (Ph.pow_mem (Ph.prod_mem fun i _ =>
      Ph.mul_mem (Ph.mul_mem (hmoP _) (hβ'P i)) (hw'P i)) N) hxP
    intro j m j' n'
    rw [hinv]
    exact ⟨hγP j m j' n', hγ'P j m j' n'⟩
  · rw [mul_comm]; exact hxx
end PadicSections.G.LocalCurveModels.Q
