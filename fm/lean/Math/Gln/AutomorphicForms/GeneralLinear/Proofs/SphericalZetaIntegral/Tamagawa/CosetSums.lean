import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalZetaIntegral.Tamagawa.IntegralCosets
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.Coefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.ZonalFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.HaarMeasure.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.HermiteNormalForm.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.TamagawaSumProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.SphericalZetaIntegral GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem completeSymmPow_one (e : ℕ → ℂ) (m j : ℕ) : hsn e m 1 j = hs e m j := by
  show ∑ i ∈ Finset.range (j + 1), hs e m i * hsn e m 0 (j - i) = _
  rw [Finset.sum_eq_single j]
  · simp [hsn]
  · intro i hi hij
    have : j - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
    simp [hsn, this]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self j)) h

theorem hs_zero (e : ℕ → ℂ) (j : ℕ) : hs e 0 (j + 1) = 0 := by
  rw [hs]; simp

theorem norm1 (h1 : NumberFieldPlaces.St_q1) (hc : AdelicAnalysis.St_cmp) (hiwa : SymmetricFunctions.LocalIwasawaDecomposition₃) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) (hherm : MatrixZetaIntegrals.St_herm) (hzon : LocalSphericalIntegrals.ZonalFunctionIntegral) (htam : MatrixZetaIntegrals.TamagawaUnramifiedZeta) (hhsn : CompleteSymmetricPowerSeries)
    {ϖ : (kv v)ˣ} (hU : Unif v ϖ) (a : Multiset ℂ) (hcard : a.card = n) (hprod : a.prod ≠ 0) (ω : GL (Fin n) (kv v) → ℂ) (hS : Sph ϖ a ω) (ho : ω 1 = 1) (j : ℕ) :
    ∑ x ∈ (fin (n := n) h1 hc hiwa hm hherm hU (j : ℤ)).toFinset, ω x.out = hs (fun i => a.esymm i) n j * ((√(q v) : ℂ) ^ ((n : ℤ) - 1)) ^ j := by
  obtain ⟨mS, bS, ν, pν, cK, -, hz⟩ := hzon k v n ϖ hU
  obtain ⟨hcont, hZ⟩ := hz a ω hS ho
  obtain ⟨C, hCb, hCs⟩ := hhsn n 1 a hcard
  set c : ℂ := (√(q v) : ℂ) ^ ((n : ℤ) - 1) with hcdef
  set e : ℕ → ℂ := fun i => a.esymm i with hedef
  have C0 : 0 ≤ C := by have := (norm_nonneg _).trans (hCb 1); simpa using this
  set Bz : ℝ := (a.map norm).sum with hBz
  have hBz1 : ∀ z ∈ a, ‖z‖ ≤ Bz := fun z hz' =>
    Multiset.single_le_sum (fun x hx => by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact norm_nonneg y) _ (Multiset.mem_map_of_mem _ hz')
  have hBz0 : 0 ≤ Bz := Multiset.sum_nonneg fun x hx => by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact norm_nonneg y
  set D : ℝ := (‖c‖ + 1) * (Bz + C + 1) with hD
  have hD0 : 0 < D := by positivity
  have key : ∀ X : ℂ, ‖X‖ < 1 / D → ‖X * c‖ * (Bz + C + 1) < 1 := by
    intro X hX
    have h2 := (lt_div_iff₀ hD0).1 hX
    rw [norm_mul]
    have : ‖X‖ * ‖c‖ * (Bz + C + 1) ≤ ‖X‖ * D := by
      rw [hD, mul_assoc]
      gcongr
      linarith
    linarith
  have sA : ∀ X : ℂ, ‖X‖ < 1 / D → HasSum (fun j : ℕ => (∑ x ∈ (fin (n := n) h1 hc hiwa hm hherm hU (j : ℤ)).toFinset, ω x.out) * X ^ j) (eulerFactorPolynomial a (X * c))⁻¹ := by
    intro X hX
    have hk := key X hX
    have u0 : 0 ≤ ‖X * c‖ := norm_nonneg _
    have := regroup h1 hc hiwa hm hherm hU _ X _ (htam k v n ϖ a _ X hU hcard hprod hZ (fun z hz' => by
      rw [norm_mul]
      have := hBz1 z hz'
      nlinarith))
    simp_rw [avg hc hm ν ω hcont hS.1] at this
    exact this
  have sB : ∀ X : ℂ, ‖X‖ < 1 / D → HasSum (fun j : ℕ => (hs e n j * c ^ j) * X ^ j) (eulerFactorPolynomial a (X * c))⁻¹ := by
    intro X hX
    have hk := key X hX
    have u0 : 0 ≤ ‖X * c‖ := norm_nonneg _
    have hlt : C * ‖X * c‖ < 1 := by nlinarith
    have hsum : Summable fun j : ℕ => hsn e n 1 j * (X * c) ^ j := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (mul_nonneg C0 u0) hlt) fun j => ?_
      rw [norm_mul, norm_pow, mul_pow]
      gcongr
      exact hCb j
    have hv := hCs (X * c) (by nlinarith)
    rw [pow_one] at hv
    have := hsum.hasSum
    rw [eq_inv_of_mul_eq_one_left hv] at this
    have e2 : (fun j : ℕ => (hs e n j * c ^ j) * X ^ j) = fun j => hsn e n 1 j * (X * c) ^ j := by
      funext j; rw [completeSymmPow_one, mul_pow]; ring
    rw [e2]; exact this
  have hd : ∀ X : ℂ, ‖X‖ < 1 / D → HasSum (fun j : ℕ => ((∑ x ∈ (fin (n := n) h1 hc hiwa hm hherm hU (j : ℤ)).toFinset, ω x.out) - hs e n j * c ^ j) * X ^ j) 0 := by
    intro X hX
    have := (sA X hX).sub (sB X hX)
    simpa [sub_mul] using this
  exact sub_eq_zero.1 (GeneralLinearForms.Proofs₂.RationalSeriesExtension.uniq _ (1 / D) (by positivity) (fun X hX => (hd X hX).summable) (fun X _ hX => (hd X hX).tsum_eq) j)

end GeneralLinearForms.Proofs₂.TamagawaSumProof
