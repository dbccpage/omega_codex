import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniformPeriodApproximation.BaseChange
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.DeformedFamily

open Filter Topology
open scoped TensorProduct Matrix

set_option maxHeartbeats 800000

noncomputable section
namespace ArtinAllFieldsProofs.BoundedSuccessiveApproximation
open PadicHodge PadicHodge.Z PadicHodge.G
variable {p : ℕ} [Fact p.Prime]

variable (p) in
@[reducible] def algB : Algebra ℤ_[p] (B0 p) := (W.zB p ℤ_[p]).toAlgebra
variable (p) in
@[reducible] def bdRPlusPadicIntAlgebra : Algebra ℤ_[p] (BdRPlus p) := ((aD p).comp (algebraMap ℤ_[p] (Ainf p))).toAlgebra
attribute [local instance] algB bdRPlusPadicIntAlgebra

theorem hM0 : T.AmaxCoefficientProperties p ℤ_[p] := PadicHodge.max ℤ_[p] coef_padicInt₂
theorem hD0 : T.DeRhamRingEmbedding p ℤ_[p] := drs ℤ_[p] coef_padicInt₂
theorem hF0 : T.FundamentalExactSequence p ℤ_[p] := PadicHodge.fs ℤ_[p] coef_padicInt₂

theorem ι_eq (x : B0 p) : ιH hD0 x = eD (ιp x) := by
  rw [ιH_eq, ← coe_bmaxToDeRham_eq_iota coef_padicInt₂]; exact (eD.apply_symm_apply _).symm
theorem eD_aD_eq_rD_iR (r : Ainf p) : eD (aD p r) = coeffAinfToBdRPlus p ℤ_[p] (iR p _ r) := jD_aD_eq_rD_iR r
theorem eD_xB_eq_xiD : eD (xiBdRPlus p) = xiD p ℤ_[p] := jD_xB_eq_xiD

def G0 (k : ℕ) (a : ℤ) : AddSubgroup (BdRPlus p) where
  carrier := {y | eD y ∈ PrimeXiPowerSubgroup hD0 k a}
  zero_mem' := by rw [Set.mem_setOf_eq, map_zero]; exact zero_mem _
  add_mem' {x y} hx hy := by rw [Set.mem_setOf_eq, map_add]; exact add_mem hx hy
  neg_mem' {x} hx := by rw [Set.mem_setOf_eq, map_neg]; exact neg_mem hx

theorem mem_G0 {k : ℕ} {a : ℤ} {y : BdRPlus p} : y ∈ G0 k a ↔ eD y ∈ PrimeXiPowerSubgroup hD0 k a := Iff.rfl
theorem G0_mono {k k' : ℕ} {a b : ℤ} (h : k ≤ k') (h' : a ≤ b) : G0 (p := p) k' b ≤ G0 k a :=
  fun y hy => mem_G0.2 (GD_le_GD_of_le_of_le hD0 h h' (mem_G0.1 hy))
theorem G0_mul {k : ℕ} {a b : ℤ} {x y : BdRPlus p} (hx : x ∈ G0 k a) (hy : y ∈ G0 k b) : x * y ∈ G0 k (a + b) :=
  mem_G0.2 (by rw [map_mul]; exact mul_mem_deRhamLattice hD0 (mem_G0.1 hx) (mem_G0.1 hy))
theorem G0_xi (k : ℕ) (a : ℤ) (d : BdRPlus p) : xiBdRPlus p ^ k * d ∈ G0 k a :=
  mem_G0.2 (by rw [map_mul, map_pow, eD_xB_eq_xiD]; exact ⟨0, eD d, by rw [map_zero, mul_zero, zero_add]⟩)
theorem prime_mul_mem_FB {a : ℤ} {x : BmaxPlusWithCoefficients p ℤ_[p]} (h : x ∈ FB p ℤ_[p] a) : (p : BmaxPlusWithCoefficients p ℤ_[p]) * x ∈ FB p ℤ_[p] a := by
  have h1 := mul_mem_scaledAmaxLattice (algebraMap_mem_FB_zero (p : AmaxWithCoefficients p ℤ_[p])) h
  rwa [map_natCast, zero_add] at h1
theorem G0_iota (k : ℕ) {a : ℤ} {x : B0 p} (hx : x ∈ FB p ℤ_[p] a) : ιp x ∈ G0 k (a - k) := by
  have h := (PadicHodge.ab (hM0 (p := p)) hD0 hF0).iota k hx
  rw [mem_G0, ← ι_eq]
  exact h
theorem G0_bdd (k : ℕ) (y : BdRPlus p) : ∃ a, y ∈ G0 k a :=
  ((PadicHodge.ab (hM0 (p := p)) hD0 hF0).bdd k (eD y)).imp fun _ h => mem_G0.2 h
theorem G0_sep (k : ℕ) (a : ℤ) (y : BdRPlus p) (h : ∀ q : ℕ, y ∈ G0 k (a + q)) : xiBdRPlus p ^ k ∣ y := by
  have h1 := (PadicHodge.ab (hM0 (p := p)) hD0 hF0).sep k a (eD y) fun q => mem_G0.1 (h q)
  rw [← map_dvd_iff (eD (p := p)), map_pow, eD_xB_eq_xiD]
  exact h1
theorem G0_div (k : ℕ) (a : ℤ) (z : BdRPlus p) (hz : xiBdRPlus p ^ k * z ∈ G0 (2 * k) a) : z ∈ G0 k a := by
  rw [mem_G0, map_mul, map_pow, eD_xB_eq_xiD] at hz
  exact mem_G0.2 ((PadicHodge.ab (hM0 (p := p)) hD0 hF0).div k a (eD z) hz)
theorem G0_fs1 (k : ℕ) : ∃ c : ℕ, ∀ a, ∀ y ∈ G0 k a, ∃ x ∈ FB p ℤ_[p] (a - c),
    (mφ p ℤ_[p]).B x = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ k * x ∧ xiBdRPlus p ^ k ∣ ιp x - y := by
  obtain ⟨c, hc⟩ := (PadicHodge.ab (hM0 (p := p)) hD0 hF0).fs1 k
  refine ⟨c, fun a y hy => ?_⟩
  obtain ⟨x, h1, h2, h3⟩ := hc a (eD y) (mem_G0.1 hy)
  refine ⟨x, h1, h2, ?_⟩
  rw [← map_dvd_iff (eD (p := p)), map_pow, eD_xB_eq_xiD, map_sub, ← ι_eq]
  exact h3

variable (p) in
def S0 : Ab (B0 p) (BdRPlus p) where
  π := p
  ι := ιp
  φ := (mφ p ℤ_[p]).B
  ξ := xiBdRPlus p
  F := FB p ℤ_[p]
  G := G0
  Fmono := FB_le_FB_of_le
  Gmono := G0_mono
  Filtration_mul_mem := G0_mul
  Gxi := G0_xi
  φF := map_mem_FB_of_mem_FB _
  πF := prime_mul_mem_FB
  complete := exists_limit_of_sub_mem_FB_add hM0
  sepB := eq_zero_of_forall_mem_FB_add hM0
  iota := G0_iota
  bdd := G0_bdd
  sep := G0_sep
  div := G0_div
  fs1 := G0_fs1

end ArtinAllFieldsProofs.BoundedSuccessiveApproximation
