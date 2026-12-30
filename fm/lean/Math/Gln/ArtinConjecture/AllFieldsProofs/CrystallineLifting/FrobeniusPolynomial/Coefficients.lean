import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open PadicHodge BreuilKisin EichlerShimuraIwahori.CrystallineFrobeniusSpan EichlerShimuraIwahori.FrobeniusBmaxToBcris PeriodModulesAndTowers.PeriodRingRegularity
namespace ArtinAllFieldsProofs.BoundedPeriodFrobeniusPoly
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isUnit_algebraMap_bcris_nonZeroDivisor (y : (ℤ_[p])⁰) : IsUnit (algebraMap ℤ_[p] (Bcris p) y) := by
  have h : (y : ℤ_[p]) ≠ 0 := nonZeroDivisors.ne_zero y.2
  rw [PadicInt.unitCoeff_spec h, map_mul, map_pow, map_natCast]
  exact ((Units.isUnit _).map _).mul (isUnit_p_bcris.pow _)

def qC : ℚ_[p] →ₐ[ℤ_[p]] Bcris p :=
  IsLocalization.liftAlgHom (M := (ℤ_[p])⁰) (S := ℚ_[p]) (f := Algebra.ofId ℤ_[p] (Bcris p)) isUnit_algebraMap_bcris_nonZeroDivisor

def functionalTensorContraction (l : Qp p →ₗ[ℚ_[p]] ℚ_[p]) : EichlerShimuraIwahori.BQ p →ₗ[ℤ_[p]] Bcris p :=
  TensorProduct.lift ((LinearMap.mul ℤ_[p] (Bcris p)).comp (qC.toLinearMap.comp (l.restrictScalars ℤ_[p])))

theorem functionalTensorContraction_tmul (l : Qp p →ₗ[ℚ_[p]] ℚ_[p]) (a : Qp p) (b : Bcris p) :
    functionalTensorContraction l (a ⊗ₜ b) = qC (l a) * b := rfl

theorem span_desc {ι : Type} [Fintype ι] {d : ℕ} (v : Fin d → ι → Qp p) (li : LinearIndependent ℤ_[p] v)
    (a : ι → Qp p) (b : Fin d → Bcris p) (T : Bcris p) (hT : T ≠ 0)
    (eq : ∀ i, ∑ k, v k i ⊗ₜ[ℤ_[p]] b k = a i ⊗ₜ[ℤ_[p]] T) :
    ∃ q : Fin d → ℚ_[p], a = ∑ k, q k • v k ∧ ∀ k, qC (q k) * T = b k := by
  classical
  have li' : LinearIndependent ℚ_[p] v := (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 li
  have key : ∀ l : (ι → Qp p) →ₗ[ℚ_[p]] ℚ_[p], ∑ k, qC (l (v k)) * b k = qC (l a) * T := by
    intro l
    have e : ∀ w : ι → Qp p, l w = ∑ i, l (Pi.single i (w i)) := fun w => by
      rw [← map_sum, Finset.univ_sum_single]
    have := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = _) fun i _ =>
      congrArg (functionalTensorContraction (l.comp (LinearMap.single ℚ_[p] (fun _ : ι => Qp p) i))) (eq i)
    simp only [map_sum, functionalTensorContraction_tmul, LinearMap.comp_apply, LinearMap.coe_single] at this
    rw [Finset.sum_comm] at this
    simp only [← Finset.sum_mul, ← map_sum] at this
    simpa only [← e, map_sum] using this
  have ha : a ∈ Submodule.span ℚ_[p] (Set.range v) := by
    by_contra h
    obtain ⟨l, la, lv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    have h0 : ∀ k, l (v k) = 0 := fun k => by
      have : l (v k) ∈ (Submodule.span ℚ_[p] (Set.range v)).map l :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨k, rfl⟩)
      rwa [lv, Submodule.mem_bot] at this
    have := key l
    simp only [h0, map_zero, zero_mul, Finset.sum_const_zero] at this
    rw [eq_comm, ((Ne.isUnit la).map qC).mul_right_eq_zero] at this
    exact hT this
  obtain ⟨q, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ_[p]).1 ha
  refine ⟨q, rfl, fun j => ?_⟩
  obtain ⟨l, hl⟩ := LinearMap.exists_extend
    ((Finsupp.lapply j).comp (li'.repr) : Submodule.span ℚ_[p] (Set.range v) →ₗ[ℚ_[p]] ℚ_[p])
  have h1 : ∀ k, l (v k) = if k = j then 1 else 0 := fun k => by
    have := LinearMap.congr_fun hl ⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.comp_apply] at this
    rw [this, li'.repr_eq_single k _ rfl]
    simp [Finsupp.single_apply]
  have := key l
  simpa [map_sum, h1] using this.symm

theorem cancel_pow {a : ℕ} {x y : AmaxWithCoefficients p ℤ_[p]} (h : mB p ℤ_[p] ((p : AmaxWithCoefficients p ℤ_[p]) ^ a * x) = mB p ℤ_[p] ((p : AmaxWithCoefficients p ℤ_[p]) ^ a * y)) :
    x = y := by
  apply amax_to_bmaxPlus_injective
  rw [map_mul, map_mul, map_pow, map_natCast] at h
  exact (isUnit_p_bmaxPlusWithCoefficients.pow a).mul_left_cancel h

theorem bd_den (T : BmaxPlusWithCoefficients p ℤ_[p]) (hT : T ≠ 0) : ∃ c₁ : ℕ, ∀ (z : ℤ_[p]) (j : ℕ) (m : AmaxWithCoefficients p ℤ_[p]),
    aB ℤ_[p] z * T = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ j * mB p ℤ_[p] m → (p : ℤ_[p]) ^ j ∣ (p : ℤ_[p]) ^ c₁ * z := by
  obtain ⟨⟨m₀, ⟨_, e, rfl⟩⟩, h0⟩ := IsLocalization.surj (Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p])) T
  replace h0 : T * (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ e = mB p ℤ_[p] m₀ := by simpa using h0
  have m0 : m₀ ≠ 0 := fun h => hT ((isUnit_p_bmaxPlusWithCoefficients.pow e).mul_left_eq_zero.1 (by rw [h0, h, map_zero]))
  obtain ⟨n₀, hn⟩ : ∃ n, ¬ (p : AmaxWithCoefficients p ℤ_[p]) ^ n ∣ m₀ := by
    by_contra h; push Not at h; exact m0 (M_haus h)
  refine ⟨n₀, fun z j m hm => ?_⟩
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  obtain ⟨u, v, rfl⟩ : ∃ (u : ℤ_[p]ˣ) (v : ℕ), z = u * (p : ℤ_[p]) ^ v :=
    ⟨_, _, PadicInt.unitCoeff_spec z0⟩
  by_cases hv : j ≤ n₀ + v
  · exact (pow_dvd_pow _ hv).trans (Dvd.intro (u : ℤ_[p]) (by ring))
  exfalso
  obtain ⟨r, rfl⟩ : ∃ r, j = v + n₀ + r := ⟨j - v - n₀, by omega⟩
  let w : AmaxWithCoefficients p ℤ_[p] := (aM p ℤ_[p]).comp (aR p ℤ_[p]) (↑u⁻¹ : ℤ_[p])
  have hw : aB ℤ_[p] (↑u⁻¹ : ℤ_[p]) = mB p ℤ_[p] w := rfl
  have hu : aB (p := p) ℤ_[p] (↑u⁻¹ : ℤ_[p]) * aB ℤ_[p] (u : ℤ_[p]) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [map_mul, map_pow, map_natCast] at hm
  have key : mB p ℤ_[p] ((p : AmaxWithCoefficients p ℤ_[p]) ^ v * m₀) = mB p ℤ_[p] ((p : AmaxWithCoefficients p ℤ_[p]) ^ v * ((p : AmaxWithCoefficients p ℤ_[p]) ^ (n₀ + r + e) * (w * m))) := by
    simp only [map_mul, map_pow, map_natCast, ← h0, ← hw]
    linear_combination (aB (p := p) ℤ_[p] (↑u⁻¹ : ℤ_[p]) * (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ e) * hm
      - (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ (e + v) * T * hu
  exact hn ⟨(p : AmaxWithCoefficients p ℤ_[p]) ^ (r + e) * (w * m), by rw [cancel_pow key]; ring⟩

theorem span_bd (T : BmaxPlusWithCoefficients p ℤ_[p]) (hT : T ≠ 0) : ∃ c₁ : ℕ, ∀ {ι : Type} [Fintype ι] {d : ℕ} (v : Fin d → ι → Qp p),
    LinearIndependent ℤ_[p] v → ∀ (a : ι → Qp p) (m : Fin d → AmaxWithCoefficients p ℤ_[p]),
    (∀ i, ∑ k, v k i ⊗ₜ[ℤ_[p]] psB (mB p ℤ_[p] (m k)) = a i ⊗ₜ[ℤ_[p]] psB T) →
    ∃ z : Fin d → ℤ_[p], (p : ℤ_[p]) ^ c₁ • a = ∑ k, z k • v k := by
  obtain ⟨c₁, hc⟩ := bd_den T hT
  refine ⟨c₁, fun {ι} _ {d} v li a m eq => ?_⟩
  obtain ⟨q, rfl, hq⟩ := span_desc v li a _ (psB T) (fun h => hT (frobeniusBmaxToBcris_injective (by rw [h, map_zero]))) eq
  have den : ∀ k, ∃ z : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] z = algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ c₁) * q k := fun k => by
    obtain ⟨⟨z, y⟩, hy⟩ := IsLocalization.surj (ℤ_[p])⁰ (q k)
    obtain ⟨u, j, hyj⟩ : ∃ (u : ℤ_[p]ˣ) (j : ℕ), (y : ℤ_[p]) = u * (p : ℤ_[p]) ^ j :=
      ⟨_, _, PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero y.2)⟩
    have h1 : q k * algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ j) = algebraMap ℤ_[p] ℚ_[p] (z * (↑u⁻¹ : ℤ_[p])) := by
      have e1 : algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p]) * algebraMap ℤ_[p] ℚ_[p] (↑u⁻¹ : ℤ_[p]) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [map_mul, ← hy, hyj, map_mul]
      linear_combination (-(q k * algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ j))) * e1
    have h2 : aB ℤ_[p] (z * (↑u⁻¹ : ℤ_[p])) * T = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ j * mB p ℤ_[p] (m k) := by
      apply frobeniusBmaxToBcris_injective
      rw [map_mul, frobeniusBmaxToBcris_padicInt, map_mul psB, map_pow, map_natCast, ← hq k]
      calc _ = qC (algebraMap ℤ_[p] ℚ_[p] (z * (↑u⁻¹ : ℤ_[p]))) * psB T := by rw [AlgHom.commutes]
        _ = _ := by rw [← h1, map_mul, AlgHom.commutes, map_pow, map_natCast]; ring
    obtain ⟨s, hs⟩ := hc _ _ _ h2
    have hp : algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ j) ≠ 0 := by
      simp [(Fact.out : p.Prime).ne_zero]
    refine ⟨s, mul_left_cancel₀ hp ?_⟩
    rw [← map_mul, ← hs, map_mul, mul_left_comm, mul_comm _ (q k), h1]
  choose z hz using den
  refine ⟨z, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ c₁), smul_smul, ← hz, algebraMap_smul]

end
end ArtinAllFieldsProofs.BoundedPeriodFrobeniusPoly
