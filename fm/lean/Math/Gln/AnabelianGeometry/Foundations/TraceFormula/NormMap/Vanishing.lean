import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part02
import Gln.AnabelianGeometry.Foundations.LFunctions.CurveZetaFunction.ClassSums
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.LowCoefficients
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.PowerSeriesFactorization
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.InverseRootFactorization
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.PowerSeriesUniqueness
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.LogarithmicDerivative
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open FunctionFieldLFunctionRoots
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] (χ : Multiplicative (B.HDiv ka K) →* ℂˣ)

theorem finsum_prod_eq_finsum_effective_char (n : ℕ) : ∑ᶠ (E : P ka K →₀ ℕ) (_ : (E.sum fun x k => k * x.deg) = n), (E.prod fun x k => hC {(χ (.ofAdd (Finsupp.single x 1)) : ℂ)} k) =
    ∑ᶠ E ∈ {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = n}, (χ (.ofAdd E) : ℂ) := by
  let φ : (P ka K →₀ ℕ) →+ B.HDiv ka K := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
  have h1 : ∀ E x, φ E x = E x := fun _ _ => rfl
  have h2 : ∀ E, (φ E).deg = ((E.sum fun x k => k * x.deg : ℕ) : ℤ) := fun E => by
    show (Finsupp.mapRange _ (map_zero (Nat.castAddMonoidHom ℤ)) E).sum _ = _
    rw [Finsupp.sum_mapRange_index (by simp)]; simp [Finsupp.sum]
  refine finsum_mem_eq_of_bijOn φ ⟨fun E hE => ⟨fun x => by simp [h1], (h2 E).trans (congrArg _ hE)⟩,
    fun E _ F _ h => Finsupp.ext fun x => by simpa [h1] using congrArg (· x) h, fun E hE => ?_⟩ fun E _ => ?_
  · have : φ (E.mapRange Int.toNat rfl) = E := Finsupp.ext fun x => Int.toNat_of_nonneg (hE.1 x)
    exact ⟨_, Int.natCast_inj.1 ((h2 _).symm.trans (this.symm ▸ hE.2)), this⟩
  · conv_rhs => rw [← Finsupp.sum_single E]
    simp only [Finsupp.sum, Finsupp.prod, map_sum, ofAdd_sum, map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    have : φ (.single x (E x)) = E x • .single x 1 := by simp [φ]
    rw [this, ofAdd_nsmul, map_pow]; simp [hC]

theorem finsum_effective_char_eq_zero_of_large_deg [Finite ka] (hK : B.IsFunField ka K) (h1 : ∀ D ∈ B.Prin ka K, χ (.ofAdd D) = 1) {D : B.HDiv ka K} (h2 : D.deg = 0)
    (h3 : χ (.ofAdd D) ≠ 1) : ∃ c : ℕ, ∀ n : ℕ, c < n → ∑ᶠ E ∈ {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = n}, (χ (.ofAdd E) : ℂ) = 0 := by
  obtain ⟨g, K0, om, hW⟩ := weilDifferentialExists_holds base_holds ka K hK
  have hb := base_holds ka K hK
  have hf := functionFieldDivisorFiniteness_holds ka K hK
  refine ⟨K0.deg.toNat, fun n hn => ?_⟩
  let f : DivisorClassGroup ka K → ℂ := fun c => χ (.ofAdd c.out)
  have f1 : ∀ E : B.HDiv ka K, f E = χ (.ofAdd E) := fun E => by
    have := h1 _ ((divisorClass_mk_eq_mk_iff _ _).1 (divisorClass_mk_out (E : DivisorClassGroup ka K)))
    rw [ofAdd_sub, map_div, div_eq_one] at this
    exact congrArg Units.val this
  have f2 : ∑ c ∈ divisorClassesOfDegree hb hf n, f c = 0 := by
    have : ∑ c ∈ divisorClassesOfDegree hb hf n, f c * χ (.ofAdd D) = ∑ c ∈ divisorClassesOfDegree hb hf n, f c := by
      refine Finset.sum_equiv (Equiv.addRight (D : DivisorClassGroup ka K)) (fun c => by simp [mem_divisorClassesOfDegree, divisorClassDegree_mk, h2]) fun c _ => ?_
      obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective c
      rw [Equiv.coe_addRight]
      simp only [← QuotientAddGroup.mk_add, f1, ofAdd_add, map_mul, Units.val_mul]
    rw [← Finset.sum_mul] at this
    by_contra h
    exact h3 (Units.ext (by simpa [h] using this))
  have hq : 1 < Nat.card ka := Finite.one_lt_card
  rw [finsum_mem_eq_finite_toFinset_sum _ (hf.1 n), ← Finset.sum_fiberwise_of_maps_to (g := fun E : B.HDiv ka K => (E : DivisorClassGroup ka K)) (t := divisorClassesOfDegree hb hf n)
    fun E hE => (mem_divisorClassesOfDegree _ _ _ _).2 ((Set.Finite.mem_toFinset _).1 hE).2,
    ← mul_zero (((Nat.card ka ^ (n + 1 - g).toNat - 1) / (Nat.card ka - 1) : ℕ) : ℂ), ← f2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [mem_divisorClassesOfDegree] at hc
  rw [Finset.sum_congr rfl (g := fun _ => f c) fun E hE => by rw [← f1, (Finset.mem_filter.1 hE).2], Finset.sum_const, nsmul_eq_mul]
  congr 2
  have hd : B.HDiv.deg c.out = n := by rw [← divisorClassDegree_mk hb, divisorClass_mk_out, hc]
  have h4 := hW.2.2.2.2.2.2.2 c.out
  have h5 : (K0 - c.out).deg = K0.deg - B.HDiv.deg c.out := map_sub (B.degHom ka K) _ _
  rw [hb.2.2.1 (K0 - c.out) (by omega), finrank_bot] at h4
  have h6 : divisorClassDim c = (n + 1 - g).toNat := by unfold divisorClassDim; omega
  rw [← h6, ← ncard_effective_in_class_mul_add_one hb c, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega), ← Set.ncard_coe_finset]
  congr 1
  ext E
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [← divisorClassDegree_mk hb, h.2, hc]⟩, h.2⟩⟩

theorem baseChangeNormClaim_holds : BaseChangeNormClaim := by
  intro ka K _ _ _ _ χ hK h1 ⟨D, h2, h3⟩
  obtain ⟨c, hc⟩ := finsum_effective_char_eq_zero_of_large_deg χ hK h1 h2 h3
  have hd : ∀ v : P ka K, 1 ≤ v.deg := fun v => ((base_holds ka K hK).2.2.2.2.2.2.1 v).1
  obtain ⟨C, hC⟩ := (functionFieldDivisorFiniteness_holds ka K hK).2.2
  have hE := eul_holds ℂ (P ka K) (·.deg) hd (fun n => (hC n).1) fun x => {(χ (.ofAdd (Finsupp.single x 1)) : ℂ)}
  simp only [finsum_prod_eq_finsum_effective_char] at hE
  generalize ha : (fun n : ℕ => ∑ᶠ E ∈ {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = n}, (χ (.ofAdd E) : ℂ)) = a at hE
  have a0 : a 0 = 1 := by
    have : {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = (0 : ℕ)} = {0} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨le_rfl, by simp [B.HDiv.deg]⟩, fun E h => divisor_eq_zero_of_nonneg_of_deg_eq_zero₃ hd h.1 h.2⟩
    rw [← ha]; simp only [this, finsum_mem_singleton]; simp
  have h4 := (reciprocalRoots_factor (P := truncPolynomial a c) (by simp [coeff_truncPolynomial, a0])).1
  generalize (truncPolynomial a c).roots.map (·⁻¹) = Z at h4
  have h5 := (powerSeries_eq_iff_logDeriv_eq _ _ (by simpa using a0) hE Z 0).2 (by
    rw [← coe_truncPolynomial_eq_mk a c (ha ▸ hc), h4, coe_prod_one_sub_C_mul_X]; simp [prodOneSubSeries])
  refine ⟨Z, fun m hm => ?_⟩
  simpa [powerSumSeries, psm, show m ≠ 0 by omega] using congrArg (PowerSeries.coeff m) h5
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
