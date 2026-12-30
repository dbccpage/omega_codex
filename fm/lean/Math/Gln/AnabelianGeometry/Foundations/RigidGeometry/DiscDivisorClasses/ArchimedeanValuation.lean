import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.SimpleZeroFunction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace ArchimedeanComponentValuation
theorem value_mul₂ {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) (x y : L) (c d : K)
    (hx : Val V x c) (hy : Val V y d) : Val V (x * y) (c * d) := by
  have hxV : x ∈ V.1 := PoleOfReducedParameter.mem_of_value V x c hx
  show V.1.valuation (x * y - algebraMap K L (c * d)) < 1
  have e : x * y - algebraMap K L (c * d) = x * (y - algebraMap K L d) + algebraMap K L d * (x - algebraMap K L c) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 hxV)) hy
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 d))) hx
theorem value_pow₂ {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) (x : L) (c : K) (hx : Val V x c) (n : ℕ) :
    Val V (x ^ n) (c ^ n) := by
  induction n with
  | zero =>
    show V.1.valuation (x ^ 0 - algebraMap K L (c ^ 0)) < 1
    simp
  | succ n ih => rw [pow_succ, pow_succ]; exact value_mul₂ V _ _ _ _ ih hx
theorem value_prod₂ {K L ι : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) (s : Finset ι) (x : ι → L) (c : ι → K)
    (h : ∀ i ∈ s, Val V (x i) (c i)) : Val V (∏ i ∈ s, x i) (∏ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty =>
    show V.1.valuation ((∏ i ∈ (∅ : Finset ι), x i) - algebraMap K L (∏ i ∈ (∅ : Finset ι), c i)) < 1
    simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact value_mul₂ V _ _ _ _ (h i (Finset.mem_insert_self i s)) (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))
theorem valuation_eq_one_of_value_ne_zero {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) (x : L) (c : K) (hx : Val V x c)
    (hc : c ≠ 0) : V.1.valuation x = 1 := by
  have e : x = algebraMap K L c + (x - algebraMap K L c) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left, DiscFunctionNormalization.cval V c hc]
  rw [DiscFunctionNormalization.cval V c hc]; exact hx
theorem value_sub_const₂ {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) (x : L) (c e : K) (hx : Val V x c) :
    Val V (x - algebraMap K L e) (c - e) := by
  show V.1.valuation (x - algebraMap K L e - algebraMap K L (c - e)) < 1
  have : x - algebraMap K L e - algebraMap K L (c - e) = x - algebraMap K L c := by rw [map_sub]; ring
  rw [this]; exact hx
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
theorem valuation_part_archimedean (hM1 : M1) (i : Fin M.n) (x y : F) (hx : x ∈ M.V i) (hxl : (M.V i).valuation x < 1) (hy : y ≠ 0) :
    ∃ K : ℕ, ∀ K' : ℕ, K ≤ K' → (M.V i).valuation x ^ K' ≤ (M.V i).valuation y := by
  by_cases hx0 : x = 0
  · refine ⟨1, fun K' hK' => ?_⟩
    rw [hx0, map_zero, zero_pow (by omega)]
    exact zero_le
  have hgs : ∀ (d : Ω), algebraMap Ω F d ∈ M.V i ↔ d ∈ b.O := fun d => ((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 d
  obtain ⟨e, he⟩ := (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i x hx0
  obtain ⟨d, hd⟩ := (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i y hy
  rw [map_mul] at he hd
  have hvx0 : (M.V i).valuation x ≠ 0 := by simpa using hx0
  have hvy0 : (M.V i).valuation y ≠ 0 := by simpa using hy
  have hve0 : (M.V i).valuation (algebraMap Ω F e) ≠ 0 := fun h => by rw [h, zero_mul] at he; exact zero_ne_one he
  have hvd0 : (M.V i).valuation (algebraMap Ω F d) ≠ 0 := fun h => by rw [h, zero_mul] at hd; exact zero_ne_one hd
  have hex : (M.V i).valuation x = ((M.V i).valuation (algebraMap Ω F e))⁻¹ := eq_inv_of_mul_eq_one_right he
  have hey : (M.V i).valuation y = ((M.V i).valuation (algebraMap Ω F d))⁻¹ := eq_inv_of_mul_eq_one_right hd
  have norms_le_uniformBound : 1 < ‖b.j e‖ := by
    by_contra hle
    have hO := (b.ok.2.2.1 e).2 (not_lt.1 hle)
    have h1 := ((M.V i).valuation_le_one_iff _).2 ((hgs e).2 hO)
    rw [hex] at hxl
    have := (inv_lt_one₀ (zero_lt_iff.2 hve0)).1 hxl
    exact absurd h1 (not_le.2 this)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ‖b.j d‖ norms_le_uniformBound
  refine ⟨K, fun K' hK' => ?_⟩
  have hle : ‖b.j d‖ ≤ ‖b.j e‖ ^ K' := (hK.le).trans (pow_le_pow_right₀ norms_le_uniformBound.le hK')
  have he0 : e ≠ 0 := fun h => by rw [h, map_zero, map_zero] at hve0; exact hve0 rfl
  have hq : d * (e ^ K')⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by
    rw [map_mul, map_inv₀, map_pow, norm_mul, norm_inv, norm_pow]
    have hp : 0 < ‖b.j e‖ ^ K' := pow_pos (by linarith) _
    rw [mul_inv_le_iff₀ hp, one_mul]
    exact hle)
  have h1 := ((M.V i).valuation_le_one_iff _).2 ((hgs _).2 hq)
  rw [map_mul, map_inv₀, map_pow, map_mul, map_inv₀, map_pow] at h1
  have hpow0 : (M.V i).valuation (algebraMap Ω F e) ^ K' ≠ 0 := pow_ne_zero _ hve0
  have h2 : (M.V i).valuation (algebraMap Ω F d) ≤ (M.V i).valuation (algebraMap Ω F e) ^ K' := by
    exact (div_le_one₀ (zero_lt_iff.2 hpow0)).1 (by rwa [div_eq_mul_inv])
  rw [hex, hey, inv_pow]
  exact (inv_le_inv₀ (zero_lt_iff.2 hpow0) (zero_lt_iff.2 hvd0)).2 h2
end ArchimedeanComponentValuation
end PadicSections.G.LocalCurveModels
