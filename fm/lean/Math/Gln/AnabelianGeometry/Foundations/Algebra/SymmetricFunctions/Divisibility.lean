import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
namespace ExponentialSumDivisibility

theorem uniq {Γ ι : Type} [CommGroup Γ] (s : Finset ι) (u : ι → Γ) (t : Finset Γ) (hs : s.Nonempty) (ht : t.Nonempty)
    (h : ∀ i ∈ s, ∀ k ∈ s, IsOfFinOrder (u i / u k) → i = k) : ∃ i ∈ s, ∃ x ∈ t, ∀ k ∈ s, ∀ y ∈ t, u k * y = u i * x → k = i := by
  let f : Additive Γ →ₗ[ℤ] ℚ ⊗[ℤ] Additive Γ := TensorProduct.mk ℤ ℚ (Additive Γ) 1
  obtain ⟨a, ha, b, hb, H⟩ := UniqueSums.uniqueAdd_of_nonempty (hs.image fun i => f (.ofMul (u i))) (ht.image fun x => f (.ofMul x))
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
  refine ⟨i, hi, x, hx, fun k hk y hy e => h k hk i hi ?_⟩
  have := (H (Finset.mem_image_of_mem _ hk) (Finset.mem_image_of_mem _ hy) (by rw [← f.map_add, ← f.map_add, ← ofMul_mul, e, ofMul_mul])).1
  have hf : IsLocalizedModule (nonZeroDivisors ℤ) f := IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
  rw [← sub_eq_zero, ← f.map_sub, IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)] at this
  obtain ⟨n, hn⟩ := this
  exact isOfFinOrder_iff_zpow_eq_one.2 ⟨n, nonZeroDivisors.coe_ne_zero n, hn⟩

variable {K : Type} [Field K]
def ew (F : Kˣ →₀ K) (j : ℕ) : K := Finsupp.linearCombination K (fun x : Kˣ => (x : K) ^ j) F
theorem ew_eq_sum (F : Kˣ →₀ K) (j : ℕ) : ew F j = F.sum fun x c => c * (x : K) ^ j := rfl

theorem e1 (F : Kˣ →₀ K) (h : ∀ j, 1 ≤ j → ew F j = 0) : F = 0 := by
  have hli := (linearIndependent_monoidHom (Multiplicative ℕ) K).comp
    (fun x : Kˣ => powersHom K (x : K)) (fun x y hxy => Units.ext ((powersHom K).injective hxy))
  rw [linearIndependent_iff'] at hli
  ext x
  by_cases hx : x ∈ F.support
  · have := hli F.support (fun x => F x * x) (by
      funext n
      have := h (n.toAdd + 1) (by omega)
      rw [ew_eq_sum, Finsupp.sum] at this
      simp only [Finset.sum_apply, Function.comp, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      rw [← this]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [pow_succ]; ring) x hx
    simpa using this
  · simpa using hx

theorem conv {ι : Type} (s : Finset ι) (u : ι → Kˣ) (c : ι → K) (m F : Kˣ →₀ K)
    (h : ∀ j, 1 ≤ j → ew F j = (∑ k ∈ s, c k * (u k : K) ^ j) * ew m j) (w : Kˣ) : F w = ∑ k ∈ s, c k * m ((u k)⁻¹ * w) := by
  have : F - ∑ k ∈ s, c k • m.mapDomain (u k * ·) = 0 := e1 _ fun j hj => by
    have := h j hj
    unfold ew at this ⊢
    rw [map_sub, this, map_sum, Finset.sum_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Finsupp.linearCombination_mapDomain, smul_eq_mul, mul_assoc]
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_pow, mul_left_comm]
  rw [sub_eq_zero.1 this, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ← Finsupp.mapDomain_apply_of_injective (mul_right_injective (u k)) m]
  simp

theorem core {ι : Type} (s : Finset ι) (u : ι → Kˣ) (c : ι → K) (m : Kˣ →₀ K) (N : AddSubgroup K) (hs : s.Nonempty)
    (h : ∀ i ∈ s, ∀ k ∈ s, IsOfFinOrder (u i / u k) → i = k) (hc : ∀ k ∈ s, ∀ z, c k * z ∈ N ↔ z ∈ N)
    (hN : ∀ w, ∑ k ∈ s, c k * m ((u k)⁻¹ * w) ∈ N) (x : Kˣ) : m x ∈ N := by
  by_contra hx
  have mem : ∀ y, m y ∉ N → y ∈ m.support.filter fun y => m y ∉ N := fun y hy =>
    Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h => hy (h ▸ N.zero_mem), hy⟩
  obtain ⟨i, hi, y, hy, H⟩ := uniq s u _ hs ⟨x, mem x hx⟩ h
  have := hN (u i * y)
  rw [← Finset.add_sum_erase _ _ hi, AddSubgroup.add_mem_cancel_right, hc i hi, inv_mul_cancel_left] at this
  · exact (Finset.mem_filter.1 hy).2 this
  · refine N.sum_mem fun k hk => (hc k (Finset.mem_of_mem_erase hk) _).2 ?_
    by_contra hh
    exact (Finset.mem_erase.1 hk).1 (H k (Finset.mem_of_mem_erase hk) _ (mem _ hh) (by simp))

theorem cls [CharZero K] [IsAlgClosed K] (d : ℕ) (hd : 1 ≤ d) (a : ℕ) (ha : a < d) (m : Kˣ →₀ K) :
    ∃ F : Kˣ →₀ K, ∀ b < d, ∀ j, ew F (b + d * j) = if b = a then ew m j else 0 := by
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [ew]⟩
  | add f g hf hg =>
    obtain ⟨F, hF⟩ := hf
    obtain ⟨G, hG⟩ := hg
    refine ⟨F + G, fun b hb j => ?_⟩
    have h1 := hF b hb j
    have h2 := hG b hb j
    unfold ew at *
    rw [map_add, map_add, h1, h2]; split_ifs <;> simp
  | single x c =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) hd
    have r0 : r ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hr; exact x.ne_zero hr.symm
    have : NeZero d := ⟨by omega⟩
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K d
    have z0 := hz.ne_zero (NeZero.ne d)
    refine ⟨∑ i ∈ Finset.range d, Finsupp.single (Units.mk0 (z ^ i * r) (by simp [r0, z0])) (c / d / (z ^ i * r) ^ a), fun b hb j => ?_⟩
    have h1 : ∀ i, c / d / (z ^ i * r) ^ a * (z ^ i * r) ^ (b + d * j) = c / d * (r ^ b / r ^ a * (x : K) ^ j) * (z ^ b / z ^ a) ^ i := fun i => by
      have : (z ^ i * r) ^ d = x := by rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hz.pow_eq_one, hr]; simp
      rw [pow_add, pow_mul, this, div_pow, ← pow_mul, ← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm i]
      field_simp
    simp only [ew, map_sum, Finsupp.linearCombination_single, smul_eq_mul, Units.val_mk0, h1, ← Finset.mul_sum]
    split_ifs with h
    · subst h
      have : (d : K) ≠ 0 := by exact_mod_cast NeZero.ne d
      simp [z0, r0]; field_simp
    · have h2 : z ^ b / z ^ a ≠ 1 := fun e => h (hz.pow_inj hb ha ((div_eq_one_iff_eq (pow_ne_zero _ z0)).1 e))
      have h3 : (z ^ b / z ^ a) ^ d = 1 := by
        rw [div_pow, ← pow_mul, ← pow_mul, mul_comm b, mul_comm a, pow_mul, pow_mul, hz.pow_eq_one]; simp
      rw [geom_sum_eq h2, h3]; simp
end ExponentialSumDivisibility
open ExponentialSumDivisibility
theorem div_holds : Div := by
  rintro K _ _ _ Z De de h0 h1 ⟨d, hd, h2⟩
  choose m hm using h2
  choose! F hF using fun a (ha : a < d) => cls d hd a ha (m a)
  set M := ∑ a ∈ Finset.range d, F a with hM
  have h3 := conv De.coeff.support id (fun x => De.coeff x) M (de.coeff.mapRange (fun c : Z => (c : K)) rfl) (fun n _ => by
    have hb := Nat.mod_lt n hd
    have h4 : ew M (n % d + d * (n / d)) = ew (m (n % d)) (n / d) := by
      have : ∀ n, ew M n = ∑ a ∈ Finset.range d, ew (F a) n := fun n => by simp [hM, ew]
      rw [this, Finset.sum_congr rfl fun a ha => hF a (Finset.mem_range.1 ha) _ hb _]
      simp [hb]
    have h5 := hm (n % d) (n / d)
    rw [Nat.mod_add_div] at h4 h5
    rw [h4, ew_eq_sum, Finsupp.sum_mapRange_index (by simp), h5]; rfl)
  have h4 := core De.coeff.support id (fun x => De.coeff x) M Z.toAddSubgroup (by simpa using h0) (fun i hi => (h1 i hi).2)
    (fun k hk z => ⟨fun h => by
      obtain ⟨v, hv⟩ := (h1 k hk).1.exists_left_inv
      have := Z.mul_mem v.2 h
      rwa [← mul_assoc, ← Subring.coe_mul, hv, Subring.coe_one, one_mul] at this, fun h => Z.mul_mem (De.coeff k).2 h⟩)
    (fun w => by rw [← h3]; exact (de.coeff w).2)
  refine ⟨.ofCoeff ⟨M.support, fun x => ⟨M x, h4 x⟩, fun x => by simp [Subtype.ext_iff]⟩, ?_⟩
  ext w
  rw [MonoidAlgebra.coeff_mul_apply_left]
  simpa [Finsupp.sum] using h3 w
end PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
