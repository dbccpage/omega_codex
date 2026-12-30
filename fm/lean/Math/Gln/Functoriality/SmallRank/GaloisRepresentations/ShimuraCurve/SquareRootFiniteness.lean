import Mathlib
import Gln.ForMathlib.Compatibility.Statements
open IntermediateField
noncomputable section
namespace HilbertGaloisRepresentation

theorem nsq {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (h : p ≠ p') : ¬ IsSquare ((p * p' : ℕ) : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨c, hc⟩
  obtain ⟨c, rfl⟩ : p ∣ c := hp.dvd_of_dvd_pow (n := 2) (by rw [pow_two, ← hc]; exact dvd_mul_right _ _)
  have e : p' = p * (c * c) := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hc]; ring)
  exact h ((Nat.prime_dvd_prime_iff_eq hp hp').1 ⟨c * c, e⟩)

variable {F : Type} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]

theorem adj_form (y : F) (m : ℚ) (hy : y ^ 2 = algebraMap ℚ F m) (x : F) (hx : x ∈ ℚ⟮y⟯) :
    ∃ a b : ℚ, x = algebraMap ℚ F a + algebraMap ℚ F b * y := by
  have hx' : x ∈ Algebra.adjoin ℚ {y} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic y)]
    exact hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.1 hz
    exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨a₁, a₂, rfl⟩ := ha
    obtain ⟨b₁, b₂, rfl⟩ := hb
    exact ⟨a₁ + b₁, a₂ + b₂, by simp only [map_add]; ring⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a₁, a₂, rfl⟩ := ha
    obtain ⟨b₁, b₂, rfl⟩ := hb
    exact ⟨a₁ * b₁ + a₂ * b₂ * m, a₁ * b₂ + a₂ * b₁, by
      simp only [map_add, map_mul]; linear_combination (algebraMap ℚ F a₂ * algebraMap ℚ F b₂) * hy⟩

theorem two_sq {p p' p₀ : ℕ} (hp : p.Prime) (hp' : p'.Prime) (h₀ : p₀.Prime) (h : p ≠ p') (h1 : p ≠ p₀)
    (h2 : p' ≠ p₀) {y y' : F} (hy : y ^ 2 = algebraMap ℚ F ((p * p₀ : ℕ) : ℚ))
    (hy' : y' ^ 2 = algebraMap ℚ F ((p' * p₀ : ℕ) : ℚ)) (e : ℚ⟮y⟯ = ℚ⟮y'⟯) : False := by
  have inj := (algebraMap ℚ F).injective
  have hm : y' ∈ ℚ⟮y⟯ := e ▸ mem_adjoin_simple_self ℚ y'
  obtain ⟨a, b, hab⟩ := adj_form y _ hy y' hm
  have E : algebraMap ℚ F ((p' * p₀ : ℕ) : ℚ) = algebraMap ℚ F (a ^ 2 + b ^ 2 * ((p * p₀ : ℕ) : ℚ)) +
      algebraMap ℚ F (2 * a * b) * y := by
    rw [← hy', hab]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    rw [← hy]
    ring
  by_cases ha : a = 0
  · subst ha
    have E' : ((p' * p₀ : ℕ) : ℚ) = b ^ 2 * ((p * p₀ : ℕ) : ℚ) := inj (by simpa using E)
    have hp0 : (p₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h₀.ne_zero
    refine nsq hp hp' h ⟨b * p, ?_⟩
    push_cast at E' ⊢
    have : (p' : ℚ) = b ^ 2 * p := mul_right_cancel₀ hp0 (by rw [E']; ring)
    rw [this]; ring
  by_cases hb : b = 0
  · subst hb
    have E' : ((p' * p₀ : ℕ) : ℚ) = a ^ 2 := inj (by simpa using E)
    exact nsq hp' h₀ h2 ⟨a, by rw [E']; ring⟩
  · set c : ℚ := (((p' * p₀ : ℕ) : ℚ) - (a ^ 2 + b ^ 2 * ((p * p₀ : ℕ) : ℚ))) / (2 * a * b) with hc
    have h2ab : (2 * a * b : ℚ) ≠ 0 := by simp [ha, hb]
    have hyc : y = algebraMap ℚ F c := by
      have h3 : algebraMap ℚ F (2 * a * b) ≠ 0 := fun h0 => h2ab (inj (by simpa using h0))
      apply mul_left_cancel₀ h3
      rw [← map_mul, hc, mul_div_cancel₀ _ h2ab, map_sub, E]
      ring
    have : c ^ 2 = ((p * p₀ : ℕ) : ℚ) := inj (by rw [map_pow, ← hyc, hy])
    exact nsq hp h₀ h1 ⟨c, by rw [← this]; ring⟩

theorem fin_sq {p₀ : ℕ} (h₀ : p₀.Prime) {A : Set ℕ}
    (hA : ∀ p ∈ A, p.Prime ∧ ∃ y : F, y ^ 2 = algebraMap ℚ F ((p * p₀ : ℕ) : ℚ)) : A.Finite := by
  by_contra hinf
  have inf : (A \ {p₀}).Infinite := Set.Infinite.sdiff hinf (Set.finite_singleton _)
  have : Algebra.IsSeparable ℚ F := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have : Finite (IntermediateField ℚ F) := Field.finite_intermediateField_of_exists_primitive_element ℚ F ⟨α, hα⟩
  classical
  choose! y hy using fun p (hp : p ∈ A) => (hA p hp).2
  obtain ⟨p, hp, p', hp', hne, e⟩ := Set.Infinite.exists_ne_map_eq_of_mapsTo inf
    (f := fun p => (ℚ⟮y p⟯ : IntermediateField ℚ F)) (Set.mapsTo_univ _ _) Set.finite_univ
  exact two_sq (hA p hp.1).1 (hA p' hp'.1).1 h₀ hne hp.2 hp'.2 (hy p hp.1) (hy p' hp'.1) e

theorem fin_fib {a : F} (ha : a ≠ 0) {A : Set ℕ} (hA : ∀ p ∈ A, p.Prime ∧ ∃ b : F, b ^ 2 = algebraMap ℚ F p * a) :
    A.Finite := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, h₀⟩
  · exact Set.finite_empty
  obtain ⟨hp₀, b₀, hb₀⟩ := hA p₀ h₀
  refine fin_sq (F := F) hp₀ fun p hp => ⟨(hA p hp).1, ?_⟩
  obtain ⟨b, hb⟩ := (hA p hp).2
  refine ⟨b * b₀ / a, ?_⟩
  rw [div_pow, mul_pow, hb, hb₀]
  push_cast
  field_simp

theorem ext_hom {K L C : Type} [Field K] [Field L] [Field C] [IsAlgClosed C] [Algebra K L]
    [Algebra.IsAlgebraic K L] (φ : K →+* C) : ∃ ψ : L →+* C, ψ.comp (algebraMap K L) = φ := by
  let _ := φ.toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[K] C).toRingHom, RingHom.ext fun x =>
    (IsAlgClosed.lift : L →ₐ[K] C).commutes x⟩

theorem mem_T (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (s : K) (u : ℂ) {j : ℕ} (hj : 0 < j)
    (hu : u ^ j = 1) (hs : (s : ℂ) = u + u⁻¹) :
    IsIntegral ℤ s ∧ ∀ φ : K →+* ℂ, ‖φ s‖ ≤ 2 := by
  have u0 : u ≠ 0 := fun h => by simp [h, hj.ne'] at hu
  have iu : IsIntegral ℤ u := IsIntegral.of_pow hj (by rw [hu]; exact isIntegral_one)
  have iu' : IsIntegral ℤ u⁻¹ := by
    have : u⁻¹ = u ^ (j - 1) := by
      field_simp
      rw [← pow_succ', Nat.sub_add_cancel hj, hu]
    rw [this]
    exact iu.pow _
  refine ⟨(CompatibilityTheory.isIntegral_algebraMap_iff (B := ℂ) (algebraMap K ℂ).injective).1 ?_, fun φ => ?_⟩
  · show IsIntegral ℤ (s : ℂ)
    rw [hs]
    exact iu.add iu'
  have ia : IsAlgebraic K u := (iu.tower_top (A := K)).isAlgebraic
  let L := algebraicClosure K ℂ
  obtain ⟨ψ, hψ⟩ := ext_hom (L := L) φ
  let uL : L := ⟨u, mem_algebraicClosure_iff.2 ia⟩
  have e1 : algebraMap K L s = uL + uL⁻¹ := Subtype.ext (by simpa [uL] using hs)
  have e2 : φ s = ψ uL + (ψ uL)⁻¹ := by
    rw [← hψ, RingHom.comp_apply, e1, map_add, map_inv₀]
  have e3 : ψ uL ^ j = 1 := by
    rw [← map_pow, show uL ^ j = 1 from Subtype.ext (by simpa [uL] using hu), map_one]
  have n1 : ‖ψ uL‖ = 1 := Complex.norm_eq_one_of_pow_eq_one e3 hj.ne'
  rw [e2]
  calc _ ≤ ‖ψ uL‖ + ‖(ψ uL)⁻¹‖ := norm_add_le _ _
    _ = 2 := by rw [norm_inv, n1]; norm_num

theorem fin_ratio (M : Subfield ℂ) [FiniteDimensional ℚ M] {e : ℕ} (he : 0 < e) {A : Set ℕ}
    (hA : ∀ p ∈ A, p.Prime ∧ ∃ β₀ β₁ : ℂ, β₀ + β₁ ∈ M ∧ β₀ + β₁ ≠ 0 ∧ (β₀ * β₁) ^ e = (p : ℂ) ^ e ∧
      ∃ j, 0 < j ∧ β₀ ^ j = β₁ ^ j) : A.Finite := by
  have : NeZero e := ⟨he.ne'⟩
  let M₁ : IntermediateField ℚ ℂ := M.toIntermediateField fun x => by
    simpa using SubfieldClass.ratCast_mem M x
  have f1 : FiniteDimensional ℚ M₁ := by
    let f : M →+ M₁ := { toFun := fun x => ⟨x, x.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact Module.Finite.of_surjective f.toRatLinearMap fun x => ⟨⟨x, x.2⟩, rfl⟩
  have hζ := Complex.isPrimitiveRoot_exp e he.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / e)
  have iζ : IsIntegral ℚ ζ := (IsIntegral.of_pow he (by rw [hζ.pow_eq_one]; exact isIntegral_one))
  have f2 : FiniteDimensional ℚ ℚ⟮ζ⟯ := adjoin.finiteDimensional iζ
  let K : IntermediateField ℚ ℂ := M₁ ⊔ ℚ⟮ζ⟯
  have fK : FiniteDimensional ℚ K := finiteDimensional_sup _ _
  have nK : NumberField K := { }
  have mM : ∀ x ∈ M, x ∈ K := fun x hx => (le_sup_left : M₁ ≤ K) hx
  have mζ : ζ ∈ K := (le_sup_right : ℚ⟮ζ⟯ ≤ K) (mem_adjoin_simple_self ℚ ζ)
  let T : Set K := {x | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 2}
  have hT : T.Finite := NumberField.Embeddings.finite_of_norm_le K ℂ 2
  let ζK : K := ⟨ζ, mζ⟩
  let W : Set K := (fun x : ℕ × K => ζK ^ x.1 * (x.2 + 2)) '' (Set.Iio e ×ˢ T)
  have hW : W.Finite := ((Set.finite_Iio e).prod hT).image _
  have cover : A ⊆ ⋃ a ∈ W \ {0}, {p | p ∈ A ∧ ∃ b : K, b ^ 2 = algebraMap ℚ K p * a} := by
    intro p hp
    obtain ⟨pp, β₀, β₁, h1, h2, h3, j, hj, h4⟩ := hA p hp
    have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
    have c0 : β₀ * β₁ ≠ 0 := fun h => by
      rw [h, zero_pow he.ne'] at h3
      exact pow_ne_zero e p0 h3.symm
    have b1 : β₁ ≠ 0 := right_ne_zero_of_mul c0
    have b0 : β₀ ≠ 0 := left_ne_zero_of_mul c0
    have hξ : (β₀ * β₁ / p) ^ e = 1 := by rw [div_pow, h3, div_self (pow_ne_zero e p0)]
    obtain ⟨i, hi, hie⟩ := hζ.eq_pow_of_pow_eq_one hξ
    have hc : β₀ * β₁ = p * ζ ^ i := by rw [hie]; field_simp
    have mb : β₀ + β₁ ∈ K := mM _ h1
    have mz : ζ ^ i ∈ K := pow_mem mζ i
    have mc : β₀ * β₁ ∈ K := hc ▸ mul_mem (IntermediateField.natCast_mem K p) mz
    have ms : β₀ / β₁ + (β₀ / β₁)⁻¹ ∈ K := by
      have : β₀ / β₁ + (β₀ / β₁)⁻¹ = (β₀ + β₁) ^ 2 / (β₀ * β₁) - 2 := by field_simp; ring
      rw [this]
      exact sub_mem (div_mem (pow_mem mb 2) mc) (ofNat_mem K 2)
    have hT' := mem_T K ⟨_, ms⟩ (β₀ / β₁) hj (by rw [div_pow, h4, div_self (pow_ne_zero j b1)]) rfl
    have eq : (β₀ + β₁) ^ 2 = p * (ζ ^ i * (β₀ / β₁ + (β₀ / β₁)⁻¹ + 2)) := by
      rw [← mul_assoc, ← hc]; field_simp; ring
    let a : K := ζK ^ i * (⟨_, ms⟩ + 2)
    have ac : (a : ℂ) = ζ ^ i * (β₀ / β₁ + (β₀ / β₁)⁻¹ + 2) := by
      simp only [a, ζK, MulMemClass.coe_mul, SubmonoidClass.coe_pow, AddMemClass.coe_add]
      rw [show ((2 : K) : ℂ) = 2 from map_ofNat (algebraMap K ℂ) 2]
    have a0 : a ≠ 0 := fun h => by
      rw [h] at ac
      have : (β₀ + β₁) ^ 2 = 0 := by rw [eq, ← ac]; simp
      exact h2 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
    refine Set.mem_biUnion (x := a) ⟨⟨(i, ⟨_, ms⟩), ⟨hi, hT'⟩, rfl⟩, a0⟩ ⟨hp, ⟨_, mb⟩, Subtype.ext ?_⟩
    simp only [map_natCast, MulMemClass.coe_mul, SubmonoidClass.coe_pow, ac, eq]
    simp
  refine Set.Finite.subset (hW.sdiff.biUnion fun a ha => ?_) cover
  exact fin_fib (F := K) ha.2 fun p hp => ⟨(hA p hp.1).1, hp.2⟩

end HilbertGaloisRepresentation
