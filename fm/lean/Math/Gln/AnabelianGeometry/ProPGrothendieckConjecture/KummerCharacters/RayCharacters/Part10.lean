import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open NumberField ProPGrothendieck.MeasureValuedCocycles

theorem exists_norm_bound_of_finite {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module.Finite ℤ M] (ψ : M →+ ℚ_[p]) : ∃ C : ℝ, 1 ≤ C ∧ ∀ y, ‖ψ y‖ ≤ C := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := M)
  refine ⟨1 + ∑ i, ‖ψ (s i)‖, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _), fun y => ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (show y ∈ Submodule.span ℤ (Set.range s) from hs ▸ Submodule.mem_top)
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (le_add_of_nonneg_left zero_le_one))
  rw [map_zsmul, zsmul_eq_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)

theorem exists_norm_bound_on_fixed_units {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (V : OpenSubgroup (Ω ≃ₐ[ℚ] Ω))
    (ψ : Additive (𝓞 Ω)ˣ →+ ℚ_[p]) : ∃ C : ℝ, 1 ≤ C ∧ ∀ y : (𝓞 Ω)ˣ, (∀ g ∈ V, g ((y : 𝓞 Ω) : Ω) = ((y : 𝓞 Ω) : Ω)) → ‖ψ (Additive.ofMul y)‖ ≤ C := by
  obtain ⟨E, hE, hV⟩ := (krullTopology_mem_nhds_one_iff ℚ Ω (V : Set (Ω ≃ₐ[ℚ] Ω))).1 V.mem_nhds_one
  have : IsGalois ℚ Ω := IsAlgClosure.isGalois ℚ Ω
  have : NumberField E := @NumberField.of_module_finite ℚ E _ _ _ E.algebra hE
  let f : (𝓞 E)ˣ →* (𝓞 Ω)ˣ := Units.map (algebraMap (𝓞 E) (𝓞 Ω)).toMonoidHom
  obtain ⟨C, h1, hC⟩ := exists_norm_bound_of_finite (ψ.comp (MonoidHom.toAdditive f))
  refine ⟨C, h1, fun y hy => ?_⟩
  have key : ∀ z : 𝓞 Ω, (z : Ω) ∈ E → ∃ x : 𝓞 E, algebraMap (𝓞 E) (𝓞 Ω) x = z := fun z hz =>
    ⟨⟨⟨z, hz⟩, (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ E Ω) (algebraMap E Ω).injective).1 z.2⟩, rfl⟩
  have hm : ((y : 𝓞 Ω) : Ω) ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    exact fun g => hy g (hV g.2)
  have hi : (((y⁻¹ : (𝓞 Ω)ˣ) : 𝓞 Ω) : Ω) = ((y : 𝓞 Ω) : Ω)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul (algebraMap (𝓞 Ω) Ω)]; simp
  obtain ⟨x, hx⟩ := key _ hm
  obtain ⟨x', hx'⟩ := key _ (hi ▸ E.inv_mem hm)
  have inj : Function.Injective (algebraMap (𝓞 E) (𝓞 Ω)) := RingOfIntegers.algebraMap.injective E Ω
  have hxx : x * x' = 1 := inj (by rw [map_mul, hx, hx', map_one, Units.mul_inv])
  have := hC (Additive.ofMul (Units.mkOfMulEqOne x x' hxx))
  have e : f (Units.mkOfMulEqOne x x' hxx) = y := Units.ext hx
  simpa [e] using this

theorem exists_addMonoidHom_prod_pow_eq_exponent {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] {n : ℕ} (ε : Fin n → G) (h : ∀ a : Fin n → ℤ, IsOfFinOrder (∏ i, ε i ^ a i) → a = 0) (j : Fin n) :
    ∃ ψ : Additive G →+ ℚ_[p], ∀ a : Fin n → ℕ, ψ (Additive.ofMul (∏ i, ε i ^ a i)) = a j := by
  let f : (Fin n → ℤ) →+ Additive G := AddMonoidHom.mk' (fun a => Additive.ofMul (∏ i, ε i ^ a i)) fun a b => by
    simp [zpow_add, Finset.prod_mul_distrib]
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha => h a (by
    have : ∏ i, ε i ^ a i = 1 := ha
    rw [this]; exact IsOfFinOrder.one)
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible ℚ_[p]).extension_property_addMonoidHom f hf ((Int.castAddHom ℚ_[p]).comp (Pi.evalAddMonoidHom _ j))
  refine ⟨ψ, fun a => ?_⟩
  have := DFunLike.congr_fun hψ fun i => (a i : ℤ)
  simpa [f] using this

theorem exists_unit_pow_mul_eq_pow_cyclotomic {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (V : OpenSubgroup (Ω ≃ₐ[ℚ] Ω)) (k : ℕ) (η : (𝓞 Ω)ˣ) (ρ : Ω)
    (hρ : ρ ^ p ^ k = ((η : 𝓞 Ω) : Ω)) (hη : ∀ g ∈ V, g ((η : 𝓞 Ω) : Ω) = ((η : 𝓞 Ω) : Ω)) (hN : ∀ g ∈ V, cy p ℚ Ω g = 1 → g ρ = ρ) (δ : Ω ≃ₐ[ℚ] Ω) (hδ : δ ∈ V) :
    ∃ y : (𝓞 Ω)ˣ, (∀ g ∈ V, g ((y : 𝓞 Ω) : Ω) = ((y : 𝓞 Ω) : Ω)) ∧ y ^ p ^ k * η = η ^ (PadicInt.toZModPow k (cy p ℚ Ω δ : ℤ_[p])).val := by
  set b := (PadicInt.toZModPow k (cy p ℚ Ω δ : ℤ_[p])).val
  have hq : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have h0 : ((η : 𝓞 Ω) : Ω) ≠ 0 := (η.isUnit.map (algebraMap (𝓞 Ω) Ω)).ne_zero
  have hρ0 : ρ ≠ 0 := fun h => h0 (by rw [← hρ, h, zero_pow hq.ne'])
  have hg0 : ∀ g : Ω ≃ₐ[ℚ] Ω, g ρ ≠ 0 := fun g => (map_ne_zero g).2 hρ0
  have hgp : ∀ g ∈ V, g ρ ^ p ^ k = ((η : 𝓞 Ω) : Ω) := fun g hg => by rw [← map_pow, hρ, hη g hg]
  have hi : ∀ y : (𝓞 Ω)ˣ, (((y⁻¹ : (𝓞 Ω)ˣ) : 𝓞 Ω) : Ω) = ((y : 𝓞 Ω) : Ω)⁻¹ := fun y => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul (algebraMap (𝓞 Ω) Ω)]; simp
  have hy : (ρ ^ b / δ ρ) ^ p ^ k = (((η ^ b * η⁻¹ : (𝓞 Ω)ˣ) : 𝓞 Ω) : Ω) := by
    rw [div_pow, hgp δ hδ, ← pow_mul, mul_comm b, pow_mul, hρ, div_eq_mul_inv, ← hi]
    simp
  have hy0 : ρ ^ b / δ ρ ≠ 0 := div_ne_zero (pow_ne_zero _ hρ0) (hg0 δ)
  have i1 : IsIntegral ℤ (ρ ^ b / δ ρ) := IsIntegral.of_pow hq (by rw [hy]; exact RingOfIntegers.isIntegral_coe _)
  have i2 : IsIntegral ℤ (ρ ^ b / δ ρ)⁻¹ := IsIntegral.of_pow hq (by rw [inv_pow, hy, ← hi]; exact RingOfIntegers.isIntegral_coe _)
  refine ⟨Units.mkOfMulEqOne (⟨_, i1⟩ : 𝓞 Ω) ⟨_, i2⟩ (RingOfIntegers.ext (mul_inv_cancel₀ hy0)), fun g hg => ?_, ?_⟩
  · change g (ρ ^ b / δ ρ) = ρ ^ b / δ ρ
    have hc : g (δ ρ) = δ (g ρ) := by
      have := hN ((δ * g)⁻¹ * (g * δ)) (mul_mem (inv_mem (mul_mem hδ hg)) (mul_mem hg hδ)) (by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (cy p ℚ Ω g), inv_mul_cancel])
      have := congrArg (δ * g) this
      simpa using this
    have hz := galois_rootOfUnity_eq_pow_cyclotomicChar p ℚ Ω δ k (g ρ / ρ) (by rw [div_pow, hgp g hg, hρ, div_self h0])
    rw [map_div₀, div_pow, div_eq_div_iff (hg0 δ) (pow_ne_zero _ hρ0)] at hz
    rw [map_div₀, map_pow, hc, div_eq_div_iff ((map_ne_zero δ).2 (hg0 g)) (hg0 δ), ← hz, mul_comm]
  · rw [← eq_mul_inv_iff_mul_eq]
    refine Units.ext (RingOfIntegers.ext ?_)
    rw [← hy, Units.val_pow_eq_pow_val]
    exact map_pow (algebraMap (𝓞 Ω) Ω) _ _

theorem KN_of_KY : KummerCharacterProperties → IndependentUnitsIndependentCharacters := by
  intro hY p _ Ω _ _ _ hp κ V n ε c hκ hε hind hc
  have hp1 : p.Prime := Fact.out
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨u, hu, hw⟩ := places_lemma_three_holds p ℚ Ω V
  obtain ⟨v, hv, hpv⟩ := gal_place ℚ p
  obtain ⟨w, hwm, hwv⟩ := gal_over ℚ Ω v
  obtain ⟨δ, hδ, -, rfl⟩ := hw w hwm (by rw [← hwv, Ideal.mem_comap, map_natCast] at hpv; exact hpv)
  have hu1 : (cy p ℚ Ω δ : ℤ_[p]) - 1 ≠ 0 := fun h => hu (by
    rw [show cy p ℚ Ω δ = 1 from Units.ext (sub_eq_zero.1 h)]; exact IsOfFinOrder.one)
  have h0 : ∀ y : (𝓞 Ω)ˣ, ((y : 𝓞 Ω) : Ω) ≠ 0 := fun y => (y.isUnit.map (algebraMap (𝓞 Ω) Ω)).ne_zero
  have hs : ∀ (a : Fin n → ℕ) (g : Ω ≃ₐ[ℚ] Ω), g ∈ V → cy p ℚ Ω g = 1 → ∀ s : Finset (Fin n),
      κ (∏ i ∈ s, ((ε i : 𝓞 Ω) : Ω) ^ a i) g = ∑ i ∈ s, (a i : ℤ_[p]) * κ ((ε i : 𝓞 Ω) : Ω) g := by
    intro a g hg h1 s
    have k1 : κ 1 g = 0 := ((hY p Ω hp κ hκ 1 one_ne_zero).2 g h1 (map_one g)).2.2.1 IsOfFinOrder.one
    have km : ∀ x y, x ≠ 0 → y ≠ 0 → g x = x → g y = y → κ (x * y) g = κ x g + κ y g := fun x y hx hy gx gy =>
      ((hY p Ω hp κ hκ x hx).2 g h1 gx).2.1 y hy gy
    have kp : ∀ i (m : ℕ), κ (((ε i : 𝓞 Ω) : Ω) ^ m) g = m * κ ((ε i : 𝓞 Ω) : Ω) g := fun i m => by
      induction m with
      | zero => simpa using k1
      | succ m ih =>
        rw [pow_succ, km _ _ (pow_ne_zero _ (h0 _)) (h0 _) (by rw [map_pow, hε g hg]) (hε g hg i), ih]
        push_cast; ring
    induction s using Finset.induction_on with
    | empty => simpa using k1
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, km _ _ (pow_ne_zero _ (h0 _)) (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (h0 _))
        (by rw [map_pow, hε g hg]) (by simp only [map_prod, map_pow, hε g hg]), ih, kp]
  funext j
  obtain ⟨ψ, hψ⟩ := exists_addMonoidHom_prod_pow_eq_exponent (p := p) ε hind j
  obtain ⟨C, hC1, hC⟩ := exists_norm_bound_on_fixed_units V ψ
  have main : ∀ k : ℕ, ‖((cy p ℚ Ω δ : ℤ_[p]) - 1) * c j‖ ≤ C * ((p : ℝ)⁻¹) ^ k := by
    intro k
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp1.ne_zero⟩
    let a : Fin n → ℕ := fun i => (PadicInt.toZModPow k (c i)).val
    have e : (((∏ i, ε i ^ a i : (𝓞 Ω)ˣ) : 𝓞 Ω) : Ω) = ∏ i, ((ε i : 𝓞 Ω) : Ω) ^ a i := by simp
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((∏ i, ε i ^ a i : (𝓞 Ω)ˣ) : 𝓞 Ω) : Ω) (pow_pos hp1.pos k)
    have hη : ∀ g ∈ V, g (((∏ i, ε i ^ a i : (𝓞 Ω)ˣ) : 𝓞 Ω) : Ω) = (((∏ i, ε i ^ a i : (𝓞 Ω)ˣ) : 𝓞 Ω) : Ω) := fun g hg => by
      rw [e]; simp only [map_prod, map_pow, hε g hg]
    obtain ⟨ζ, -, hζ⟩ := hκ k
    obtain ⟨y, hyV, hy⟩ := exists_unit_pow_mul_eq_pow_cyclotomic V k _ ρ hρ hη (fun g hg h1 => by
      have hz := congrArg (PadicInt.toZModPow k) (hc g hg h1)
      rw [hζ ρ g (fun h => h0 _ (by rw [← hρ, h, zero_pow (pow_pos hp1.pos k).ne'])) h1 (by rw [hρ, hη g hg]), hρ, e, hs a g hg h1]
      simp only [map_sum, map_mul, map_zero] at hz
      simp only [map_sum, map_mul, map_natCast, a, ZMod.natCast_zmod_val, hz, ZMod.val_zero, pow_zero, one_mul]) δ hδ
    set b := (PadicInt.toZModPow k (cy p ℚ Ω δ : ℤ_[p])).val with hb
    have h2 := congrArg (fun t => ψ (Additive.ofMul t)) hy
    simp only [ofMul_mul, ofMul_pow, map_add, map_nsmul, hψ, nsmul_eq_mul] at h2
    have hpk : (p : ℝ) ^ (-(k : ℤ)) = ((p : ℝ)⁻¹) ^ k := by simp
    have hpos : 0 ≤ ((p : ℝ)⁻¹) ^ k := by positivity
    have n1 : ‖((cy p ℚ Ω δ : ℤ_[p]) - 1) * c j - ((b : ℤ_[p]) - 1) * a j‖ ≤ C * ((p : ℝ)⁻¹) ^ k := by
      refine (hpk ▸ (toZModPow_eq_iff_norm_sub_le₃ k _ _).1 ?_).trans (le_mul_of_one_le_left hpos hC1)
      simp [hb, a]
    have n2 : ‖((b : ℤ_[p]) - 1) * a j‖ ≤ C * ((p : ℝ)⁻¹) ^ k := by
      have : (((((b : ℤ_[p]) - 1) * a j : ℤ_[p])) : ℚ_[p]) = ψ (Additive.ofMul y) * (p : ℚ_[p]) ^ k := by
        push_cast at h2 ⊢; linear_combination -h2
      rw [PadicInt.norm_def, this, norm_mul, norm_pow, Padic.norm_p]
      exact mul_le_mul_of_nonneg_right (hC y hyV) hpos
    have := (PadicInt.nonarchimedean _ _).trans (max_le n1 n2)
    rwa [sub_add_cancel] at this
  have hl : Filter.Tendsto (fun k : ℕ => C * ((p : ℝ)⁻¹) ^ k) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp1.one_lt))).const_mul C
  have := ge_of_tendsto' hl main
  rw [mul_zero, norm_le_zero_iff] at this
  exact (mul_eq_zero.1 this).resolve_left hu1
end ProPGrothendieck.KummerCharacters₂.E
