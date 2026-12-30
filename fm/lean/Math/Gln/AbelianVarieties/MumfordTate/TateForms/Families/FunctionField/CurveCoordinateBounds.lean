import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.GenericEvaluation
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.PowerBasisCoordinates

open Polynomial
open scoped IntermediateField
noncomputable section
namespace MumfordTateTateForms.LG

theorem natCast_le_two_pow_real (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith

theorem norm_add_le_pow_max_succ {x y : ℂ} {X : ℝ} {a b : ℕ} (hX : 2 ≤ X) (hx : ‖x‖ ≤ X ^ a) (hy : ‖y‖ ≤ X ^ b) :
    ‖x + y‖ ≤ X ^ (max a b + 1) := by
  have h1 : X ^ a ≤ X ^ max a b := pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  have h2 : X ^ b ≤ X ^ max a b := pow_le_pow_right₀ (by linarith) (le_max_right _ _)
  have h3 : 0 ≤ X ^ max a b := by positivity
  calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ X ^ max a b * 2 := by linarith
    _ ≤ X ^ max a b * X := mul_le_mul_of_nonneg_left hX h3
    _ = X ^ (max a b + 1) := (pow_succ _ _).symm

theorem exists_norm_aeval_le_two_add_pow (p : ℤ[X]) : ∃ C : ℕ, ∀ t : ℂ, ‖aeval t p‖ ≤ (2 + ‖t‖) ^ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b + 1, fun t => ?_⟩
    rw [map_add]
    exact norm_add_le_pow_max_succ (by have := norm_nonneg t; linarith) (ha t) (hb t)
  | monomial k a =>
    refine ⟨a.natAbs + k, fun t => ?_⟩
    have hX : (2 : ℝ) ≤ 2 + ‖t‖ := by have := norm_nonneg t; linarith
    rw [aeval_monomial, norm_mul, norm_pow, pow_add]
    apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _) (by positivity) (by positivity)
    rw [algebraMap_int_eq, eq_intCast, Complex.norm_intCast]
    calc |(a : ℝ)| = (a.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      _ ≤ (2 : ℝ) ^ a.natAbs := natCast_le_two_pow_real _
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX _

theorem norm_root_le_pow_succ_of_monic {Q : ℂ[X]} (hQ : Q.Monic) {z : ℂ} (hz : Q.eval z = 0) {X : ℝ} (hX : 2 ≤ X) {C : ℕ}
    (hc : ∀ k < Q.natDegree, ‖Q.coeff k‖ ≤ X ^ C) : ‖z‖ ≤ X ^ (C + 1) := by
  have h1 := Polynomial.IsRoot.norm_lt_cauchyBound hQ.ne_zero (show Q.IsRoot z from hz)
  have hXC : 0 ≤ X ^ C := by positivity
  have hsup : Finset.sup (Finset.range Q.natDegree) (fun k => ‖Q.coeff k‖₊) ≤ (X ^ C).toNNReal :=
    Finset.sup_le fun k hk => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hXC, coe_nnnorm]
      exact hc k (Finset.mem_range.1 hk)
  have hcb : cauchyBound Q ≤ (X ^ C).toNNReal + 1 := by
    unfold cauchyBound
    rw [hQ.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add hsup le_rfl
  have hcb' : (cauchyBound Q : ℝ) ≤ X ^ C + 1 := by
    have := NNReal.coe_le_coe.2 hcb
    rwa [NNReal.coe_add, Real.coe_toNNReal _ hXC, NNReal.coe_one] at this
  have hz' : ‖z‖ < cauchyBound Q := by
    rw [← coe_nnnorm]; exact_mod_cast h1
  have h1X : 1 ≤ X ^ C := one_le_pow₀ (by linarith)
  have : X ^ (C + 1) = X ^ C * X := pow_succ _ _
  have h2 : X ^ C * 2 ≤ X ^ C * X := mul_le_mul_of_nonneg_left hX hXC
  linarith

theorem exists_norm_le_pow_of_isIntegral {L : Type} [Field L] [Algebra ℤ[X] L] {v : L} (hv : IsIntegral ℤ[X] v) :
    ∃ C : ℕ, ∀ (t : ℂ) (φ : L →+* ℂ), (∀ r, φ (algebraMap ℤ[X] L r) = aeval t r) →
      ‖φ v‖ ≤ (2 + ‖t‖) ^ C := by
  obtain ⟨Q, hQm, hQv⟩ := hv
  choose Cf hCf using exists_norm_aeval_le_two_add_pow
  refine ⟨(∑ k ∈ Finset.range Q.natDegree, Cf (Q.coeff k)) + 1, fun t φ hφ => ?_⟩
  have hX : (2 : ℝ) ≤ 2 + ‖t‖ := by have := norm_nonneg t; linarith
  let j : ℤ[X] →+* ℂ := (aeval t : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
  have hj : φ.comp (algebraMap ℤ[X] L) = j := RingHom.ext fun r => hφ r
  have hroot : (Q.map j).eval (φ v) = 0 := by
    rw [eval_map, ← hj, ← hom_eval₂, hQv, map_zero]
  refine norm_root_le_pow_succ_of_monic (hQm.map j) hroot hX fun k hk => ?_
  rw [hQm.natDegree_map] at hk
  rw [coeff_map]
  calc ‖j (Q.coeff k)‖ = ‖aeval t (Q.coeff k)‖ := rfl
    _ ≤ (2 + ‖t‖) ^ Cf (Q.coeff k) := hCf _ t
    _ ≤ _ := pow_le_pow_right₀ (by linarith)
        (Finset.single_le_sum (f := fun k => Cf (Q.coeff k)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk))

theorem exists_repr_polynomial_degree_coeff_le {F L : Type} [Field F] [Field L] [Algebra ℤ[X] F] [IsFractionRing ℤ[X] F] [Algebra F L] [FiniteDimensional F L]
    [Algebra ℤ[X] L] [IsScalarTower ℤ[X] F L] {n : ℕ} (y : Fin n → L) (e : L) (c : ℕ) :
    ∃ (u₀ u : ℤ[X]) (C : ℕ) (ω : Module.Basis (Fin (Module.finrank F L)) F L), u ≠ 0 ∧ (∀ i, IsIntegral ℤ[X] (algebraMap _ L u₀ * y i)) ∧
      ∀ (s : ℕ) (η : L), IsIntegral ℤ[X] (algebraMap _ L u₀ ^ (c * s) * η) → (∀ ι : L →+* ℂ, ‖ι η‖ ≤ (2 + ‖fun i => ι (y i)‖) ^ (c * s)) →
        ∀ i, ∃ P : ℤ[X], algebraMap _ F P = algebraMap _ F u ^ (s + 1) * ω.repr (η * e ^ s) i ∧
          P.natDegree ≤ C * (s + 1) ∧ ∀ k, |P.coeff k| ≤ 2 ^ (C * (s + 1)) := by
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective ℤ[X] F)
  have hRL : Function.Injective (algebraMap ℤ[X] L) := by
    rw [IsScalarTower.algebraMap_eq ℤ[X] F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective ℤ[X] F)
  haveI : FaithfulSMul ℤ[X] L := (faithfulSMul_iff_algebraMap_injective _ _).2 hRL
  haveI : Algebra.IsAlgebraic ℤ[X] L := (IsFractionRing.comap_isAlgebraic_iff (K := F)).mpr inferInstance
  have halg : ∀ z : L, IsAlgebraic ℤ[X] z := fun z => Algebra.IsAlgebraic.isAlgebraic (R := ℤ[X]) z
  choose r hr0 hr using fun z : L => (halg z).exists_integral_multiple
  obtain ⟨u₀, hu₀def⟩ : ∃ u₀ : ℤ[X], u₀ = r e * ∏ i, r (y i) := ⟨_, rfl⟩
  have hu₀ : u₀ ≠ 0 := by
    rw [hu₀def]; exact mul_ne_zero (hr0 e) (Finset.prod_ne_zero_iff.2 fun i _ => hr0 (y i))
  have hu₀y : ∀ i, IsIntegral ℤ[X] (algebraMap _ L u₀ * y i) := by
    intro i
    have h := Finset.prod_erase_mul Finset.univ (fun j => r (y j)) (Finset.mem_univ i)
    have : algebraMap _ L u₀ * y i =
        algebraMap _ L (r e * ∏ j ∈ Finset.univ.erase i, r (y j)) * (r (y i) • y i) := by
      rw [hu₀def, ← h, Algebra.smul_def]; simp only [map_mul]; ring
    rw [this]; exact isIntegral_algebraMap.mul (hr (y i))
  have hu₀e : IsIntegral ℤ[X] (algebraMap _ L u₀ * e) := by
    have : algebraMap _ L u₀ * e = algebraMap _ L (∏ i, r (y i)) * (r e • e) := by
      rw [hu₀def, Algebra.smul_def]; simp only [map_mul]; ring
    rw [this]; exact isIntegral_algebraMap.mul (hr e)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F L
  obtain ⟨θ, hθdef⟩ : ∃ θ : L, θ = r α • α := ⟨_, rfl⟩
  have hθ : IsIntegral ℤ[X] θ := hθdef ▸ hr α
  have hθF : F⟮θ⟯ = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have hc0 : algebraMap ℤ[X] F (r α) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℤ[X] F)).2 (hr0 α)
    have : α = (algebraMap ℤ[X] F (r α))⁻¹ • θ := by
      rw [hθdef, ← algebraMap_smul F (r α) α, inv_smul_smul₀ hc0]
    rw [this]
    exact IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self F θ)
  have hdF : (minpoly F θ).natDegree = Module.finrank F L :=
    (Field.primitive_element_iff_minpoly_natDegree_eq F θ).1 hθF
  have hmin : minpoly F θ = (minpoly ℤ[X] θ).map (algebraMap ℤ[X] F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hθ
  set d := (minpoly ℤ[X] θ).natDegree with hddef
  have hdd : (minpoly F θ).natDegree = d := by
    rw [hmin, (minpoly.monic hθ).natDegree_map]
  have hd : d = Module.finrank F L := hdd.symm.trans hdF
  haveI : Nonempty (Fin d) := ⟨⟨0, by rw [hd]; exact Module.finrank_pos⟩⟩
  obtain ⟨A', hA'def⟩ : ∃ A' : L, A' = aeval θ (minpoly ℤ[X] θ).derivative := ⟨_, rfl⟩
  have hA' : A' ≠ 0 := by
    have := (Algebra.IsSeparable.isSeparable F θ).aeval_derivative_ne_zero (minpoly.aeval F θ)
    rwa [hmin, derivative_map, aeval_map_algebraMap, ← hA'def] at this
  have hli0 : LinearIndependent F (fun i : Fin d => θ ^ (i : ℕ)) := by
    have := linearIndependent_pow (K := F) θ
    rw [hdd] at this
    exact this
  have hcard : Fintype.card (Fin d) = Module.finrank F L := by rw [Fintype.card_fin, hd]
  let b₀ := basisOfLinearIndependentOfCardEqFinrank hli0 hcard
  have hker : LinearMap.ker (LinearMap.mulRight F A'⁻¹) = ⊥ :=
    LinearMap.ker_eq_bot.2 fun x y h => by
      rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply] at h
      exact mul_right_cancel₀ (inv_ne_zero hA') h
  have hli : LinearIndependent F (fun i : Fin d => θ ^ (i : ℕ) * A'⁻¹) := by
    have := hli0.map' _ hker
    simpa [Function.comp_def] using this
  let ω₀ := basisOfLinearIndependentOfCardEqFinrank hli hcard
  let ω := ω₀.reindex (finCongr hd)
  obtain ⟨cc, hcc, hco⟩ := coord (R := ℤ[X]) (S := L) hθ
  obtain ⟨K₀, hK₀⟩ := exists_norm_aeval_le_two_add_pow u₀
  choose K₁ hK₁ using fun i => exists_norm_le_pow_of_isIntegral (hu₀y i)
  obtain ⟨Ke, hKe⟩ := exists_norm_le_pow_of_isIntegral hu₀e
  choose Kc hKc using fun i => exists_norm_le_pow_of_isIntegral (hcc i)
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ i, K₁ i := ⟨_, rfl⟩
  obtain ⟨Kd, hKd⟩ : ∃ Kd, Kd = ∑ i, Kc i := ⟨_, rfl⟩
  obtain ⟨Ky, hKy⟩ : ∃ Ky, Ky = K₀ + S₁ + 2 := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = Ky * c + K₀ * (c + 1) + Ke + Kd := ⟨_, rfl⟩
  refine ⟨u₀, u₀ ^ (c + 1), 2 * K' + d, ω, pow_ne_zero _ hu₀, hu₀y, ?_⟩
  intro s η hηint hηb i
  obtain ⟨η', hη'⟩ : ∃ η' : L, η' = algebraMap ℤ[X] L (u₀ ^ (c + 1)) ^ (s + 1) * (η * e ^ s) := ⟨_, rfl⟩
  have hdecomp : η' = (algebraMap _ L u₀ ^ (c * s) * η) * algebraMap _ L u₀ ^ (c + 1) *
      (algebraMap _ L u₀ * e) ^ s := by
    rw [hη', map_pow, ← pow_mul, show (c + 1) * (s + 1) = c * s + (c + 1) + s by ring, pow_add, pow_add,
      mul_pow]
    ring
  have hη'int : IsIntegral ℤ[X] η' := by
    rw [hdecomp]; exact (hηint.mul (isIntegral_algebraMap.pow _)).mul (hu₀e.pow _)
  have hsm : η' = (algebraMap ℤ[X] F (u₀ ^ (c + 1)) ^ (s + 1)) • (η * e ^ s) := by
    rw [hη', Algebra.smul_def, map_pow (algebraMap F L), ← IsScalarTower.algebraMap_apply]
  have hden : ∃ r : ℤ[X], r ≠ 0 ∧ r • η' ∈ Algebra.adjoin ℤ[X] {θ} := by
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ[X]) Finset.univ
      ⇑(b₀.repr η')
    refine ⟨b, nonZeroDivisors.ne_zero b.2, ?_⟩
    rw [← b₀.sum_repr η', Finset.smul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    obtain ⟨a, ha⟩ := hb i (Finset.mem_univ i)
    rw [← smul_assoc, ← ha, algebraMap_smul]
    simp only [b₀, coe_basisOfLinearIndependentOfCardEqFinrank]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _) a
  obtain ⟨P, hP, hPb⟩ := hco η' hη'int hden
  rw [← hA'def] at hP
  have hrepr : ∀ j, ω₀.repr η' j = algebraMap ℤ[X] F (P j) := by
    have hsum : η' = ∑ j, algebraMap ℤ[X] F (P j) • ω₀ j := by
      simp only [ω₀, coe_basisOfLinearIndependentOfCardEqFinrank]
      calc η' = (A' * η') * A'⁻¹ := by rw [mul_comm A', mul_assoc, mul_inv_cancel₀ hA', mul_one]
        _ = _ := by
          rw [hP, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [algebraMap_smul, smul_mul_assoc]
    intro j
    rw [hsum, ω₀.repr_sum_self]
  obtain ⟨j, hj⟩ : ∃ j, j = (finCongr hd).symm i := ⟨_, rfl⟩
  refine ⟨P j, ?_, ?_⟩
  · rw [show ω = ω₀.reindex (finCongr hd) from rfl, Module.Basis.repr_reindex_apply, ← hj, ← hrepr j, hsm, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have key : ∀ t : ℂ, Transcendental ℚ t →
      ‖aeval t (P j)‖ ≤ (d : ℝ) * (2 + ‖t‖) ^ (K' * (s + 1)) := by
    intro t ht
    have hinj : Function.Injective (aeval t : ℤ[X] →ₐ[ℤ] ℂ) := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      by_contra hne
      apply ht
      refine ⟨p.map (algebraMap ℤ ℚ), (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 hne, ?_⟩
      rw [aeval_map_algebraMap]; exact hp
    refine hPb (aeval t : ℤ[X] →ₐ[ℤ] ℂ).toRingHom hinj j _ fun φ _ hφ => ?_
    have hφ' : ∀ r, φ (algebraMap ℤ[X] L r) = aeval t r := fun r => hφ r
    have hX : (2 : ℝ) ≤ 2 + ‖t‖ := by have := norm_nonneg t; linarith
    have hX1 : (1 : ℝ) ≤ 2 + ‖t‖ := by linarith
    have ha1 : ‖φ (algebraMap ℤ[X] L u₀)‖ ≤ (2 + ‖t‖) ^ K₀ := by rw [hφ']; exact hK₀ t
    have hsup : ‖φ (algebraMap ℤ[X] L u₀)‖ * ‖fun i => φ (y i)‖ ≤ (2 + ‖t‖) ^ S₁ := by
      rw [← norm_smul]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      simp only [Pi.smul_apply, smul_eq_mul, ← map_mul]
      refine (hK₁ i t φ hφ').trans (pow_le_pow_right₀ hX1 ?_)
      rw [hS₁]; exact Finset.single_le_sum (f := K₁) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hy : ‖φ (algebraMap ℤ[X] L u₀)‖ * (2 + ‖fun i => φ (y i)‖) ≤ (2 + ‖t‖) ^ Ky := by
      have e1 : (2 + ‖t‖) ^ K₀ ≤ (2 + ‖t‖) ^ (K₀ + S₁) := pow_le_pow_right₀ hX1 (by omega)
      have e2 : (2 + ‖t‖) ^ S₁ ≤ (2 + ‖t‖) ^ (K₀ + S₁) := pow_le_pow_right₀ hX1 (by omega)
      have e3 : (2 + ‖t‖) ^ Ky = (2 + ‖t‖) ^ (K₀ + S₁) * ((2 + ‖t‖) * (2 + ‖t‖)) := by
        rw [hKy, pow_add, pow_two]
      have e4 : 0 ≤ (2 + ‖t‖) ^ (K₀ + S₁) := by positivity
      have e5 : (4 : ℝ) ≤ (2 + ‖t‖) * (2 + ‖t‖) := by nlinarith
      have e6 : (2 + ‖t‖) ^ (K₀ + S₁) * 4 ≤ (2 + ‖t‖) ^ (K₀ + S₁) * ((2 + ‖t‖) * (2 + ‖t‖)) :=
        mul_le_mul_of_nonneg_left e5 e4
      nlinarith
    have hη1 : ‖φ (algebraMap ℤ[X] L u₀)‖ ^ (c * s) * ‖φ η‖ ≤ (2 + ‖t‖) ^ (Ky * (c * s)) := by
      calc ‖φ (algebraMap ℤ[X] L u₀)‖ ^ (c * s) * ‖φ η‖
          ≤ ‖φ (algebraMap ℤ[X] L u₀)‖ ^ (c * s) * (2 + ‖fun i => φ (y i)‖) ^ (c * s) :=
            mul_le_mul_of_nonneg_left (hηb φ) (by positivity)
        _ = (‖φ (algebraMap ℤ[X] L u₀)‖ * (2 + ‖fun i => φ (y i)‖)) ^ (c * s) := (mul_pow _ _ _).symm
        _ ≤ ((2 + ‖t‖) ^ Ky) ^ (c * s) := pow_le_pow_left₀ (by positivity) hy _
        _ = (2 + ‖t‖) ^ (Ky * (c * s)) := (pow_mul _ _ _).symm
    have he1 : ‖φ (algebraMap ℤ[X] L u₀ * e)‖ ≤ (2 + ‖t‖) ^ Ke := hKe t φ hφ'
    have hc1 : ‖φ (cc j)‖ ≤ (2 + ‖t‖) ^ Kd := by
      refine (hKc j t φ hφ').trans (pow_le_pow_right₀ hX1 ?_)
      rw [hKd]; exact Finset.single_le_sum (f := Kc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hnorm : ‖φ (η' * cc j)‖ = (‖φ (algebraMap ℤ[X] L u₀)‖ ^ (c * s) * ‖φ η‖) *
        ‖φ (algebraMap ℤ[X] L u₀)‖ ^ (c + 1) * ‖φ (algebraMap ℤ[X] L u₀ * e)‖ ^ s * ‖φ (cc j)‖ := by
      rw [hdecomp]; simp only [map_mul, map_pow, norm_mul, norm_pow] <;> ring
    have hexp : Ky * (c * s) + K₀ * (c + 1) + Ke * s + Kd ≤ K' * (s + 1) := by
      have : K' * (s + 1) = (Ky * (c * s) + K₀ * (c + 1) + Ke * s + Kd) +
          (Ky * c + K₀ * (c + 1) * s + Ke + Kd * s) := by rw [hK']; ring
      rw [this]; exact Nat.le_add_right _ _
    rw [hnorm]
    calc (‖φ (algebraMap ℤ[X] L u₀)‖ ^ (c * s) * ‖φ η‖) * ‖φ (algebraMap ℤ[X] L u₀)‖ ^ (c + 1) *
          ‖φ (algebraMap ℤ[X] L u₀ * e)‖ ^ s * ‖φ (cc j)‖
        ≤ (2 + ‖t‖) ^ (Ky * (c * s)) * ((2 + ‖t‖) ^ K₀) ^ (c + 1) * ((2 + ‖t‖) ^ Ke) ^ s *
          (2 + ‖t‖) ^ Kd := by
          refine mul_le_mul ?_ hc1 (by positivity) (by positivity)
          refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) he1 _) (by positivity) (by positivity)
          exact mul_le_mul hη1 (pow_le_pow_left₀ (by positivity) ha1 _) (by positivity) (by positivity)
      _ = (2 + ‖t‖) ^ (Ky * (c * s) + K₀ * (c + 1) + Ke * s + Kd) := by
          rw [← pow_mul, ← pow_mul, pow_add, pow_add, pow_add]
      _ ≤ (2 + ‖t‖) ^ (K' * (s + 1)) := pow_le_pow_right₀ hX1 hexp
  obtain ⟨hdeg, hcoef⟩ := poly_growth (P j) (d : ℝ) (K' * (s + 1)) key
  refine ⟨hdeg.trans (Nat.mul_le_mul_right _ (by omega)), fun k => ?_⟩
  have hb : (d : ℝ) * 3 ^ (K' * (s + 1)) ≤ 2 ^ ((2 * K' + d) * (s + 1)) := by
    rw [show (2 * K' + d) * (s + 1) = d * (s + 1) + 2 * (K' * (s + 1)) by ring, pow_add, pow_mul (2 : ℝ) 2]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · calc (d : ℝ) ≤ 2 ^ d := natCast_le_two_pow_real d
        _ ≤ 2 ^ (d * (s + 1)) := pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
    · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact_mod_cast (hcoef k).trans hb

end MumfordTateTateForms.LG
