import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.ThetaPairingDefs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section CProdAux
open Polynomial

theorem countable_of_finiteDimensional_rat (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] : Countable K :=
  Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.toEquiv.symm

theorem exists_algEquiv_of_minpoly_root {F : Type} [Field F] [Algebra F ℂ] [Countable F] {x y : ℂ}
    (hx : IsIntegral F x) (hy : aeval y (minpoly F x) = 0) : ∃ γ : ℂ ≃ₐ[F] ℂ, γ x = y := by
  have := aut_poly_countable F
  have : CharZero F := RingHom.charZero (algebraMap F ℂ)
  have irr := minpoly.irreducible hx
  have : Fact (Irreducible (minpoly F x)) := ⟨irr⟩
  have : Countable (AdjoinRoot (minpoly F x)) := AdjoinRoot.mk_surjective.countable
  have inj : ∀ f : AdjoinRoot (minpoly F x) →ₐ[F] ℂ, Function.Injective f :=
    fun f => f.toRingHom.injective
  obtain ⟨γ, hγ⟩ := aut_alg
    (AdjoinRoot.liftAlgHom (minpoly F x) (Algebra.ofId F ℂ) x (minpoly.aeval F x))
    (AdjoinRoot.liftAlgHom (minpoly F x) (Algebra.ofId F ℂ) y hy)
    (inj _) (inj _)
  have h1 := hγ (AdjoinRoot.root _)
  erw [AdjoinRoot.liftAlgHom_root, AdjoinRoot.liftAlgHom_root] at h1
  exact ⟨γ, h1⟩

theorem minpoly_roots_coeff_zero_eq_prod {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {x : ℂ}
    (hx : IsIntegral K x) :
    ((minpoly K x).map (algebraMap K ℂ)).roots.card = (minpoly K x).natDegree ∧
    (∀ r ∈ ((minpoly K x).map (algebraMap K ℂ)).roots, ∃ γ : ℂ ≃ₐ[K] ℂ, γ x = r) ∧
    x ∈ ((minpoly K x).map (algebraMap K ℂ)).roots ∧
    algebraMap K ℂ ((minpoly K x).coeff 0) =
      (-1) ^ (minpoly K x).natDegree * ((minpoly K x).map (algebraMap K ℂ)).roots.prod := by
  have := countable_of_finiteDimensional_rat K
  have hm := (minpoly.monic hx).map (algebraMap K ℂ)
  have hs : ((minpoly K x).map (algebraMap K ℂ)).Splits := IsAlgClosed.splits _
  have hne : (minpoly K x).map (algebraMap K ℂ) ≠ 0 := hm.ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  · intro r hr
    rw [mem_roots hne, IsRoot, eval_map_algebraMap] at hr
    exact exists_algEquiv_of_minpoly_root hx hr
  · rw [mem_roots hne, IsRoot, eval_map_algebraMap]
    exact minpoly.aeval K x
  · have := hs.coeff_zero_eq_prod_roots_of_monic hm
    rw [coeff_map, natDegree_map] at this
    exact this

theorem norm_multiset_map_prod_le_pow_card {R : Multiset ℂ} {H : ℝ} (hH : 0 ≤ H) (f : ℂ → ℂ)
    (h : ∀ r ∈ R, ‖f r‖ ≤ H) : ‖(R.map f).prod‖ ≤ H ^ Multiset.card R := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, norm_mul,
      mul_comm (H ^ _)]
    exact mul_le_mul (h a (by simp)) (ih fun r hr => h r (by simp [hr])) (norm_nonneg _) hH

theorem norm_conj_minpoly_coeff_zero_le {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {H : ℝ} {x : ℂ}
    (h : IsSmallAlgebraicInteger H x) (hH : 0 ≤ H) (hx : IsIntegral K x) (σ : ℂ ≃+* ℂ) :
    ‖σ (algebraMap K ℂ ((minpoly K x).coeff 0))‖ ≤ H ^ (minpoly K x).natDegree := by
  obtain ⟨hc, hr, -, hy⟩ := minpoly_roots_coeff_zero_eq_prod hx
  rw [hy, map_mul, map_pow, map_neg, map_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, ← hc, map_multiset_prod]
  exact norm_multiset_map_prod_le_pow_card hH σ fun r hr' => by
    obtain ⟨γ, rfl⟩ := hr r hr'
    exact h.2 (γ.toRingEquiv.trans σ)

theorem one_le_norm_minpoly_coeff_zero_mul_pow {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {H : ℝ} {x : ℂ}
    (h : IsSmallAlgebraicInteger H x) (hH : 1 ≤ H) (hx0 : x ≠ 0) :
    IsIntegral K x ∧ 1 ≤ ‖algebraMap K ℂ ((minpoly K x).coeff 0)‖ *
      (H ^ (minpoly K x).natDegree) ^ (Module.finrank ℚ K - 1) := by
  classical
  have := countable_of_finiteDimensional_rat K
  have hxK : IsIntegral K x := h.1.tower_top
  refine ⟨hxK, ?_⟩
  obtain ⟨hc, hr, -, hyR⟩ := minpoly_roots_coeff_zero_eq_prod hxK
  set y : K := (minpoly K x).coeff 0 with hy
  have hy0 : y ≠ 0 := minpoly.coeff_zero_ne_zero hxK hx0
  have hyi : IsIntegral ℤ y := by
    have h1 : IsIntegral ℤ (algebraMap K ℂ y) := by
      rw [hyR]
      refine IsIntegral.mul (IsIntegral.pow (IsIntegral.neg isIntegral_one) _)
        (IsIntegral.multiset_prod fun r hr' => ?_)
      obtain ⟨γ, rfl⟩ := hr r hr'
      exact h.1.map ((γ : ℂ →+* ℂ).toIntAlgHom)
    exact (isIntegral_algHom_iff ((algebraMap K ℂ).toIntAlgHom) (algebraMap K ℂ).injective).1 h1
  have hN0 : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy0
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hyi)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hN0 (by rw [← hm, map_zero])
  have h1 : (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ y)‖ := by
    rw [← hm, eq_intCast (algebraMap ℤ ℚ) m, map_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm0
  have hprod : algebraMap ℚ ℂ (Algebra.norm ℚ y) = ∏ σ : K →ₐ[ℚ] ℂ, σ y :=
    Algebra.norm_eq_prod_embeddings ℚ ℂ y
  rw [← Finset.mul_prod_erase Finset.univ (fun σ : K →ₐ[ℚ] ℂ => σ y)
    (Finset.mem_univ K.val)] at hprod
  have hb : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ y‖ ≤ H ^ (minpoly K x).natDegree := fun σ => by
    obtain ⟨τ, hτ⟩ := ext_hom (algebraMap K ℂ) (σ : K →+* ℂ)
    have := norm_conj_minpoly_coeff_zero_le h (by linarith) hxK τ
    rw [← hy, hτ] at this
    exact this
  have hcard : (Finset.univ.erase K.val).card = Module.finrank ℚ K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, AlgHom.card]
  have h2 : ‖∏ σ ∈ Finset.univ.erase K.val, σ y‖ ≤
      (H ^ (minpoly K x).natDegree) ^ (Module.finrank ℚ K - 1) := by
    rw [norm_prod, ← hcard, ← Finset.prod_const]
    gcongr with σ hσ
    exact hb σ
  rw [hprod, norm_mul] at h1
  calc (1 : ℝ) ≤ ‖K.val y‖ * ‖∏ σ ∈ Finset.univ.erase K.val, σ y‖ := h1
    _ ≤ ‖algebraMap K ℂ y‖ * (H ^ (minpoly K x).natDegree) ^ (Module.finrank ℚ K - 1) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

theorem expTwoPiI_nat_mul (k : ℕ) (a : ℝ) : ee (k * a) = ee a ^ k := by
  rw [ee, ee, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem expTwoPiI_int_mul (k : ℤ) (a : ℝ) : ee (k * a) = ee a ^ k := by
  rw [ee, ee, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem expTwoPiI_add₃ (a b : ℝ) : ee (a + b) = ee a * ee b := by
  rw [ee, ee, ee, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expTwoPiI_intCast₃ (k : ℤ) : ee k = 1 := by
  rw [ee, show (2 * (Real.pi : ℂ) * I * ((k : ℝ) : ℂ)) = k * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem symplecticForm_map_intCast {S : Type} [CommRing S] : (StandardAlternatingMatrix₂ ℤ g).map (Int.cast : ℤ → S) = StandardAlternatingMatrix₂ S g := by
  ext i j
  simp only [StandardAlternatingMatrix₂, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
    simp [Matrix.one_apply, apply_ite (Int.cast : ℤ → S)]

theorem symplecticForm_mul_self_eq_neg_one (S : Type) [CommRing S] : StandardAlternatingMatrix₂ S g * StandardAlternatingMatrix₂ S g = -1 := by
  rw [StandardAlternatingMatrix₂, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, fromBlocks_multiply,
    show (-1 : Matrix (Fin (g + g)) (Fin (g + g)) S) =
      (-1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) S).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm by ext i j; simp [Matrix.one_apply]]
  congr 1
  ext (a | a) (b | b) <;> simp [Matrix.one_apply]

theorem det_symplecticForm_mul_self : (StandardAlternatingMatrix₂ ℤ g).det * (StandardAlternatingMatrix₂ ℤ g).det = 1 := by
  rw [← Matrix.det_mul, symplecticForm_mul_self_eq_neg_one, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one,
    ← two_mul, pow_mul]
  norm_num

theorem isCoprime_det_of_similitude_congr {m : ℕ} [NeZero m] {U : Mat ℤ (g + g)} {χ : ℤ}
    (h3 : ∀ i j, (m : ℤ) ∣ (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U - χ • StandardAlternatingMatrix₂ ℤ g) i j) (hc : IsCoprime χ m) :
    IsCoprime U.det m := by
  have key : (Int.castRingHom (ZMod m)) (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U).det =
      (Int.castRingHom (ZMod m)) (χ • StandardAlternatingMatrix₂ ℤ g).det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := h3 i j
    rw [Matrix.sub_apply] at this
    exact dvd_sub_comm.1 this
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin]
    at key
  simp only [map_mul, map_pow, Int.coe_castRingHom] at key
  have hE : IsUnit ((StandardAlternatingMatrix₂ ℤ g).det : ZMod m) := by
    have := congrArg (Int.cast : ℤ → ZMod m) (det_symplecticForm_mul_self (g := g))
    rw [Int.cast_mul, Int.cast_one] at this
    exact IsUnit.of_mul_eq_one _ this
  have hχ : IsUnit (χ : ZMod m) := by
    obtain ⟨a, b, hab⟩ := hc
    have := congrArg (Int.cast : ℤ → ZMod m) hab
    push_cast at this
    rw [ZMod.natCast_self, mul_zero, add_zero] at this
    exact IsUnit.of_mul_eq_one (a : ZMod m) (by rw [mul_comm]; exact this)
  have hU : IsUnit (U.det : ZMod m) := by
    have : IsUnit ((U.det : ZMod m) * (StandardAlternatingMatrix₂ ℤ g).det * U.det) := key ▸ (hχ.pow _).mul hE
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left this)
  obtain ⟨v, hv⟩ := hU.exists_right_inv
  have hv' : ((U.det * (ZMod.cast v : ℤ) : ℤ) : ZMod m) = ((1 : ℤ) : ZMod m) := by
    rw [Int.cast_mul, ZMod.intCast_zmod_cast, Int.cast_one]
    exact hv
  obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hv'
  exact ⟨ZMod.cast v, s, by linarith⟩

theorem symplecticPairing_torsion_of_ne_zero (N : ℕ) (hN : N ≠ 0) (v w : Fin (g + g) → ℤ) :
    RealAlternatingForm (rr N v) (rr N w) = ((v ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ w : ℤ) : ℝ) / (N : ℝ) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  simp only [RealAlternatingForm, rr, dotProduct, Matrix.mulVec, ← symplecticForm_map_intCast (S := ℝ) (g := g),
    Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem exists_symplecticPairing_mulVec_eq_add {N : ℕ} {U : Mat ℤ (g + g)} {χ : ℤ}
    (h3 : ∀ i j, (2 * N ^ 2 : ℤ) ∣ (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U - χ • StandardAlternatingMatrix₂ ℤ g) i j) (b m : Fin (g + g) → ℤ) :
    ∃ s : ℤ, (U *ᵥ b) ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ (U *ᵥ m) = χ * (b ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ m) + 2 * N ^ 2 * s := by
  have hid : (U *ᵥ b) ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ (U *ᵥ m) = b ⬝ᵥ (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U) *ᵥ m := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec b Uᵀ,
      Matrix.vecMul_transpose]
  have hd : (2 * N ^ 2 : ℤ) ∣ b ⬝ᵥ (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U - χ • StandardAlternatingMatrix₂ ℤ g) *ᵥ m := by
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right
      (Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (h3 i j) _) _
  obtain ⟨s, hs⟩ := hd
  refine ⟨s, ?_⟩
  rw [hid, ← hs, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  ring

end CProdAux

section CProdRes

noncomputable def algEquivRestrictBaseHom {K K' : IntermediateField ℚ ℂ} (hK : K ≤ K') : (ℂ ≃ₐ[K'] ℂ) →* (ℂ ≃ₐ[K] ℂ) where
  toFun γ := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun a => γ.commutes ⟨a, hK a.2⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

noncomputable def galoisRepRestrict {K K' : IntermediateField ℚ ℂ} (hK : K ≤ K') (X : GalRep K n) : GalRep K' n where
  r N := (X.r N).comp (algEquivRestrictBaseHom hK)
  rep_castHom_compatible h hN γ := X.rep_castHom_compatible h hN _
  χ N := (X.χ N).comp (algEquivRestrictBaseHom hK)
  χ_spec N hN γ := X.χ_spec N hN (algEquivRestrictBaseHom hK γ)
  ψ := X.ψ
  ψ_ne := X.ψ_ne
  ψ_eq N hN γ := X.ψ_eq N hN _

end CProdRes

end MumfordTateTateForms
