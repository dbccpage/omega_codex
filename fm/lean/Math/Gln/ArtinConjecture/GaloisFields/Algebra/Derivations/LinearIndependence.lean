import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LogarithmicDerivation

def mkD {S M : Type} [CommRing S] [AddCommGroup M] [Module S M] (f : S → M)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hmul : ∀ x y, f (x * y) = x • f y + y • f x) :
    Derivation ℤ S M :=
  Derivation.mk' (AddMonoidHom.mk' f hadd).toIntLinearMap hmul

theorem mkD_apply {S M : Type} [CommRing S] [AddCommGroup M] [Module S M] (f : S → M)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hmul : ∀ x y, f (x * y) = x • f y + y • f x) (x : S) :
    mkD f hadd hmul x = f x := rfl

theorem etale_uniq {S B M : Type} [CommRing S] [CommRing B] [Algebra S B] [Algebra.FormallyEtale S B]
    [AddCommGroup M] [Module B M] (f : B → M) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hmul : ∀ x y, f (x * y) = x • f y + y • f x) (h0 : ∀ s, f (algebraMap S B s) = 0) (b : B) : f b = 0 := by
  let D := mkD f hadd hmul
  let L := D.liftKaehlerDifferential
  have key : ∀ ω : Ω[S⁄ℤ], L (KaehlerDifferential.map ℤ ℤ S B ω) = 0 := by
    intro ω
    have hω : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D ℤ S)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
      exact h0 s
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx =>
      rw [LinearMap.map_smul, ← algebraMap_smul B a, LinearMap.map_smul, hx, smul_zero]
  have hz : ∀ z, L (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ S B z) = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b ω =>
      rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, KaehlerDifferential.mapBaseChange_tmul,
        LinearMap.map_smul, key, smul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have h1 := hz ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ S B).symm (KaehlerDifferential.D ℤ B b))
  rw [LinearEquiv.apply_symm_apply, Derivation.liftKaehlerDifferential_comp_D] at h1
  exact h1

theorem etale_ext {S B M : Type} [CommRing S] [CommRing B] [Algebra S B] [Algebra.FormallyEtale S B]
    [AddCommGroup M] [Module B M] [Module S M] [IsScalarTower S B M] (d : Derivation ℤ S M) :
    ∃ d' : Derivation ℤ B M, ∀ s, d' (algebraMap S B s) = d s := by
  let L := (d.liftKaehlerDifferential.liftBaseChange B) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ S B).symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D ℤ B), fun s => ?_⟩
  simp [L, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul]

theorem exists_derivation_extension_of_etale {S B M : Type} [CommRing S] [CommRing B] [Algebra S B] [Algebra.FormallyEtale S B]
    [AddCommGroup M] [Module B M] [Module S M] [IsScalarTower S B M] (g : S → M)
    (hadd : ∀ x y, g (x + y) = g x + g y) (hmul : ∀ x y, g (x * y) = x • g y + y • g x) :
    ∃ f : B → M, (∀ x y, f (x + y) = f x + f y) ∧ (∀ x y, f (x * y) = x • f y + y • f x) ∧
      ∀ s, f (algebraMap S B s) = g s := by
  obtain ⟨D', hD'⟩ := etale_ext (S := S) (B := B) (M := M) (mkD g hadd hmul)
  exact ⟨D', fun x y => map_add D' x y, fun x y => D'.leibniz x y, fun s => hD' s⟩

open MvPowerSeries in
theorem chain {O : Type} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] {m d : ℕ}
    (φ : MvPowerSeries (Fin m) O →+* MvPowerSeries (Fin d) O) (hC : ∀ o, φ (C o) = C o)
    (hX : ∀ i, φ (X i) ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O)) (l : Fin d)
    (s : MvPowerSeries (Fin m) O) :
    CompatibilityTheory.MvPowerSeries.pderiv O l (φ s) = ∑ i, φ (CompatibilityTheory.MvPowerSeries.pderiv O i s) * CompatibilityTheory.MvPowerSeries.pderiv O l (φ (X i)) := by
  set lin : MvPowerSeries (Fin m) O → MvPowerSeries (Fin d) O :=
    fun s => ∑ i, φ (CompatibilityTheory.MvPowerSeries.pderiv O i s) * CompatibilityTheory.MvPowerSeries.pderiv O l (φ (X i)) with hlin
  have linmul : ∀ a b, lin (a * b) = φ a * lin b + φ b * lin a := by
    intro a b
    simp only [hlin, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have linadd : ∀ a b, lin (a + b) = lin a + lin b := by
    intro a b
    simp only [hlin, map_add, add_mul, Finset.sum_add_distrib]
  set δ : MvPowerSeries (Fin m) O → MvPowerSeries (Fin d) O := fun s => CompatibilityTheory.MvPowerSeries.pderiv O l (φ s) - lin s with hδ
  have hadd : ∀ a b, δ (a + b) = δ a + δ b := by
    intro a b; simp only [hδ, linadd, map_add]; ring
  have hmul : ∀ a b, δ (a * b) = φ a * δ b + φ b * δ a := by
    intro a b; simp only [hδ, linmul, map_mul, Derivation.leibniz, smul_eq_mul]; ring
  have hδX : ∀ j, δ (X j) = 0 := by
    intro j
    simp only [hδ, hlin, sub_eq_zero]
    rw [Finset.sum_eq_single j]
    · rw [pderiv_X_self, map_one, one_mul]
    · intro i _ hij; rw [pderiv_X_of_ne (Ne.symm hij), map_zero, zero_mul]
    · simp
  have hδC : ∀ o, δ (C o) = 0 := by
    intro o; simp [hδ, hlin, hC]
  let δh : MvPowerSeries (Fin m) O →+ MvPowerSeries (Fin d) O := AddMonoidHom.mk' δ hadd
  let I : Ideal (MvPowerSeries (Fin d) O) := Ideal.span (Set.range δ)
  have hI : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) O) • I := by
    rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    have hs : s - C (constantCoeff s) ∈ Ideal.span (Set.range (X : Fin m → MvPowerSeries (Fin m) O)) := by
      rw [← ArtinSoluble.CA.ker_constantCoeff, RingHom.mem_ker]; simp
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hs
    have e1 : δ s = δ (C (constantCoeff s)) + δ (s - C (constantCoeff s)) := by rw [← hadd]; ring_nf
    have e2 : δ (s - C (constantCoeff s)) = ∑ i, φ (X i) * δ (c i) := by
      rw [← hc]
      change δh (∑ i, c i * X i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change δ (c i * X i) = _
      rw [hmul, hδX, mul_zero, zero_add]
    rw [SetLike.mem_coe, e1, hδC, zero_add, e2]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem_smul (hX i) (Ideal.subset_span ⟨c i, rfl⟩)
  have hbot : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ I (IsNoetherian.noetherian I) hI
    (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  have : δ s = 0 := by
    have : δ s ∈ I := Ideal.subset_span ⟨s, rfl⟩
    rwa [hbot, Ideal.mem_bot] at this
  exact sub_eq_zero.1 this

open MvPowerSeries in
theorem const_of_pderiv {O : Type} [CommRing O] [IsDomain O] [CharZero O] {m : ℕ}
    (f : MvPowerSeries (Fin m) O) (h : ∀ i, CompatibilityTheory.MvPowerSeries.pderiv O i f = 0) : f = C (constantCoeff f) := by
  ext e
  rw [coeff_C]
  split_ifs with he
  · rw [he, coeff_zero_eq_constantCoeff_apply]
  · obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! H; exact he (Finsupp.ext H)
    have hle : Finsupp.single i 1 ≤ e := by
      rw [Finsupp.single_le_iff]; omega
    have h2 := MvPowerSeries.coeff_pderiv (i := i) f (e - Finsupp.single i 1)
    rw [h i, map_zero, tsub_add_cancel_of_le hle] at h2
    have hne : (((e - Finsupp.single i 1 : Fin m →₀ ℕ) i : ℕ) : O) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
    exact (mul_eq_zero.1 h2.symm).resolve_right hne

theorem linearIndependent_row_of_det_submatrix_ne_zero {K ι n : Type} [Field K] [Fintype ι] [DecidableEq ι] (Q : Matrix ι n K) (c : ι → n)
    (h : (Q.submatrix id c).det ≠ 0) : LinearIndependent K Q.row := by
  have hu : IsUnit (Q.submatrix id c) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  have := Matrix.linearIndependent_rows_iff_isUnit.2 hu
  exact LinearIndependent.of_comp (LinearMap.funLeft K K c) this

theorem exists_det {K ι n : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype n] (Q : Matrix ι n K)
    (h : LinearIndependent K Q.row) : ∃ c : ι → n, (Q.submatrix id c).det ≠ 0 := by
  have hr : Module.finrank K (Submodule.span K (Set.range Q.col)) = Fintype.card ι := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row, finrank_span_eq_card h]
  have htop : Submodule.span K (Set.range Q.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hr, Module.finrank_fintype_fun_eq_card])
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (Set.range Q.col)
  have hfin : b.Finite := (Set.finite_range _).subset hb
  have := hfin.fintype
  let B := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, htop])
  have hcard : Fintype.card b = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let e : ι ≃ b := Fintype.equivOfCardEq hcard.symm
  have hc : ∀ i, ∃ j, Q.col j = (e i : ι → K) := fun i => hb (e i).2
  choose c hc using hc
  refine ⟨c, fun h0 => ?_⟩
  have hu : ¬ IsUnit (Q.submatrix id c) := by
    rw [Matrix.isUnit_iff_isUnit_det, h0]; exact not_isUnit_zero
  apply hu
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  have : (Q.submatrix id c).col = (Subtype.val : b → ι → K) ∘ e := by
    funext k i; rw [Function.comp_apply, ← hc k]; rfl
  rw [this]
  exact hli.comp e e.injective

theorem linearIndependent_of_mem_span {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] (u w : ι → V)
    (hu : LinearIndependent K u) (h : ∀ i, u i ∈ Submodule.span K (Set.range w)) : LinearIndependent K w := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  have : FiniteDimensional K (Submodule.span K (Set.range w)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range w)
  apply le_antisymm
  · rw [← finrank_span_eq_card hu]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 h))
  · exact finrank_range_le_card w

end ArtinGaloisProofs.LogarithmicDerivation
