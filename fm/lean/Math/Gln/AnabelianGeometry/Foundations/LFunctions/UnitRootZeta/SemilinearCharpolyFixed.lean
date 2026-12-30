import Mathlib

namespace PadicSections
namespace G

open Polynomial
open Classical

theorem repr_semilinear_apply {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : Type} [Fintype n]
    (τ : k →+* k) (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = τ c • T v)
    (b : Module.Basis n k V) (v : V) (r : n) :
    b.repr (T v) r = ∑ i, b.repr (T (b i)) r * τ (b.repr v i) := by
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hT, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem neg_one_pow_card_mul_prod_map {K : Type} [CommRing K] (s : Multiset K) (g : K → K) :
    (-1) ^ Multiset.card s * (s.map g).prod = (s.map (fun x => -g x)).prod := by
  rw [← Multiset.card_map g s, ← Multiset.prod_map_neg, Multiset.map_map]; rfl

theorem charpoly_pow_eq_prod_roots {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (j : ℕ) (hj : 1 ≤ j) :
    LinearMap.charpoly (f ^ j) =
      ((LinearMap.charpoly f).roots.map (fun a => X - C (a ^ j))).prod := by
  classical
  apply Polynomial.funext
  intro t
  set n := Module.finrank K V with hn
  set R := ((X : K[X]) ^ j - C t).roots with hR
  have hmon : ((X : K[X]) ^ j - C t).Monic := monic_X_pow_sub_C t (by omega)
  have hfac : (X : K[X]) ^ j - C t = (R.map (fun w => X - C w)).prod :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic hmon
  have hcardR : Multiset.card R = j := by
    rw [hR, IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]
  set L := (LinearMap.charpoly f).roots with hL
  have hcardL : Multiset.card L = n := by
    rw [hL, IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]
  have hdet : ∀ w : K, LinearMap.det (f - algebraMap K _ w) =
      (-1) ^ n * (L.map (fun l => w - l)).prod := by
    intro w
    have h1 : f - algebraMap K _ w = (-1 : K) • (algebraMap K _ w - f) := by
      rw [neg_one_smul, neg_sub]
    rw [h1, LinearMap.det_smul, ← LinearMap.eval_charpoly,
      (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (LinearMap.charpoly_monic f)]
  let φ : K[X] →* K := (LinearMap.det : (V →ₗ[K] V) →* K).comp
    ((Polynomial.aeval f : K[X] →ₐ[K] (V →ₗ[K] V)).toRingHom.toMonoidHom)
  have hφ : ∀ p : K[X], φ p = LinearMap.det (Polynomial.aeval f p) := fun p => rfl
  have hae : LinearMap.det (f ^ j - algebraMap K _ t) =
      (R.map (fun w => LinearMap.det (f - algebraMap K _ w))).prod := by
    have := congrArg φ hfac
    rw [map_multiset_prod, Multiset.map_map] at this
    simpa [hφ, Function.comp_def] using this
  have hLHS : LinearMap.det (f ^ j - algebraMap K _ t) =
      (-1) ^ n * (LinearMap.charpoly (f ^ j)).eval t := by
    have h1 : f ^ j - algebraMap K _ t = (-1 : K) • (algebraMap K _ t - f ^ j) := by
      rw [neg_one_smul, neg_sub]
    rw [h1, LinearMap.det_smul, ← LinearMap.eval_charpoly]
  have hroot : ∀ l : K, l ^ j - t = (R.map (fun w => l - w)).prod := by
    intro l
    have := congrArg (Polynomial.eval l) hfac
    simpa [eval_multiset_prod, Multiset.map_map, Function.comp_def] using this
  have hne : ((-1 : K) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hne
  rw [← hLHS, hae]
  simp only [hdet]
  rw [eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcardR]
  have e2 : (-1 : K) ^ n * (L.map (fun l => t - l ^ j)).prod = (L.map (fun l => l ^ j - t)).prod := by
    rw [← hcardL, neg_one_pow_card_mul_prod_map]
    congr 1
    exact Multiset.map_congr rfl (fun x _ => by ring)
  rw [e2]
  simp only [hroot]
  have e3 : ∀ l : K, (R.map (fun w => l - w)).prod = (-1) ^ j * (R.map (fun w => w - l)).prod := by
    intro l
    rw [← hcardR, neg_one_pow_card_mul_prod_map]
    congr 1
    exact Multiset.map_congr rfl (fun x _ => by ring)
  simp only [e3]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcardL,
    Multiset.prod_map_prod_map R L]
  ring

theorem reverse_X_sub_C₃ {K : Type} [Field K] (a : K) : (X - C a : K[X]).reverse = 1 - C a * X := by
  ext n
  rw [coeff_reverse, natDegree_X_sub_C]
  rcases n with _ | _ | n
  · rw [revAt_le (by omega)]; simp
  · rw [revAt_le (by omega)]; simp [coeff_one]
  · rw [revAt_eq_self_of_lt (by omega)]; simp [coeff_X, coeff_one]

theorem reverse_prod_X_sub_C₂ {K : Type} [Field K] (s : Multiset K) :
    ((s.map (fun a => X - C a)).prod).reverse = (s.map (fun a => 1 - C a * X)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero]; rw [← C_1, reverse_C]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih, reverse_X_sub_C₃,
      Multiset.map_cons, Multiset.prod_cons]

theorem coe_multiset_prod_powerSeries {K : Type} [Field K] {ι : Type} (s : Multiset ι) (g : ι → K[X]) :
    (((s.map g).prod : K[X]) : PowerSeries K) = (s.map (fun x => (g x : PowerSeries K))).prod := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]; rfl

theorem reverse_prod_eq_prod_nonzero_roots {K : Type} [Field K] (L : Multiset K) (j : ℕ) (hj : 1 ≤ j) :
    (L.map (fun a => 1 - C (a ^ j) * X)).prod =
      ((L.filter (· ≠ 0)).map (fun a => 1 - C (a ^ j) * X)).prod := by
  classical
  conv_lhs => rw [← Multiset.filter_add_not (· ≠ 0) L]
  rw [Multiset.map_add, Multiset.prod_add]
  have h1 : ((L.filter (fun a => ¬ a ≠ 0)).map (fun a => 1 - C (a ^ j) * X)).prod = 1 := by
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    have ha0 : a = 0 := by simpa using (Multiset.mem_filter.1 ha).2
    subst ha0
    rw [zero_pow (by omega)]; simp
  rw [h1, mul_one]

theorem natDegree_prod_one_sub_C_mul_X {K : Type} [Field K] (L : Multiset K) (hL : ∀ a ∈ L, a ≠ 0) :
    (L.map (fun a => 1 - C a * X)).prod.natDegree = Multiset.card L := by
  have hf : ∀ a : K, a ≠ 0 → (1 - C a * X : K[X]) = C (-a) * X + C 1 := by
    intro a _; simp only [map_neg, C_1]; ring
  have hd : ∀ a : K, a ≠ 0 → (1 - C a * X : K[X]).natDegree = 1 := by
    intro a ha
    rw [hf a ha, natDegree_add_C, natDegree_C_mul_X _ (neg_ne_zero.2 ha)]
  rw [natDegree_multiset_prod]
  · rw [Multiset.map_map]
    have : ∀ a ∈ L, (natDegree ∘ fun a : K => (1 - C a * X : K[X])) a = 1 :=
      fun a ha => hd a (hL a ha)
    rw [Multiset.map_congr rfl this]
    simp
  · intro h0
    obtain ⟨a, ha, h⟩ := Multiset.mem_map.1 h0
    have := hd a (hL a ha)
    rw [h] at this
    simp at this

theorem multiset_map_units_val_map {K M : Type} [Field K] (α : Multiset Kˣ) (f : K → M) :
    α.map (fun a => f (a : K)) = (α.map Units.val).map f := by
  simp [Multiset.bind_singleton, Multiset.map_map]

theorem reverse_charpoly_pow_eq_prod_units {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : V →ₗ[K] V) :
    ∃ α : Multiset Kˣ, Multiset.card α = (LinearMap.charpoly A).reverse.natDegree ∧
      α.map Units.val = (LinearMap.charpoly A).roots.filter (· ≠ 0) ∧
      ∀ j : ℕ, 1 ≤ j → (((LinearMap.charpoly (A ^ j)).reverse : K[X]) : PowerSeries K) =
        (α.map (fun a => (1 : PowerSeries K) - PowerSeries.C ((a : K) ^ j) * PowerSeries.X)).prod := by
  classical
  set L := (LinearMap.charpoly A).roots with hL
  set L0 := L.filter (· ≠ 0) with hL0
  have hmem : ∀ x ∈ L0, x ≠ 0 := fun x hx => (Multiset.mem_filter.1 hx).2
  let α : Multiset Kˣ := L0.attach.map (fun x => Units.mk0 x.1 (hmem x.1 x.2))
  have hα : α.map Units.val = L0 := by
    simp only [α, Multiset.map_map, Function.comp_def, Units.val_mk0]
    exact Multiset.attach_map_val L0
  have hrev : ∀ j : ℕ, 1 ≤ j → (LinearMap.charpoly (A ^ j)).reverse =
      (L0.map (fun a => 1 - C (a ^ j) * X)).prod := by
    intro j hj
    rw [charpoly_pow_eq_prod_roots A j hj]
    have : (L.map (fun a => X - C (a ^ j))).prod = ((L.map (· ^ j)).map (fun a => X - C a)).prod := by
      rw [Multiset.map_map]; rfl
    rw [this, reverse_prod_X_sub_C₂, Multiset.map_map]
    exact reverse_prod_eq_prod_nonzero_roots L j hj
  refine ⟨α, ?_, hα, ?_⟩
  · have h1 := hrev 1 le_rfl
    rw [pow_one] at h1
    rw [h1]
    simp only [pow_one]
    rw [natDegree_prod_one_sub_C_mul_X L0 hmem]
    simp [α]
  · intro j hj
    rw [hrev j hj, coe_multiset_prod_powerSeries, multiset_map_units_val_map α (fun a : K => (1 : PowerSeries K) - PowerSeries.C (a ^ j) * PowerSeries.X), hα]
    refine congrArg Multiset.prod (Multiset.map_congr rfl (fun a _ => ?_))
    simp [Polynomial.coe_C, Polynomial.coe_X]

theorem map_prod_nonzero_roots_of_map_eq {K : Type} [Field K] [IsAlgClosed K] (P : K[X]) (τ : K →+* K)
    (h : P.map τ = P) : τ ((P.roots.filter (· ≠ 0)).prod) = (P.roots.filter (· ≠ 0)).prod := by
  classical
  have hr : P.roots.map τ = P.roots := by rw [← (IsAlgClosed.splits P).roots_map τ, h]
  rw [map_multiset_prod]
  congr 1
  conv_rhs => rw [← hr]
  rw [Multiset.filter_map]
  congr 1
  apply Multiset.filter_congr
  intro x _
  simp

theorem charpoly_map_eq_of_semilinear_comp {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (τ ρ : k →+* k) (hτρ : ∀ c, τ (ρ c) = c)
    (T C : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = τ c • T v)
    (hC : ∀ (c : k) (v : V), C (c • v) = ρ c • C v) (A : V →ₗ[k] V)
    (h1 : ∀ v, A v = T (C v)) (h2 : ∀ v, A v = C (T v)) :
    (LinearMap.charpoly A).map τ = LinearMap.charpoly A := by
  let b := Module.finBasis k V
  let mT : Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k :=
    fun r i => b.repr (T (b i)) r
  let mC : Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k :=
    fun r i => b.repr (C (b i)) r
  have e1 : LinearMap.toMatrix b b A = mT * mC.map τ := by
    ext r i
    rw [LinearMap.toMatrix_apply, h1, repr_semilinear_apply τ T hT b, Matrix.mul_apply]
    rfl
  have e2 : LinearMap.toMatrix b b A = mC * mT.map ρ := by
    ext r i
    rw [LinearMap.toMatrix_apply, h2, repr_semilinear_apply ρ C hC b, Matrix.mul_apply]
    rfl
  have e3 : mC.map τ * mT = (mC * mT.map ρ).map τ := by
    rw [Matrix.map_mul, Matrix.map_map]
    congr 1
    ext r i
    simp [hτρ]
  rw [← LinearMap.charpoly_toMatrix A b]
  symm
  calc (LinearMap.toMatrix b b A).charpoly = (mT * mC.map τ).charpoly := by rw [e1]
    _ = (mC.map τ * mT).charpoly := Matrix.charpoly_mul_comm _ _
    _ = ((mC * mT.map ρ).map τ).charpoly := by rw [e3]
    _ = (LinearMap.toMatrix b b A).charpoly.map τ := by rw [Matrix.charpoly_map, e2]

end G
end PadicSections
