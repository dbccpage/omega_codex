import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.LowCoefficients

noncomputable section
namespace ProPGrothendieck.SO.C
open MvPowerSeries Finsupp ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
section
variable {p h : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {x : Fin h ⊕ Fin h → V} {χ : V →* SurfacePowerSeriesRing p h}
  (dn : ∀ D : Subgroup V, IsClosed (D : Set V) → (∀ i, x i ∈ D) → ∀ y, y ∈ D) (cχ : Continuous χ) (hχ : ∀ i, χ (x i) = 1 + X i)
include dn cχ hχ
theorem ad_c0 (y : V) : constantCoeff (χ y) = 1 :=
  dn ((constantCoeff.toMonoidHom.comp χ).eqLocus 1) (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp cχ) continuous_const)
    (fun i => by simp [MonoidHom.eqLocus, hχ]) y
theorem ad_hom {g : V → ℤ_[p]} (c : Continuous g) (a : ∀ u v, g (u * v) = g u + g v) (y : V) :
    g y = ∑ i, coeff (single i 1) (χ y) * g (x i) :=
  dn ((MonoidHom.mk' (fun y => Multiplicative.ofAdd (g y)) a).eqLocus (.mk' (fun y => .ofAdd (∑ i, coeff (single i 1) (χ y) * g (x i))) fun u v =>
    congrArg Multiplicative.ofAdd (by
      simp only [map_mul, ad_c1, ad_c0 dn cχ hχ, one_mul, mul_one, add_mul, Finset.sum_add_distrib]; exact add_comm _ _)))
    (isClosed_eq (f := g) (g := fun y => ∑ i, coeff (single i 1) (χ y) * g (x i)) c
      (continuous_finsetSum _ fun i _ => ((WithPiTopology.continuous_coeff _ _).comp cχ).mul continuous_const))
    (fun j => congrArg Multiplicative.ofAdd (by
      simp [hχ, coeff_one, coeff_X, single_left_inj, -Fintype.sum_sum_type])) y
theorem ad_lin {d : V → SurfacePowerSeriesRing p h} (m : d ∈ ContinuousTwistedCocycles χ) (w : ∀ i, constantCoeff (d (x i)) = 0) (y : V) : constantCoeff (d y) = 0 ∧
    ∀ n, coeff (single n 1) (d y) = ∑ i, coeff (single i 1) (χ y) * coeff (single n 1) (d (x i)) := by
  obtain ⟨c, a⟩ := continuous_and_cocycle_of_mem_Zc₂ m
  have z : ∀ y, constantCoeff (d y) = 0 := fun y => by
    simpa [w] using ad_hom dn cχ hχ (g := fun y => constantCoeff (d y)) ((WithPiTopology.continuous_constantCoeff _).comp c)
      (fun u v => by simp [a, ad_c0 dn cχ hχ]) y
  exact ⟨z y, fun n => ad_hom dn cχ hχ (g := fun y => coeff (single n 1) (d y)) ((WithPiTopology.continuous_coeff _ _).comp c)
      (fun u v => by simp [a, ad_c1, z, ad_c0 dn cχ hχ]) y⟩
theorem adjoint_mem_ideal_filtration [IsTopologicalGroup V] (J : Ideal ℤ_[p]) {y : V} (b : ∀ i, coeff (single i 1) (χ y) ∈ J) (i) (n : ℕ) : adL J n (adE i (χ y)) := by
  have k : ∀ u, χ u⁻¹ * χ u = 1 := fun u => by rw [← map_mul, inv_mul_cancel, map_one]
  have cE : Continuous fun y => adE i (χ y) := continuous_pi fun d => continuous_const.mul ((WithPiTopology.continuous_coeff _ d).comp cχ)
  have : adE i (χ y) = χ y⁻¹ * adE i (χ y) * χ y := by rw [mul_right_comm, k, one_mul]
  rw [this]
  refine ad_mul fun I _ => ?_
  rw [ad_hom dn cχ hχ (g := fun y => coeff I (χ y⁻¹ * adE i (χ y))) ((WithPiTopology.continuous_coeff _ _).comp ((cχ.comp continuous_inv).mul cE))
    (fun u v => by
      rw [← map_add, mul_inv_rev, map_mul χ, map_mul χ, adE_mul]
      congr 1
      linear_combination χ u⁻¹ * adE i (χ u) * k v + χ v⁻¹ * adE i (χ v) * k u) y]
  exact sum_mem fun j _ => J.mul_mem_right _ (b j)
end

theorem ad_of : PrimitiveBracketLosesDegree := by
  intro p _ Y U h x χ c ⟨o, sf, cχ, hχ⟩
  classical
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  have : CompactSpace (SurfacePowerSeriesRing p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : TotallyDisconnectedSpace (SurfacePowerSeriesRing p h) := inferInstanceAs (TotallyDisconnectedSpace (_ → ℤ_[p]))
  have hO : AbsoluteGrothendieck.SecondMomentDistributions.ProP p U := fun N n _ => by
    obtain ⟨j, w⟩ := Y.pro ⟨N.map U.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right
  have dn : ∀ D : Subgroup U, IsClosed (D : Set U) → (∀ i, x i ∈ D) → ∀ y, y ∈ D :=
    fun D c m => SurfaceGroupOuterActions.M.mk_dense hO sf D c (by rintro (i | i) <;> exact m _)
  have ex : ∀ w, SurfaceGroupOuterActions.mu X w = 0 → ∃ d ∈ ContinuousTwistedCocycles χ, ∀ i, d (x i) = w i := fun w hw => by
    have : CompactSpace (⊤ : AddSubgroup (SurfacePowerSeriesRing p h)) := isCompact_iff_compactSpace.1 isCompact_univ
    obtain ⟨d, m, e⟩ := exists_cocycle_with_values₂ (A := ⊤) (fun _ _ _ => trivial) cχ (by
      simpa [Function.comp_def] using (WithPiTopology.continuous_C.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p]))
        ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl))) hO sf (fun i => ⟨w i, trivial⟩) (by simpa only [hχ, add_sub_cancel_left] using hw)
    exact ⟨d, m, congrFun e⟩
  have n0 : 0 < ‖((c + 3).factorial : ℤ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  refine ⟨‖((c + 3).factorial : ℤ_[p])‖⁻¹, fun f u y ε hf fu fy S => ?_⟩
  have e0 : 0 ≤ ε := (norm_nonneg _).trans fy
  have e1 : ε ≤ ‖((c + 3).factorial : ℤ_[p])‖⁻¹ * ε := le_mul_of_one_le_left e0 ((one_le_inv₀ n0).2 (PadicInt.norm_le_one _))
  have c0 := ad_c0 dn cχ hχ
  have S' : ∀ d ∈ ContinuousTwistedCocycles χ, adL (adJ p ε e0) (c + 3) ((χ u - 1) * d y - (χ y - 1) * d u) := fun d m I hI => by
    have := S d m I hI
    rw [(continuous_and_cocycle_of_mem_Zc₂ m).2, (continuous_and_cocycle_of_mem_Zc₂ m).2] at this
    convert this using 0
    show ‖_‖ ≤ _ ↔ _
    congr! 3
    ring
  have hf' := ad_hom dn cχ hχ (g := fun y : U => f y) (hf.1.comp continuous_subtype_val) fun a b => hf.2.2 _ a.2 _ b.2
  have co : ∀ (v : U) n, coeff (single n 1) (χ v - 1) = coeff (single n 1) (χ v) := fun v n => by simp [coeff_one]
  have kz : ∀ j k, ∃ d ∈ ContinuousTwistedCocycles χ, ∀ v, constantCoeff (d v) = 0 ∧ ∀ n, coeff (single n 1) (d v) =
      (if n = k then adS j * coeff (single j.swap 1) (χ v) else 0) - if n = j then adS k * coeff (single k.swap 1) (χ v) else 0 := fun j k => by
    obtain ⟨d, m, e⟩ := ex _ (ad_mu X j k)
    have sC : ∀ j : Fin h ⊕ Fin h, (adS j : SurfacePowerSeriesRing p h) = MvPowerSeries.C (adS j) := fun j => by cases j <;> simp [adS]
    refine ⟨d, m, fun v => ?_⟩
    obtain ⟨z1, z2⟩ := ad_lin dn cχ hχ m (fun i => by simp [e, Pi.single_apply, apply_ite constantCoeff]) v
    refine ⟨z1, fun n => ?_⟩
    rw [z2]
    simp [e, Pi.single_apply, apply_ite (coeff (single n 1)), sC, coeff_X, single_left_inj, mul_comm, -Fintype.sum_sum_type]
    simp [sub_mul, -Fintype.sum_sum_type]
  obtain ⟨⟨m, hm⟩, hb⟩ := ad_wedge sf.1 (adJ p ε e0) (fun i => coeff (single i 1) (χ u)) (fun i => coeff (single i 1) (χ y))
    (fun i => f (x i)) (hf' u ▸ fu) (hf' y ▸ fy) (fun j k n => by
      obtain ⟨d, m, e⟩ := kz j k
      have := S' d m (single k 1 + single k 1) (by simp)
      rw [map_sub, ad_c2 (by simp [c0]) (e _).1, ad_c2 (by simp [c0]) (e _).1] at this
      simp only [Finset.pair_eq_singleton, Finset.sum_singleton, co, (e _).2, if_true, if_neg n] at this
      rw [← Ideal.unit_mul_mem_iff_mem _ (adS_u j)]
      convert this using 1
      ring) (fun j k n w => by
      obtain ⟨d, m, e⟩ := kz j k
      have := S' d m (single k 1 + single j 1) (by simp)
      have ne : (single k 1, single j 1) ≠ ((single j 1, single k 1) : (_ →₀ ℕ) × (_ →₀ ℕ)) := by simp [single_left_inj, n]
      rw [map_sub, ad_c2 (by simp [c0]) (e _).1, ad_c2 (by simp [c0]) (e _).1, Finset.sum_pair ne, Finset.sum_pair ne] at this
      simp only [co, (e _).2, if_true, if_neg n, if_neg n.symm] at this
      rw [← Ideal.unit_mul_mem_iff_mem _ (adS_u j)]
      convert add_mem this (Ideal.mul_mem_left _ (adS k) w) using 1
      ring)
  have hy : adL (adJ p _ (e0.trans e1)) (c + 3) (χ y - 1) := fun I hI => by
    by_cases h0 : I = 0
    · simp [h0, c0]
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 h0
    have h1 : ‖(I i : ℤ_[p]) * coeff I (χ y)‖ ≤ ε := adjoint_mem_ideal_filtration dn cχ hχ _ hb i _ I hI
    obtain ⟨t, ht⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hi) ((I.le_degree i).trans hI.le)
    rw [map_sub, coeff_one, if_neg h0, sub_zero]
    show ‖_‖ ≤ _
    rw [le_inv_mul_iff₀ n0, ht, Nat.cast_mul, norm_mul, mul_right_comm, ← norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans h1
  intro d md I hI
  rw [twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ md).2, sub_zero]
  refine ad_reg (J := adJ p _ (e0.trans e1)) (F := χ u - 1) (m := m) (by simp [c0]) (co u m ▸ hm) (fun I hI => ?_) I hI
  have := add_mem (show _ ∈ adJ p _ (e0.trans e1) from le_trans (S' d md I hI) e1) (ad_mul (G := d u) hy I hI)
  rwa [← map_add, sub_add_cancel] at this
end ProPGrothendieck.SO.C
