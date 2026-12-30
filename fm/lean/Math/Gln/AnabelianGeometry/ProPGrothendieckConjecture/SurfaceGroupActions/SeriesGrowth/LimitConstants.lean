import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Filter
theorem map_sy_apply {R S : Type} [CommRing R] [CommRing S] {h : ℕ} (φ : R →+* S) (u v : Ix h → R) :
    φ (sy u v) = sy (fun j => φ (u j)) fun j => φ (v j) := by
  simp [sy, map_sum]
theorem sy_mul_left_eq_mul_sy {R : Type} [CommRing R] {h : ℕ} (a : R) (u v : Ix h → R) : sy (fun j => a * u j) v = a * sy u v := by
  simp only [sy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem sy_mul_sub_mul_right {R : Type} [CommRing R] {h : ℕ} (a b : R) (u v w : Ix h → R) :
    sy u (fun j => a * v j - b * w j) = a * sy u v - b * sy u w := by
  simp only [sy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem exists_sy_eq_apply {R : Type} [CommRing R] {h : ℕ} (d : Ix h → R) (j : Ix h) : ∃ u, sy d u = d j := by
  classical
  rcases j with j | j
  · exact ⟨Pi.single (.inr j) 1, by simp [sy, Pi.single_apply]⟩
  · exact ⟨Pi.single (.inl j) (-1), by simp [sy, Pi.single_apply]⟩
theorem dd_one_eq_X_mul_map {R C K : Type} [CommRing R] [Field C] [NormedField K] [CharZero K] [Algebra Ab K] {h : ℕ} (c : C →+* R) (ψ : R →+* K) (a : Ix h → R) (j : Ix h) :
    dd (fun j => ψ (a j)) 1 j = X * PowerSeries.map ψ (PowerSeries.mk fun k => a j ^ (k + 1) * c ((k + 1).factorial : C)⁻¹) := by
  ext k
  rcases k with _ | k
  · simp only [dd, ex, map_sub, coeff_smul, coeff_rescale, coeff_exp]
    simp
  · have := map_inv₀ (ψ.comp c) ((k + 1).factorial : C)
    rw [map_natCast, RingHom.comp_apply] at this
    simp only [coeff_succ_X_mul, coeff_map, coeff_mk, map_mul, map_pow, this]
    simp [dd, ex, coeff_rescale, coeff_one]
theorem norm_coeff_mul_le_sum_range_three {D : Type} [NormedField D] (f g : D⟦X⟧) (δ : ℝ) (hδ : 0 ≤ δ) (hg : ∀ k, k ≤ 2 → ‖coeff k g‖ ≤ δ) (k : ℕ) (hk : k ≤ 2) :
    ‖coeff k (f * g)‖ ≤ (∑ t ∈ Finset.range 3, ‖coeff t f‖) * δ := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a f * coeff b g), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun t _ => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun t _ _ => mul_nonneg (norm_nonneg _) hδ))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hg _ (by omega)) (norm_nonneg _)
def constBoundedFamilyHom {I : Type} (C : Type) [NormedField C] (𝒰 : Ultrafilter I) : C →+* fnR C 𝒰 where
  toFun x := ⟨fun _ => x, fn_const 𝒰 x⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
theorem limitSecondOrderBound_holds : LimitSecondOrderBound := by
  intro h n I C D _ _ _ _ _ _ 𝒰 l α F B H hα hF hB
  by_cases h0 : ∀ j, l (α · j) = 0
  · exact ⟨0, fun v δ _ _ _ i j => by simp [h0]⟩
  obtain ⟨j0, hj0⟩ := not_forall.1 h0
  let a : Ix h → fnR C 𝒰 := fun j => ⟨(α · j), 1, Eventually.of_forall fun i => (norm_le_pi_norm _ j).trans (hα i)⟩
  let d : Ix h → (fnR C 𝒰)⟦X⟧ := fun j => PowerSeries.mk fun k => a j ^ (k + 1) * constBoundedFamilyHom C 𝒰 ((k + 1).factorial : C)⁻¹
  let G : Fin n → Ix h → Ix h → (fnR C 𝒰)⟦X⟧ := fun m j j' => PowerSeries.mk fun k => ⟨_, hF m j j' k⟩
  have hG1 : ∀ m j j', PowerSeries.map H.hom (G m j j') = seriesFamilyLimit l fun i => F i m j j' 1 := by
    intro m j j'
    ext k
    simp [G, seriesFamilyLimit, IsStandardPartMap.hom_apply]
  have hG2 : ∀ i m j j', PowerSeries.map (fnEv 𝒰 i) (G m j j') = F i m j j' 1 := by
    intro i m j j'
    ext k
    simp [G, fnEv_apply]
  have hd1 : dd (fun j => l (α · j)) 1 = fun j => X * PowerSeries.map H.hom (d j) := funext fun j => dd_one_eq_X_mul_map (constBoundedFamilyHom C 𝒰) H.hom a j
  have hd2 : ∀ i, dd (α i) 1 = fun j => X * PowerSeries.map (fnEv 𝒰 i) (d j) := fun i => funext fun j => dd_one_eq_X_mul_map (constBoundedFamilyHom C 𝒰) (fnEv 𝒰 i) a j
  have hd0 : coeff 0 (PowerSeries.map H.hom (d j0)) = l (α · j0) := by
    rw [coeff_map]
    simp only [d, coeff_mk]
    simp [a, IsStandardPartMap.hom_apply]
  set A := ∑ t ∈ Finset.range 3, ‖coeff t (PowerSeries.map H.hom (d j0))‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpos : 0 < ‖l (α · j0)‖ := norm_pos_iff.2 hj0
  refine ⟨|B| * A / ‖l (α · j0)‖, fun v δ hδ hv hs i j => ?_⟩
  choose lf hlf using H.sur
  let w : Ix h → (fnR C 𝒰)⟦X⟧ := fun j => PowerSeries.mk fun k => ⟨lf (coeff k (v j)), (hlf _).1⟩
  have hw : ∀ j, PowerSeries.map H.hom (w j) = v j := by
    intro j
    ext k
    simp [w, IsStandardPartMap.hom_apply, (hlf _).2]
  have he : PowerSeries.map H.hom (sy d w) = 0 := by
    rw [hd1, sy_mul_left_eq_mul_sy, mul_eq_zero] at hv
    rw [map_sy_apply]
    simp only [hw]
    exact hv.resolve_left X_ne_zero
  obtain ⟨u, hu⟩ := exists_sy_eq_apply d j0
  obtain ⟨z, hz⟩ : ∃ z : Ix h → (fnR C 𝒰)⟦X⟧, z = fun j => d j0 * w j - sy d w * u j := ⟨_, rfl⟩
  have hz0 : sy d z = 0 := by
    rw [hz, sy_mul_sub_mul_right, hu]
    ring
  have hz1 : ∀ j, PowerSeries.map H.hom (z j) = PowerSeries.map H.hom (d j0) * v j := by
    intro j
    simp only [hz, map_sub, map_mul, he, hw, zero_mul, sub_zero]
  have hb : ∀ m j (k : Fin 3), ‖H.hom (coeff k (sy (G m j) z))‖ ≤ A * δ := by
    intro m j k
    rw [← coeff_map, map_sy_apply]
    simp only [hz1, hG1]
    have := sy_mul_sub_mul_right (PowerSeries.map H.hom (d j0)) 0 (fun j' => seriesFamilyLimit l fun i => F i m j j' 1) v v
    simp only [zero_mul, sub_zero] at this
    rw [this]
    exact norm_coeff_mul_le_sum_range_three _ _ δ hδ (hs m j) k (by omega)
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (|B| + 1) := by positivity
  have hev : ∀ᶠ t in 𝒰, ∀ m j (k : Fin 3), ‖fnEv 𝒰 t (coeff k (sy (G m j) z))‖ ≤ A * δ + ε / (|B| + 1) := by
    simp only [eventually_all]
    intro m j k
    exact (H.nrm _ (coeff k (sy (G m j) z)).2).eventually_le_const ((hb m j k).trans_lt (by linarith))
  have hfin : ‖H.hom (a i * coeff 0 (z j) - a j * coeff 0 (z i))‖ ≤ B * (A * δ + ε / (|B| + 1)) := by
    refine H.le ((hB.and hev).mono fun t ht => ?_)
    refine ht.1 (fun j => PowerSeries.map (fnEv 𝒰 t) (z j)) _ (by positivity) ?_ (fun m j k hk => ?_) i j
    · rw [hd2, sy_mul_left_eq_mul_sy, ← map_sy_apply, hz0, map_zero, mul_zero]
    · have := ht.2 m j ⟨k, by omega⟩
      rw [← coeff_map, map_sy_apply] at this
      simpa only [hG2] using this
  have hc : ∀ j, H.hom (coeff 0 (z j)) = l (α · j0) * coeff 0 (v j) := by
    intro j
    rw [← coeff_map, hz1, ← hd0]
    simp only [coeff_zero_eq_constantCoeff, map_mul]
  have hx : H.hom (a i * coeff 0 (z j) - a j * coeff 0 (z i)) = (l (α · i) * coeff 0 (v j) - l (α · j) * coeff 0 (v i)) * l (α · j0) := by
    rw [map_sub, map_mul, map_mul, hc, hc]
    simp only [a, IsStandardPartMap.hom_apply]
    ring
  rw [hx, norm_mul] at hfin
  refine hfin.trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)).trans ?_)
  have : |B| * (ε / (|B| + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  linarith
end ProPGrothendieck.SeriesGrowthTranscendence
