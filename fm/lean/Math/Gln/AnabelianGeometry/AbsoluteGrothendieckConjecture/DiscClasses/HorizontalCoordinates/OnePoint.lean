import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.RowTranslation

namespace AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f n q : ℕ}
  {L L' : LeafModule₂ p CC m h R f} {r : Fin (m + 1) → ℝ} {hh : Fin R → PS m CC} {U U' : Fin f → Fin R → PS m CC}
  [IsUltrametricDist CC] [CharZero CC] (H : StD L r hh U)
  {χ : Fin q → AddChar (Fin h → ℤ_[p]) CC} {τ : Fin q → LeafSeriesFractionField m CC → LeafSeriesFractionField m CC} (hT : Tau L.β r χ τ) {t : Fin q}
  (hR : isLeafDataTransport L L' U U' (τ t)) {A : ℕ} {co : (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] (Fin n → LeafSeriesFractionField m CC)}
  {u : Fin n → Fin R → LeafSeriesFractionField m CC} (hC : isHorizontalCoordinates L' A co u)
include H

theorem nr_W1 {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ψ ∈ L.W1) : nr L hh ψ ∈ L.W1 := by
  simpa using L.W1.sub_mem hψ (leaf_coboundaries_le_cocycles H (nr_W0 H ψ))

theorem minor_nr_eq_minor (ψ : Fin R → LeafSeriesFractionField m CC) (i j : Fin R) : mn L (nr L hh ψ) i j = mn L ψ i j := by
  have := (mem_coboundaries_iff_minors_eq_zero H _).1 (nr_W0 H ψ) i j
  simp only [mn, Pi.sub_apply] at this ⊢
  linear_combination -this

theorem memLocalization_single_one (j l : Fin R) : MemLocalizationAwayS L.β r ((Pi.single j 1 : Fin R → LeafSeriesFractionField m CC) l) := by
  by_cases hl : l = j
  · rw [hl, Pi.single_eq_same]; exact (localizationAwaySSubring H.rg).one_mem
  · rw [Pi.single_eq_of_ne hl]; exact (localizationAwaySSubring H.rg).zero_mem

include hT

theorem translation_normalization_add {ψ φ : Fin R → LeafSeriesFractionField m CC} (hψ : IsCocycleWithLocalizedMinors L r ψ) (hφ : IsCocycleWithLocalizedMinors L r φ) :
    (fun j => τ t (nr L hh (ψ + φ) j)) = (fun j => τ t (nr L hh ψ j)) + fun j => τ t (nr L hh φ j) := by
  funext j
  rw [leafNormalization_add, Pi.add_apply, hT.add t _ _ (memLocalization_nr_of_bounded H hψ.2 j) (memLocalization_nr_of_bounded H hφ.2 j), Pi.add_apply]

theorem translation_normalization_smul {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : IsCocycleWithLocalizedMinors L r ψ) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) :
    (fun j => τ t (nr L hh ((ik g : LeafSeriesFractionField m CC) • ψ) j)) = (ik g : LeafSeriesFractionField m CC) • fun j => τ t (nr L hh ψ j) := by
  funext j
  rw [nr_smul, Pi.smul_apply, smul_eq_mul, hT.mul t _ _ (OS_ik_of_Le H.rg hg) (memLocalization_nr_of_bounded H hψ.2 j),
    tau_Le H.rg hT t hg, Pi.smul_apply, smul_eq_mul]

include hR

theorem projection_single_mem_cocycles (j : Fin R) : pj L' U' (Pi.single j 1) ∈ L'.W1 := by
  have := translate_mem_W1 H hT hR (memLocalization_pj H (memLocalization_single_one H j)) (pj_mem_W1 H _)
  rw [translate_pj H hT hR (memLocalization_single_one H j)] at this
  convert this using 2
  funext l
  by_cases hl : l = j <;> simp [hl, seriesTranslation_one H.rg hT, seriesTranslation_zero H.rg hT]

include hC

theorem coord_translation_eq_of_sub_mem_coboundaries {x y : Fin R → LeafSeriesFractionField m CC} (hx : ∀ j, MemLocalizationAwayS L.β r (x j)) (hy : ∀ j, MemLocalizationAwayS L.β r (y j))
    (hxy : x - y ∈ L.W0) : co (fun j => τ t (x j)) = co fun j => τ t (y j) := by
  have := Co_W0 hC (translate_mem_W0 H hT hR (x := x - y) (fun j => (localizationAwaySSubring H.rg).sub_mem (hx j) (hy j)) hxy)
  rw [← sub_eq_zero, ← map_sub, ← this]
  congr 1
  funext j
  exact (seriesTranslation_sub H.rg hT t (hx j) (hy j)).symm

theorem coord_translate_nr_nabla (hL : leafCompatibility L') {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : IsCocycleWithLocalizedMinors L r ψ) (k : Fin n) :
    co (fun j => τ t (nr L hh (L.na ψ) j)) k = (sK m CC)⁻¹ * EulerDerivationFractionField L.w (co (fun j => τ t (nr L hh ψ j)) k) := by
  have hx := memLocalization_nr_of_bounded H hψ.2
  have h0 : nr L hh (L.na ψ) - L.na (nr L hh ψ) ∈ L.W0 := by
    have := L.W0.sub_mem (nabla_mem_of_theta_stable L _ (growthVectors_mem_coboundaries H) (nr_W0 H ψ)) (nr_W0 H (L.na ψ))
    rw [nabla_row_sub] at this
    convert this using 1
    abel
  obtain ⟨a, ha⟩ := tau_In H.rg hT t _ hx
  rw [coord_translation_eq_of_sub_mem_coboundaries H hT hR hC (memLocalization_nr_of_bounded H (exists_bound_nabla H hψ.2)) (memLocalization_nabla H hx) h0, translate_nabla H hT hR hx,
    co_na_eq_sK_inv_mul_EK hC hL (translate_mem_W1 H hT hR hx (nr_W1 H hψ.1)) ha, hR.w]

theorem ord_coord_of_ord_minors {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : IsCocycleWithLocalizedMinors L r ψ) {a : ℤ} {i : ℕ}
    (ho : ∀ j l, Ord (τ t (mn L ψ j l)) a i) (k : Fin n) :
    Ord (co (fun j => τ t (nr L hh ψ j)) k) (a - (2 + A : ℕ)) i := by
  have hx := memLocalization_nr_of_bounded H hψ.2
  have hm := (exists_leafBound_iff_minors_memLocalizationAwayS H.rg ψ).1 hψ.2
  rw [← pj_eq_self_of_mem_W1 (U := U') _ (translate_mem_W1 H hT hR hx (nr_W1 H hψ.1))]
  refine ord_of_le_exponent (Ord_co hC (projection_single_mem_cocycles H hT hR) (a := a - 1) (fun j => ?_) k) (by push_cast; omega)
  have S := fun l => (localizationAwaySSubring H.rg).mul_mem (OS_ik_of_mem_Hl (H.coeffHolomorphic l)) (hm j l)
  rw [nr, hT.mul t _ _ (OS_sK_inv H.rg) ((localizationAwaySSubring H.rg).sum_mem fun l _ => S l), seriesTranslation_inv_s H.rg hT,
    seriesTranslation_sum H.rg hT t _ _ (fun l _ => S l), mul_comm]
  refine Ord_In memZPowMulSeries_inv (ord_finset_sum (a := a) _ _ fun l _ => ?_) (by omega)
  obtain ⟨g, hg⟩ := exists_translate_ik_eq_of_holomorphic H.rg hT t (H.coeffHolomorphic l)
  rw [hT.mul t _ _ (OS_ik_of_mem_Hl (H.coeffHolomorphic l)) (hm j l), hg]
  exact Ord_ik_mul _ (ho j l)

theorem ord_minors_of_ord_coord {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : IsCocycleWithLocalizedMinors L r ψ) {a : ℤ} {i : ℕ}
    (ho : ∀ k, Ord (co (fun j => τ t (nr L hh ψ j)) k) a i) (j l : Fin R) :
    Ord (τ t (mn L ψ j l)) (a - (2 + A : ℕ)) i := by
  have hx := memLocalization_nr_of_bounded H hψ.2
  obtain ⟨b, hb⟩ := tau_In H.rg hT t _ hx
  rw [← minor_nr_eq_minor H, translate_minor H hT hR hx, mn_eq_sum_co_mul_mn hC (translate_mem_W1 H hT hR hx (nr_W1 H hψ.1)) hb]
  exact ord_finset_sum _ _ fun k _ => Ord_In (hC.mn k j l) (ho k) (by push_cast; omega)

theorem exists_cocycle_coord_eq_single (k : Fin n) : ∃ g : Fin R → PS m CC, (fun j => sK m CC ^ (-1 - A : ℤ) * ik (g j)) ∈ L'.W1 ∧
    co (fun j => sK m CC ^ (-1 - A : ℤ) * ik (g j)) = Pi.single k 1 := by
  choose h' hh' using fun i => exists_translate_ik_eq_of_holomorphic H.rg hT t (H.coeffHolomorphic i)
  have hd : ∑ i, ik (h' i) * L'.dK i = sK m CC := by
    rw [← tau_s H.rg hT t, ← sum_ik_mul_dK_eq_sK H, seriesTranslation_sum H.rg hT t _ _ fun i _ =>
      (localizationAwaySSubring H.rg).mul_mem (OS_ik_of_mem_Hl (H.coeffHolomorphic i)) (memLocalization_dK H i)]
    exact Finset.sum_congr rfl fun i _ => by rw [hT.mul t _ _ (OS_ik_of_mem_Hl (H.coeffHolomorphic i)) (memLocalization_dK H i), hh', hR.d]
  have h0 := nr_W0' hd (u k)
  have hI : ∀ j, memZPowMulSeries (nr L' h' (u k) j) (-1 - A) := fun j => memZPowMulSeries_mul memZPowMulSeries_inv
    (memZPowMulSeries_sum (a := -A) _ _ fun i _ => memZPowMulSeries_mul (In_ik_zero _) (hC.mn k j i) (by omega)) (by omega)
  choose g hg using hI
  have e : (fun j => sK m CC ^ (-1 - A : ℤ) * ik (g j)) = nr L' h' (u k) := funext fun j => (hg j).symm
  have hd1 : L'.dK ∈ L'.W1 := by
    have := translate_mem_W1 H hT hR (memLocalization_dK H) (dK_mem_W1₂ H)
    simpa only [hR.d] using this
  refine ⟨g, ?_, ?_⟩ <;> rw [e]
  · simpa using L'.W1.sub_mem (hC.w1 k) ((Submodule.span_singleton_le_iff_mem _ _).2 hd1 h0)
  · have := Co_W0 hC h0
    rw [map_sub, sub_eq_zero, hC.e] at this
    exact this.symm

theorem pt_dense {y g : Fin R → PS m CC} (hy : ∀ j, y j ∈ HolomorphicFunctions L.β r) {N : ℤ} {i : ℕ}
    (hg : (fun j => sK m CC ^ (-1 - A : ℤ) * ik (g j)) ∈ L'.W1)
    (ho : ∀ j, Ord (τ t (ik (y j)) - ik (g j)) (N + 2 + 2 * A) i) (k : Fin n) :
    Ord (co (fun j => τ t (nr L hh (pj L U fun l => sK m CC ^ (-1 - A : ℤ) * ik (y l)) j)) k -
      co (fun j => sK m CC ^ (-1 - A : ℤ) * ik (g j)) k) N i := by
  have hc : ∀ l, MemLocalizationAwayS L.β r (sK m CC ^ (-1 - A : ℤ) * ik (y l)) := fun l =>
    (localizationAwaySSubring H.rg).mul_mem (OS_sK_zpow H.rg _) (OS_ik_of_mem_Hl (hy l))
  have hp := memLocalization_pj H hc
  rw [← coord_translation_eq_of_sub_mem_coboundaries H hT hR hC hp (memLocalization_nr_of_bounded H ((exists_leafBound_iff_minors_memLocalizationAwayS H.rg _).2 (memLocalization_minor H hp))) (nr_W0 H _),
    translate_pj H hT hR hc, ← pj_eq_self_of_mem_W1 (U := U') _ hg, ← Pi.sub_apply, ← map_sub, ← pj_sub]
  refine ord_of_le_exponent (Ord_co hC (projection_single_mem_cocycles H hT hR) (a := -1 - A + (N + 2 + 2 * A)) (fun j => ?_) k) (by omega)
  rw [Pi.sub_apply, hT.mul t _ _ (OS_sK_zpow H.rg _) (OS_ik_of_mem_Hl (hy j)), tau_zpow H.rg hT, ← mul_sub]
  exact ord_zpow_mul _ (ho j)

end
end AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
