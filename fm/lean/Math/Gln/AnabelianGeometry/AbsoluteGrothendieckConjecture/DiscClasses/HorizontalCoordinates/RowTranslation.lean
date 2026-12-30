import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.Translations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.FormalModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.LeafBounds

namespace AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f n q : ℕ}

structure isLeafDataTransport (L L' : LeafModule₂ p CC m h R f) (U U' : Fin f → Fin R → PS m CC) (σ : LeafSeriesFractionField m CC → LeafSeriesFractionField m CC) : Prop where
  w : L'.w = L.w
  T : ∀ i j, σ (ik (L.T i j)) = ik (L'.T i j)
  d : ∀ i, σ (L.dK i) = L'.dK i
  ρ : ∀ k i, σ (ik (L.ρ k i)) = ik (L'.ρ k i)
  U : ∀ k i, σ (ik (U k i)) = ik (U' k i)

variable {L L' : LeafModule₂ p CC m h R f} {r : Fin (m + 1) → ℝ} {hh : Fin R → PS m CC} {U U' : Fin f → Fin R → PS m CC}

theorem leafNormalization_add (ψ φ : Fin R → LeafSeriesFractionField m CC) : nr L hh (ψ + φ) = nr L hh ψ + nr L hh φ := by
  funext j
  simp only [nr, mn, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem nr_smul (c : LeafSeriesFractionField m CC) (ψ : Fin R → LeafSeriesFractionField m CC) : nr L hh (c • ψ) = c • nr L hh ψ := by
  funext j
  simp only [nr, mn_smul₂, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem nr_W0' (hd : ∑ i, ik (hh i) * L.dK i = sK m CC) (ψ : Fin R → LeafSeriesFractionField m CC) : ψ - nr L hh ψ ∈ L.W0 := by
  refine (mem_leafCoboundaries_iff L _).2 ⟨(sK m CC)⁻¹ * ∑ i, ik (hh i) * ψ i, ?_⟩
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nr, mn]
  have e : ∑ i, ik (hh i) * (ψ j * L.dK i - ψ i * L.dK j) =
      ψ j * sK m CC - (∑ i, ik (hh i) * ψ i) * L.dK j := by
    rw [← hd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  linear_combination (ψ j) * inv_mul_cancel₀ (sK_ne (m := m) (CC := CC))

theorem pj_sub (x y : Fin R → LeafSeriesFractionField m CC) : pj L U (x - y) = pj L U x - pj L U y := by
  funext j
  simp only [pj, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem in_pj_sub_one {x : Fin R → LeafSeriesFractionField m CC} {a : ℤ} (hx : ∀ j, memZPowMulSeries (x j) a) (j : Fin R) :
    memZPowMulSeries (pj L U x j) (a - 1) :=
  memZPowMulSeries_sub (memZPowMulSeries_of_le (hx j) (by omega)) (memZPowMulSeries_mul memZPowMulSeries_inv (memZPowMulSeries_sum (a := a) _ _ fun k _ =>
    memZPowMulSeries_mul (memZPowMulSeries_sum (a := a) _ _ fun i _ => memZPowMulSeries_mul (hx i) (In_ik_zero _) (by omega)) (In_ik_zero _) (by omega))
    (by omega))

theorem Ord_co {A : ℕ} {co : (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] (Fin n → LeafSeriesFractionField m CC)} {u : Fin n → Fin R → LeafSeriesFractionField m CC}
    (hC : isHorizontalCoordinates L A co u) (hE : ∀ j, pj L U (Pi.single j 1) ∈ L.W1) {z : Fin R → LeafSeriesFractionField m CC} {a : ℤ} {i : ℕ}
    (hz : ∀ j, Ord (z j) a i) (k : Fin n) : Ord (co (pj L U z) k) (a - 1 - A) i := by
  rw [pj_eq_sum_smul_single, map_sum, Finset.sum_apply]
  refine ord_finset_sum _ _ fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  refine Ord_In ((hC.rep _ (hE j) (0 - 1) (in_pj_sub_one fun l => ?_)).2 k) (hz j) (by omega)
  exact ⟨Pi.single (M := fun _ => PS m CC) j 1 l, by by_cases hl : l = j <;> simp [hl]⟩

variable [IsUltrametricDist CC] [CharZero CC] (H : StD L r hh U)
include H

theorem memLocalization_dK (i : Fin R) : MemLocalizationAwayS L.β r (L.dK i) := OS_ik_of_mem_Hl (H.hold i)

theorem memLocalization_minor {x : Fin R → LeafSeriesFractionField m CC} (hx : ∀ j, MemLocalizationAwayS L.β r (x j)) (i j : Fin R) : MemLocalizationAwayS L.β r (mn L x i j) :=
  (localizationAwaySSubring H.rg).sub_mem ((localizationAwaySSubring H.rg).mul_mem (hx i) (memLocalization_dK H j)) ((localizationAwaySSubring H.rg).mul_mem (hx j) (memLocalization_dK H i))

theorem memLocalization_nr_of_bounded {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ∃ K, L.Bd r ψ K) (j : Fin R) : MemLocalizationAwayS L.β r (nr L hh ψ j) := by
  obtain ⟨C, -, -, hC⟩ := exists_leaf_bound_constant H
  obtain ⟨K, hK⟩ := hψ
  exact ⟨_, ((hC ψ K).1 hK).2 j⟩

theorem exists_bound_nabla {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ∃ K, L.Bd r ψ K) : ∃ K, L.Bd r (L.na ψ) K := by
  obtain ⟨C, -, -, hC⟩ := exists_leaf_bound_constant H
  obtain ⟨K, hK⟩ := hψ
  exact ⟨_, ((hC ψ K).1 hK).1⟩

theorem memLocalization_pj {x : Fin R → LeafSeriesFractionField m CC} (hx : ∀ j, MemLocalizationAwayS L.β r (x j)) (j : Fin R) : MemLocalizationAwayS L.β r (pj L U x j) := by
  obtain ⟨C, -, -, hC⟩ := exists_leaf_bound_constant H
  obtain ⟨K, -, hK⟩ := exists_uniform_localizedNormLe H.rg x hx
  exact ⟨_, ((hC x K).2 hK).2 j⟩

theorem memLocalization_nabla {x : Fin R → LeafSeriesFractionField m CC} (hx : ∀ j, MemLocalizationAwayS L.β r (x j)) (j : Fin R) : MemLocalizationAwayS L.β r (L.na x j) :=
  (localizationAwaySSubring H.rg).mul_mem (OS_sK_inv H.rg) ((localizationAwaySSubring H.rg).sub_mem (memLocalization_euler H.rg _ H.w0 (hx j))
    ((localizationAwaySSubring H.rg).sum_mem fun l _ => (localizationAwaySSubring H.rg).mul_mem (hx l) (OS_ik_of_mem_Hl (H.holT l j))))

variable {χ : Fin q → AddChar (Fin h → ℤ_[p]) CC} {τ : Fin q → LeafSeriesFractionField m CC → LeafSeriesFractionField m CC} (hT : Tau L.β r χ τ) {t : Fin q}
  (hR : isLeafDataTransport L L' U U' (τ t)) {x : Fin R → LeafSeriesFractionField m CC} (hx : ∀ j, MemLocalizationAwayS L.β r (x j))
include hT hR hx

theorem translate_minor (i j : Fin R) : τ t (mn L x i j) = mn L' (fun l => τ t (x l)) i j := by
  simp only [mn]
  rw [seriesTranslation_sub H.rg hT t ((localizationAwaySSubring H.rg).mul_mem (hx i) (memLocalization_dK H j)) ((localizationAwaySSubring H.rg).mul_mem (hx j) (memLocalization_dK H i)),
    hT.mul t _ _ (hx i) (memLocalization_dK H j), hT.mul t _ _ (hx j) (memLocalization_dK H i), hR.d, hR.d]

theorem translate_sum_mul_relation (k : Fin f) : τ t (∑ i, x i * ik (L.ρ k i)) = ∑ i, τ t (x i) * ik (L'.ρ k i) := by
  rw [seriesTranslation_sum H.rg hT t _ _ fun i _ => (localizationAwaySSubring H.rg).mul_mem (hx i) (OS_ik_of_mem_Hl (H.holρ k i))]
  exact Finset.sum_congr rfl fun i _ => by rw [hT.mul t _ _ (hx i) (OS_ik_of_mem_Hl (H.holρ k i)), hR.ρ]

theorem translate_mem_W1 (h1 : x ∈ L.W1) : (fun l => τ t (x l)) ∈ L'.W1 := (mem_W1 L' _).2 fun k => by
  rw [← translate_sum_mul_relation H hT hR hx, (mem_W1 L x).1 h1 k, seriesTranslation_zero H.rg hT]

theorem translate_mem_W0 (h0 : x ∈ L.W0) : (fun l => τ t (x l)) ∈ L'.W0 := by
  have e := sub_normalization_eq_smul H x
  have e0 : nr L hh x = 0 := by funext j; simp [nr, (mem_coboundaries_iff_minors_eq_zero H x).1 h0]
  rw [e0, sub_zero] at e
  have hc : MemLocalizationAwayS L.β r ((sK m CC)⁻¹ * ∑ i, ik (hh i) * x i) := (localizationAwaySSubring H.rg).mul_mem (OS_sK_inv H.rg)
    ((localizationAwaySSubring H.rg).sum_mem fun l _ => (localizationAwaySSubring H.rg).mul_mem (OS_ik_of_mem_Hl (H.coeffHolomorphic l)) (hx l))
  refine (mem_leafCoboundaries_iff L' _).2 ⟨τ t ((sK m CC)⁻¹ * ∑ i, ik (hh i) * x i), funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, ← hR.d, ← hT.mul t _ _ hc (memLocalization_dK H j)]
  exact congrArg (τ t) (congrFun e j).symm

theorem translate_nabla : (fun l => τ t (L.na x l)) = L'.na fun l => τ t (x l) := by
  funext j
  have S := fun l => (localizationAwaySSubring H.rg).mul_mem (hx l) (OS_ik_of_mem_Hl (H.holT l j))
  have S1 := (localizationAwaySSubring H.rg).sum_mem (t := Finset.univ) fun l _ => S l
  have S2 := memLocalization_euler H.rg _ H.w0 (hx j)
  simp only [LeafModule₂.na, LeafModule₂.LeafThetaConnection, Pi.smul_apply, smul_eq_mul]
  rw [hT.mul t _ _ (OS_sK_inv H.rg) ((localizationAwaySSubring H.rg).sub_mem S2 S1), seriesTranslation_inv_s H.rg hT, seriesTranslation_sub H.rg hT t S2 S1,
    hT.der t _ _ (hx j), seriesTranslation_sum H.rg hT t _ _ fun l _ => S l, hR.w]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by rw [hT.mul t _ _ (hx l) (OS_ik_of_mem_Hl (H.holT l j)), hR.T]

theorem translate_pj : (fun l => τ t (pj L U x l)) = pj L' U' fun l => τ t (x l) := by
  funext j
  have S0 : ∀ k, MemLocalizationAwayS L.β r (∑ i, x i * ik (L.ρ k i)) := fun k =>
    (localizationAwaySSubring H.rg).sum_mem fun i _ => (localizationAwaySSubring H.rg).mul_mem (hx i) (OS_ik_of_mem_Hl (H.holρ k i))
  have S := fun k => (localizationAwaySSubring H.rg).mul_mem (S0 k) (OS_ik_of_mem_Hl (H.holU k j))
  have S1 := (localizationAwaySSubring H.rg).sum_mem (t := Finset.univ) fun l _ => S l
  simp only [pj]
  rw [seriesTranslation_sub H.rg hT t (hx j) ((localizationAwaySSubring H.rg).mul_mem (OS_sK_inv H.rg) S1), hT.mul t _ _ (OS_sK_inv H.rg) S1,
    seriesTranslation_inv_s H.rg hT, seriesTranslation_sum H.rg hT t _ _ fun l _ => S l]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by
    rw [hT.mul t _ _ (S0 k) (OS_ik_of_mem_Hl (H.holU k j)), hR.U, translate_sum_mul_relation H hT hR hx]

end
end AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
