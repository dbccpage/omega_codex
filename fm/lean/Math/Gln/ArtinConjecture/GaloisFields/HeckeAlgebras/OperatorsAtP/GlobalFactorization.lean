import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.LocalFactorization
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.UniformiserCommutation
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelConjugateDecomposition
open ArtinGalois.Fam ArtinGaloisProofs.UOperatorCommutation ArtinGaloisProofs.LevelSubgroupCompactOpen
open NumberField IsDedekindDomain
section glob
variable {B : Base} {D : Datum B}

lemma P_not_Rn {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h1 : D.LiesAbovePlaceSet₂ D.P w) (h2 : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : False := by
  obtain ⟨v, hv, hov⟩ := h1
  obtain ⟨v', hv', hov'⟩ := h2
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hov'] at hv
  unfold Datum.AuxiliaryPlaceSet₂ at hv'
  split_ifs at hv' with hn
  · exact hv'
  · obtain ⟨i, rfl⟩ := hv'
    exact D.qS i n (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv)

lemma mem_levelSubgroup_of {n cc : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) {u y : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc)
    (hy : ∀ w', w' ≠ w → atW D w' y = atW D w' u) (hJ : atW D w y ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) : y ∈ LevelSubgroup D n cc := by
  have e := (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc).1
  have hu' : u ∈ LevelSubgroupConditions D n cc := by rw [← e]; exact hu
  show y ∈ (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))
  rw [e]
  intro w'
  by_cases h : w' = w
  · subst h
    refine ⟨fun h1 => (ArtinGaloisProofs.LocalLevelHeckeOperator.not_in_P_of_isPlaceOutsideP D h1 hw).elim, fun _ => hJ, fun h2 => (P_not_Rn hw h2).elim,
      fun h3 => (h3 ?_).elim⟩
    exact ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => Or.inl (Or.inr hv)) hw
  · rw [hy w' h]; exact hu' w'

lemma localComponent_mem_parahoric_of_mem_levelSubgroup {n cc : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc) :
    atW D w u ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by
  have e := (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc).1
  have hu' : u ∈ LevelSubgroupConditions D n cc := by rw [← e]; exact hu
  exact (hu' w).2.1 hw

def CentralDiagonalElement (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : π ≠ 0) : GL (Fin D.N) (w.adicCompletion D.K) :=
  ⟨Matrix.diagonal (zd w π), Matrix.diagonal fun j => (zd w π j)⁻¹,
    by rw [Matrix.diagonal_mul_diagonal]; simp [zd_ne hπ],
    by rw [Matrix.diagonal_mul_diagonal]; simp [zd_ne hπ]⟩

lemma loc_mul {w : RamanujanSelberg.Pl D.K} {a b : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)} {x y : FiniteAdelicGL₁₁ D}
    (hx : IsLocAt D w a x) (hy : IsLocAt D w b y) : IsLocAt D w (a * b) (x * y) :=
  ⟨by rw [map_mul, Units.val_mul, hx.1, hy.1], fun w' h => by rw [map_mul, hx.2 w' h, hy.2 w' h, mul_one]⟩

theorem exists_level_factorization {n cc : ℕ} (hcc : 1 ≤ cc) {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) {π : w.adicCompletion D.K}
    (hπ : IsUnif π) {t : FiniteAdelicGL₁₁ D} (ht : IsLocAt D w (Matrix.diagonal (zd w π)) t) :
    ∀ u ∈ LevelSubgroup D n cc, ∃ q ∈ LevelSubgroup D n cc, t * q * t⁻¹ ∈ LevelSubgroup D n cc ∧ t⁻¹ * (q⁻¹ * u) * t ∈ LevelSubgroup D n cc := by
  intro u hu
  have hπ0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have hX := localComponent_mem_parahoric_of_mem_levelSubgroup hw hu
  obtain ⟨Q, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7⟩ := dec_exists hcc (atW D w u) hX
  have hq := isLocAt_eG w Q
  have hqw : atW D w (eG w Q) = Q := localComponent_eq_of_isLocAt hq Q rfl
  have htw : (atW D w t).val = Matrix.diagonal (zd w π) := ht.1
  have htinv : ((atW D w t)⁻¹).val = Matrix.diagonal fun i => (zd w π i)⁻¹ :=
    ArtinGaloisProofs.DoubleCosetSumOperator.inv_val_diag _ _ htw (zd_ne hπ0)
  have h1 : (1 : FiniteAdelicGL₁₁ D) ∈ LevelSubgroup D n cc := (LevelSubgroup D n cc).one_mem
  refine ⟨eG w Q, ?_, ?_, ?_⟩
  · refine mem_levelSubgroup_of hw h1 (fun w' h => by rw [hq.2 w' h, map_one]) ?_
    rw [hqw]
    exact ⟨⟨hQ1, hQ2⟩, fun i j h => by rw [hQ3 i j h]; simp⟩
  · refine mem_levelSubgroup_of hw h1 (fun w' h => by rw [map_mul, map_mul, map_inv, hq.2 w' h, ht.2 w' h]; simp) ?_
    rw [map_mul, map_mul, map_inv, hqw]
    have e : atW D w t * Q * (atW D w t)⁻¹ = ((atW D w t)⁻¹)⁻¹ * Q * (atW D w t)⁻¹ := by rw [inv_inv]
    rw [e]
    refine diagonal_conj_mem_parahoric _ Q (fun i => (zd w π i)⁻¹) (fun i => inv_ne_zero (zd_ne hπ0 i)) htinv cc
      (fun i j => r3 hπ i j _ (hQ1 i j) (hQ3 i j)) (fun i j => r3 hπ i j _ (hQ2 i j) (hQ4 i j))
      (fun i j hb => by rw [hQ3 i j hb]; simp)
  · refine mem_levelSubgroup_of hw hu (fun w' h => by rw [map_mul, map_mul, map_mul, map_inv, map_inv, hq.2 w' h, ht.2 w' h]; simp) ?_
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hqw]
    refine diagonal_conj_mem_parahoric (atW D w t) (Q⁻¹ * atW D w u) (zd w π) (zd_ne hπ0) htw cc
      (fun i j => r1 hπ i j _ (by rw [Units.val_mul]; exact int_mul hQ2 hX.1.1 i j) (hQ5 i j))
      (fun i j => r1 hπ i j _ (by rw [mul_inv_rev, inv_inv, Units.val_mul]; exact int_mul hX.1.2 hQ1 i j) (hQ6 i j))
      (fun i j hb => r2 hπ i j _ cc hb (by rw [hQ7 i j hb]; exact hX.2 i j hb))

end glob
end ArtinGaloisProofs.LevelConjugateDecomposition
