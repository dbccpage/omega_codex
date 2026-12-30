import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.LeftShiftedSection
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.HolomorphicSections.ExponentLists

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeftTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

lemma dd_cast_pos : 0 < (dd 𝕜 : ℝ) := by
  have : 0 < dd 𝕜 := Module.finrank_pos
  exact_mod_cast this

lemma inv_norm_pow_eq_modulus_rpow {t : 𝕜} (ht : t ≠ 0) (c : ℕ) : (‖t‖ ^ c)⁻¹ = md t ^ (-((c : ℝ) / dd 𝕜)) := by
  have h0 : 0 < ‖t‖ := norm_pos_iff.mpr ht
  unfold md
  rw [← Real.rpow_natCast ‖t‖ (dd 𝕜), ← Real.rpow_mul h0.le, ← Real.rpow_natCast ‖t‖ c, ← Real.rpow_neg h0.le]
  congr 1
  field_simp [(dd_cast_pos (𝕜 := 𝕜)).ne']

lemma step3 (hr : r < n) (W : GL (Fin n) 𝕜 → ℂ) (c : ℕ) (B : ℕ → ℝ) (M : ℕ → ℕ)
    (hG : ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → HasGaugeBound c (fun N => B N * C ^ M N) fun x => W (x * g)) (Nt : ℕ) (t : Fin r → 𝕜) (ht : ∀ i, t i ≠ 0)
    (o : GL (Fin r) 𝕜) (ho : IsUnitaryGL o) (hb : HasEntriesBoundedBy 1 o) (q : Fin r → ℝ) :
    WeightedWhittakerNorm hr.le W (gm (of.symm (diagonal t)) * o) * ∏ i, md (t i) ^ q i ≤
      B (r * (2 * c + Nt)) * ∏ i, md (t i) ^ (q i - ((n : ℝ) - r) / 2 - (c : ℝ) / dd 𝕜 + 1 - 1) * ((1 + ‖t i‖) ^ Nt)⁻¹ := by
  rw [GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral.gm_diagonal t ht]
  set T : Fin r → 𝕜ˣ := fun i => Units.mk0 _ (ht i) with hT
  have hβ : ∀ i, 0 < md (t i) := fun i => md_pos (ht i)
  have hdet : md (dg T * o).val.det = ∏ i, md (t i) := by
    rw [Units.val_mul, det_mul, modulus_map_mul, modulus_det_of_unitary o ho, mul_one, GeneralLinearForms.Proofs₂.CellParametrisation.det_diagonalUnits, modulus_prod₄]; rfl
  have w := norm_whittaker_upperLeft_diagonal_le hr W c B M hG Nt T o hb
  unfold WeightedWhittakerNorm
  rw [map_mul, hdet, ← Real.finset_prod_rpow _ _ (fun a _ => (hβ a).le)]
  have hp1 : 0 ≤ ∏ i, md (t i) ^ (-((n : ℝ) - r) / 2) := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hβ i).le _
  have hp2 : 0 ≤ ∏ i, md (t i) ^ q i := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hβ i).le _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w hp1) hp2).trans (le_of_eq ?_)
  rw [mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : (T i).val = t i := rfl
  rw [e, inv_norm_pow_eq_modulus_rpow (ht i) c]
  have : md (t i) ^ (q i - ((n : ℝ) - r) / 2 - (c : ℝ) / dd 𝕜 + 1 - 1) = md (t i) ^ (-((c : ℝ) / dd 𝕜)) * (md (t i) ^ (-((n : ℝ) - r) / 2) * md (t i) ^ q i) := by
    rw [← Real.rpow_add (hβ i), ← Real.rpow_add (hβ i)]; congr 1; ring
  rw [this]; ring

lemma xr_shift_apply (X : List CharacterEntry) (z : Fin r → ℂ) (a : Fin r) : xr r (auxiliaryItem₄ X z) a = ((xr r X a).1, (xr r X a).2 + z (Fin.rev a)) := by
  have := (GeneralLinearForms.Proofs₂.JacquetExponentLists.main r X z z 0 0).2.1 (Fin.rev a)
  have e : (Fin.rev a).val = r - 1 - a.val := by rw [Fin.val_rev]; omega
  unfold xr
  rw [← e]; exact this

lemma length_shl_and_pairwise_re_lt (X : List CharacterEntry) (hX : X.length = r) (z : Fin r → ℂ) (h : ∀ i j : Fin r, i < j → (X.getD j 0).2.re + (z j).re < (X.getD i 0).2.re + (z i).re) :
    (auxiliaryItem₄ X z).length = r ∧ (auxiliaryItem₄ X z).Pairwise (fun x y => y.2.re < x.2.re) := by
  unfold auxiliaryItem₄
  refine ⟨List.length_ofFn, List.pairwise_ofFn.mpr fun i j hij => ?_⟩
  simpa using h i j hij

lemma gap (X : List CharacterEntry) (hX : X.length = r) (hp : X.Pairwise (fun x y => y.2.re < x.2.re)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j : Fin r, i < j → (X.getD j 0).2.re + ε ≤ (X.getD i 0).2.re := by
  have hd : ∀ i j : Fin r, i < j → 0 < (X.getD i 0).2.re - (X.getD j 0).2.re := by
    intro i j hij
    have hi : i.val < X.length := by rw [hX]; exact i.isLt
    have hj : j.val < X.length := by rw [hX]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    have := List.pairwise_iff_getElem.mp hp i.val j.val hi hj hij
    linarith
  have gen : ∀ (s : Finset (Fin r × Fin r)) (δ : Fin r × Fin r → ℝ), (∀ p ∈ s, 0 < δ p) → ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ s, ε ≤ δ p := by
    intro s δ
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, by simp⟩
    | insert a s ha ih =>
      intro h
      obtain ⟨ε, h0, h1⟩ := ih fun p hp => h p (Finset.mem_insert_of_mem hp)
      refine ⟨min ε (δ a), lt_min h0 (h a (Finset.mem_insert_self _ _)), fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h1 p hp)
  obtain ⟨ε, h0, h1⟩ := gen (Finset.univ.filter fun p => p.1 < p.2) (fun p => (X.getD p.1 0).2.re - (X.getD p.2 0).2.re) (fun p hp => hd _ _ (Finset.mem_filter.mp hp).2)
  refine ⟨ε, h0, fun i j hij => ?_⟩
  have := h1 (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  simp only at this
  linarith

end GeneralLinearForms.Proofs₂.LeftTriangularIntegral
