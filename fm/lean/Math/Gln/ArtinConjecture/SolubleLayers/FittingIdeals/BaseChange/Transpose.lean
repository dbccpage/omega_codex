import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MatrixHypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData

noncomputable section
namespace ArtinSoluble.R.Matrices
open Charts Matrix Setting Setting.Layer

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} {𝔬 B : Type} [CommRing 𝔬] [CommRing B] {S₀ : Set (Place p)}
  {e : Iwasawa X.Λ (D.T S₀) →+* 𝔬} (M : Matrices X S₀ e) {L : D.Layer} {Q : Finset D.Probe}

theorem block_transpose_inv (hL : L.Safe) (hQ : L.Splits Q) (t) (j : 𝔬 →+* B) (η : L.Gal → B) :
    L.block Q ((M.G t L)ᵀ.map j) η = (L.block Q ((M.G t L).map j) fun g => η g⁻¹)ᵀ := by
  ext q q'
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g => ?_
  have := M.G2_inv t L Q hL hQ q' q'.2 q q.2 g⁻¹ g 1
  simp only [inv_mul_cancel, mul_one] at this
  simp [this]

theorem block_top_transpose_neg (hQ : (⊤ : D.Layer).Splits Q) (t η q q') :
    (⊤ : D.Layer).block Q (M.G t ⊤)ᵀ η q q' = -(⊤ : D.Layer).block Q (M.G t ⊤) η q q' := by
  have hc (g : (⊤ : D.Layer).Gal) : (⊤ : D.Layer).cGal g = g := by
    obtain ⟨g, rfl⟩ := toGal_surjective _ g
    rw [cGal_toGal, toGal_eq]
    exact D.mem_Kω.2 ⟨((D.cK g)⁻¹ * g).2, by simp⟩
  simp only [block, of_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := M.G2_skew t ⊤ Q safe_top hQ (q, 1) (q', g)
  simp only [hc, submatrix_apply] at this
  simp [this]

def transposed : Matrices X S₀ e where
  G t L := (M.G t L)ᵀ
  lam := -M.lam
  sign b := -M.sign b
  gauge := M.gauge
  regular := M.regular
  G1_unit := M.G1_unit
  G1 t L Q hL hQ := by
    have (J : Finset _) : pminor (L.on Q (M.G t L)ᵀ) J = pminor (L.on Q (M.G t L)) J := by
      rw [pminor, ← det_transpose]; rfl
    simp only [this]
    exact M.G1 t L Q hL hQ
  G2_skew t L Q hL hQ z w := M.G2_skew t L Q hL hQ w z
  G2_inv t L Q hL hQ q hq q' hq' h g g' := M.G2_inv t L Q hL hQ q' hq' q hq h g' g
  G3 t L L' h Q hL hQ q hq q' hq' g k := by
    obtain ⟨k, rfl⟩ := res_surjective h k
    rw [transpose_apply, M.G3 t L L' h Q hL hQ q' hq' q hq]
    refine Finset.sum_equiv (((Equiv.inv _).trans (Equiv.mulLeft g)).trans (Equiv.mulRight k)) (fun x => ?_) fun x _ => ?_
    · simp [mul_inv_eq_one, eq_comm (a := res h x)]
    · simpa using (M.G2_inv t L Q hL hQ q' hq' q hq (g * x⁻¹) k x).symm
  G4 L Q hL hQ ι _ _ a a' h := by
    rw [← M.G4 L Q hL hQ ι a' a h, ← det_transpose]; rfl
  G5 κ _ _ π hπ t b Q hQ q q' := by
    rw [M.block_top_transpose_neg hQ, map_neg, M.G5 κ π hπ t b Q hQ]
    simp only [neg_mul, Units.val_neg, Int.cast_neg]
  G6 t b L Q hL ha hQ S hS _ _ hl hg B _ j η k m hη hm ν U hU hν := by
    have h := M.G6 t b L Q hL ha hQ S hS hl hg B j η⁻¹ k (-m) (fun g => by simp [hη])
      (by rw [← dvd_neg]; convert hm using 1; push_cast; ring) ν U hU (fun g => by simp [hν])
    have (J : Finset _) : pminor (L.block Q ((M.G t L)ᵀ.map j) fun g => η g * (L.branchGal b g : ℤ)) J =
        pminor (L.block Q ((M.G t L).map j) fun g => η⁻¹ g * (L.branchGal b g : ℤ)) J := by
      rw [M.block_transpose_inv hL hQ, pminor, ← transpose_submatrix, det_transpose, pminor]
      simp
    simp only [this]
    exact h
  G7 L Q hL hQ q hq := by
    obtain ⟨Q', h1, h2, h3, h4⟩ := M.G7 L Q hL hQ q hq
    refine ⟨Q', h1, h2, h3, fun O hO hG t z w => h4 O hO (fun z w => ?_) t w z⟩
    simpa [M.block_top_transpose_neg (h2.mono le_top)] using hG z w

include M in
theorem exists_lam_ne : ∃ M : Matrices X S₀ e, M.lam ≠ -1 := by
  by_cases h : M.lam = -1
  · refine ⟨M.transposed, fun k => ?_⟩
    change -M.lam = -1 at k
    rw [h, neg_neg] at k
    exact units_ne_neg_self _ k
  · exact ⟨M, h⟩

end ArtinSoluble.R.Matrices
