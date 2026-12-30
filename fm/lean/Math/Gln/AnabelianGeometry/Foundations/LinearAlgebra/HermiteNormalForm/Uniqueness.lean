import Gln.AnabelianGeometry.Foundations.LinearAlgebra.HermiteNormalForm.Reduction
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

section
variable {k : Type} [Field k]

theorem column_mem_range_toLin {r : ℕ} (H : Matrix (Fin r) (Fin r) k[X]) (j : Fin r) :
    (fun i => H i j) ∈ LinearMap.range (Matrix.toLin' H) :=
  ⟨Pi.single j 1, by rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]; rfl⟩

theorem hermiteNormalForm_map_range_tail {r : ℕ} {H : Matrix (Fin (r+1)) (Fin (r+1)) k[X]} (h : IsHermiteNormalForm₂ H) :
    (LinearMap.range (Matrix.toLin' H)).map (LinearMap.funLeft k[X] k[X] Fin.succ)
      = LinearMap.range (Matrix.toLin' (H.submatrix Fin.succ Fin.succ)) := by
  ext w
  constructor
  · rintro ⟨v, ⟨c, rfl⟩, rfl⟩
    refine ⟨Fin.tail c, ?_⟩
    funext i
    simp only [LinearMap.funLeft_apply, Function.comp_apply, Matrix.toLin'_apply]
    rw [mulVec_apply_succ_eq_submatrix_mulVec_tail H (hermiteNormalForm_apply_succ_zero h)]
  · rintro ⟨c, rfl⟩
    refine ⟨H *ᵥ Fin.cons 0 c, ⟨Fin.cons 0 c, rfl⟩, ?_⟩
    funext i
    simp only [LinearMap.funLeft_apply, Function.comp_apply, Matrix.toLin'_apply]
    rw [mulVec_apply_succ_eq_submatrix_mulVec_tail H (hermiteNormalForm_apply_succ_zero h), Fin.tail_cons]

theorem hermiteNormalForm_single_mem_range_iff_dvd {r : ℕ} {H : Matrix (Fin (r+1)) (Fin (r+1)) k[X]} (h : IsHermiteNormalForm₂ H) (a : k[X]) :
    Pi.single 0 a ∈ LinearMap.range (Matrix.toLin' H) ↔ H 0 0 ∣ a := by
  constructor
  · rintro ⟨c, hc⟩
    rw [Matrix.toLin'_apply] at hc
    have ht : Fin.tail c = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero (det_ne_zero_of_hermiteForm (isHermiteNormalForm_submatrix_succ h)) ?_
      funext i
      rw [← mulVec_apply_succ_eq_submatrix_mulVec_tail H (hermiteNormalForm_apply_succ_zero h), hc, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
      rfl
    have hs : ∀ j : Fin r, c j.succ = 0 := fun j => congrFun ht j
    have e := mulVec_apply_zero_eq_add_sum_succ H c
    simp only [hs, mul_zero, Finset.sum_const_zero, add_zero, hc, Pi.single_eq_same] at e
    exact ⟨c 0, e⟩
  · rintro ⟨q, rfl⟩
    refine ⟨Pi.single 0 q, ?_⟩
    rw [Matrix.toLin'_apply]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [mulVec_apply_zero_eq_add_sum_succ]
      simp [Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
    · rw [mulVec_apply_succ_eq_submatrix_mulVec_tail H (hermiteNormalForm_apply_succ_zero h), Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
      have : Fin.tail (Pi.single (0 : Fin (r+1)) q : Fin (r+1) → k[X]) = 0 := by
        funext j
        exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) q
      rw [this, Matrix.mulVec_zero]
      rfl

theorem hermiteNormalForm_unique_of_range_eq : ∀ (r : ℕ) (H K : Matrix (Fin r) (Fin r) k[X]), IsHermiteNormalForm₂ H → IsHermiteNormalForm₂ K →
    LinearMap.range (Matrix.toLin' H) = LinearMap.range (Matrix.toLin' K) → H = K := by
  intro r
  induction r with
  | zero => intro H K _ _ _; exact Matrix.ext fun i => i.elim0
  | succ n ih =>
    intro H K hH hK he
    have d1 : H 0 0 ∣ K 0 0 := (hermiteNormalForm_single_mem_range_iff_dvd hH _).1 (by
      rw [he]; exact (hermiteNormalForm_single_mem_range_iff_dvd hK _).2 dvd_rfl)
    have d2 : K 0 0 ∣ H 0 0 := (hermiteNormalForm_single_mem_range_iff_dvd hK _).1 (by
      rw [← he]; exact (hermiteNormalForm_single_mem_range_iff_dvd hH _).2 dvd_rfl)
    have h00 : H 0 0 = K 0 0 :=
      Polynomial.eq_of_monic_of_associated (hH 0).1 (hK 0).1 (associated_of_dvd_dvd d1 d2)
    have h'' : H.submatrix Fin.succ Fin.succ = K.submatrix Fin.succ Fin.succ :=
      ih _ _ (isHermiteNormalForm_submatrix_succ hH) (isHermiteNormalForm_submatrix_succ hK) (by rw [← hermiteNormalForm_map_range_tail hH, ← hermiteNormalForm_map_range_tail hK, he])
    have hrow : ∀ j : Fin n, H 0 j.succ = K 0 j.succ := by
      intro j
      have hd : (fun i => H i j.succ) - (fun i => K i j.succ) = Pi.single 0 (H 0 j.succ - K 0 j.succ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · have := congrFun (congrFun h'' i) j
          simp only [Matrix.submatrix_apply] at this
          simp [this, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
      have hm : Pi.single 0 (H 0 j.succ - K 0 j.succ) ∈ LinearMap.range (Matrix.toLin' H) := by
        rw [← hd]
        refine Submodule.sub_mem _ (column_mem_range_toLin H _) ?_
        rw [he]
        exact column_mem_range_toLin K _
      have dv := (hermiteNormalForm_single_mem_range_iff_dvd hH _).1 hm
      have dl : (H 0 j.succ - K 0 j.succ).degree < (H 0 0).degree := by
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
        · exact ((hH 0).2 j.succ).2 (Fin.succ_pos j)
        · rw [h00]; exact ((hK 0).2 j.succ).2 (Fin.succ_pos j)
      exact sub_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_degree_lt dv dl)
    refine Matrix.ext fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact h00
      · exact hrow j
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [hermiteNormalForm_apply_succ_zero hH, hermiteNormalForm_apply_succ_zero hK]
      · exact congrFun (congrFun h'' i) j

end
