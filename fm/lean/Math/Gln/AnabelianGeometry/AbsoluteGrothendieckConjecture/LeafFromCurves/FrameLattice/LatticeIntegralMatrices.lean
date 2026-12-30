import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FrameLattice.LatticesAreFree

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 AbsoluteGrothendieck.UltrametricPolydiscs

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section

variable {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {h : ℕ}

theorem exists_map_inc_of_integral_matrix (M : Matrix (Fin h) (Fin h) (WittVector p E)) (hM : HasIntegralWittEntries p M) :
    ∃ M' : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E), M = M'.map (inc p E) := by
  choose M' hM' using fun i j : Fin h => (norm_coeff_le_one_iff_mem_range_inc (M i j)).1 (hM i j)
  exact ⟨M', Matrix.ext fun i j => by rw [hM']; rfl⟩

theorem exists_inc_of_integral_vector (x : Fin h → WittVector p E) (hx : ∀ (l : Fin h) (n : ℕ), ‖(x l).coeff n‖ ≤ 1) :
    ∃ u : Fin h → WittVectorUnitBall p E, ∀ l : Fin h, x l = inc p E (u l) := by
  choose u hu using fun l : Fin h => (norm_coeff_le_one_iff_mem_range_inc (x l)).1 (hx l)
  exact ⟨u, hu⟩

theorem inc_frob [CharP E p] (x : WittVectorUnitBall p E) :
    inc p E (WittVector.frobenius x) = WittVector.frobenius (inc p E x) := by
  ext n
  rw [WittVector.coeff_frobenius_charP, inc_coeff, inc_coeff, WittVector.coeff_frobenius_charP]
  push_cast
  rfl

theorem matrix_map_inc_injective {M N : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E)} (hMN : M.map (inc p E) = N.map (inc p E)) :
    M = N := by
  exact Matrix.ext fun i j => wittInclusion_injective (congrFun (congrFun hMN i) j)

theorem frob_F [CharP E p] (F : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E))
    (fi : Matrix (Fin h) (Fin h) (WittVector p E)) (hfi : F.map (inc p E) * fi = 1)
    (hQ : HasIntegralWittEntries p (fi * (F.map (inc p E)).map WittVector.frobenius)) :
    ∃ Q : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E), F.map WittVector.frobenius = F * Q := by
  obtain ⟨Q, hQ'⟩ := exists_map_inc_of_integral_matrix _ hQ
  refine ⟨Q, matrix_map_inc_injective ?_⟩
  rw [Matrix.map_mul, ← hQ', ← Matrix.mul_assoc, hfi, Matrix.one_mul, Matrix.map_map, Matrix.map_map]
  congr 1
  funext x
  exact inc_frob x

theorem exists_frobenius_iterate_mulVec_eq [CharP E p] (F Q : Matrix (Fin h) (Fin h) (WittVectorUnitBall p E))
    (hQ : F.map WittVector.frobenius = F * Q) (n : ℕ) (z : Fin h → WittVectorUnitBall p E) :
    ∃ z' : Fin h → WittVectorUnitBall p E, ∀ m : Fin h,
      (WittVector.frobenius : WittVectorUnitBall p E →+* WittVectorUnitBall p E)^[n] ((F.mulVec z) m) = (F.mulVec z') m := by
  induction n with
  | zero => exact ⟨z, fun m => rfl⟩
  | succ n ih =>
    obtain ⟨z', hz'⟩ := ih
    refine ⟨Q.mulVec (fun l : Fin h => WittVector.frobenius (z' l)), fun m => ?_⟩
    rw [Function.iterate_succ_apply', hz', RingHom.map_mulVec, hQ, Matrix.mulVec_mulVec]
    rfl

end

end

end AbsoluteGrothendieck.TiltCurvesLeaf
