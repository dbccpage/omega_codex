import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.Flat

namespace FormsAsCovers.Summit.Far.Boxes

open Grand Grand.Limit FormsAsCovers.Graph NumberField
open GaussianFoundations (Lin World)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Summit.Total.Surface L n} {T : Summit.Total 𝓖 𝓗 S} (full : T.IsFull)

theorem IsTamed.exists_convex_flattening_majorant {𝒮} (h : IsTamed T.bases.K' (T.place · |>.1.det) 𝒮) (regular : Summit.Total.Regular T.base) :
    ∃ A : (T.tameBase full).Place → ℝ, IsConvex A ∧ Flattens A ∧ ∃ M, ∀ p, letI c := (T.place p.1).1.det; (IsFinite c → A p ≤ 0) ∧ (p.1 ∈ 𝒮 → A p ≤ M * (c.z + c.mirror.z)) := by
  obtain ⟨A, ⟨cv, -, zero⟩, F, first, second, le⟩ := h.exists_poles full regular
  obtain ⟨G, ν, flat, C, D, each⟩ := (T.isTame full).finite fun i => (regular i).imp fun _ l p => l _ (T.mem_base p)
  obtain ⟨M, top⟩ := Divisors.exists_le cv
  have one t u m := Counted.Base.Descends.isConvex (B := T.tameBase full) ⟨(flat t u m).1, (flat t u m).2, |t| * 2,
    fun p => (abs_mul ..).trans_le ((mul_le_mul_of_nonneg_left ((each p).1 u m) (abs_nonneg t)).trans (mul_assoc ..).ge)⟩
  have convex (t : ℝ) : IsConvex fun p : (T.tameBase full).Place => t * (G p.1 + C * ν p.1) :=
    ((one t G (by simp)).add (one (t * C) ν (by simp))).congr fun _ => by dsimp; ring
  refine ⟨_, cv.add (convex (-|M|)), ⟨_, first.add (convex |M|), (second.add (convex (-|M|))).congr fun _ => by dsimp; ring, fun p => (le p).trans_eq (by dsimp; ring)⟩,
    |M| * D, fun p => ⟨fun z => ?_, fun m => ?_⟩⟩
  · have less : majorant p ≤ _ := (each p.1).2.2 z
    linarith! only [(le_of_abs_le (top p)).trans (mul_le_mul (le_abs_self M) less (Divisors.majorant_pos p).le (abs_nonneg M))]
  linarith! only [zero p m, mul_nonneg (abs_nonneg M) (each p.1).2.1]

end FormsAsCovers.Summit.Far.Boxes
