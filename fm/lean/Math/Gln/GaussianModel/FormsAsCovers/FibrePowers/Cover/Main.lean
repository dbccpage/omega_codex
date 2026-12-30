import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Factor
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Factor
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.AnomaliesEqualLegs
import Gln.GaussianModel.AllRanks.ShtukaField.Cone.CoverDegree
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ExtensionCurves

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Finset Filter Real Cover

theorem Cover.Cells.IsTame.sharp {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {φ : Scaling k} {H : Count.Sizes k} {d : ℕ} {𝒞 : Cells k d} {X : Sys Ω}
    (x : 𝒞.IsTame φ H X) {ε q : ℝ} (p : 0 < ε) (q1 : 1 < q) : ∃ b, ∀ a r : ℕ, 0 < r →
      ent k (φ.run X q a ^ r) ≤ (d + ε) * (a * log q) + (5 * (𝒞.e + 1) * d : ℕ) * log r + b := by
  obtain ⟨b, b1, h⟩ := x.relations
  generalize 5 * (𝒞.e + 1) * d = C at *
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (mul_pos p (log_pos q1)) C
  refine ⟨max (ent k 1) (1 + log b + b * log (X.size / X.rank) - C * log δ), fun a r r0 => ?_⟩
  obtain rfl | a0 := a.eq_zero_or_pos
  · simp only [Scaling.run_zero, one_pow, Nat.cast_zero, zero_mul, mul_zero]; exact le_add_of_nonneg_of_le (by positivity) (le_max_left ..)
  have rel := h (range a ×ˢ range r) (q ^ ·.1) (q ^ a) (by simp [a0.ne', r0.ne']) fun i m =>
    ⟨one_le_pow₀ q1.le, pow_le_pow_right₀ q1.le (mem_range.1 (mem_product.1 m).1).le⟩
  rw [show ∏ i ∈ range a ×ˢ range r, φ.flow (q ^ i.1) X = φ.run X q a ^ r by simp [prod_product, Scaling.run, prod_pow], card_product, card_range, card_range] at rel
  have one : (1 : ℝ) ≤ (a * r : ℕ) := mod_cast mul_pos a0 r0
  have l := rel.ent_le ((φ.over_run x.over q a).pow r)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b1 (one_le_pow₀ one)) (one_le_pow₀ (one_le_pow₀ q1.le)))
  rw [Sys.rank_pow, Sys.size_pow, φ.rank_run, φ.size_run, ← div_pow, ← div_pow, ← pow_mul (_ / _), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at l
  simp only [log_pow, ← mul_assoc (b / _), div_mul_cancel₀ b (one_pos.trans_le one).ne'] at l
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at l
  have slow := mul_le_mul_of_nonneg_left (log_le_self (by positivity : 0 ≤ δ * a)) C.cast_nonneg
  rw [log_mul δ0.ne' (by positivity)] at slow
  grw [← le_max_right]; linarith [mul_le_mul_of_nonneg_left small.le a.cast_nonneg]

namespace CoverField
variable {L : Lin} [World L] [Arith L] {F : CoverField L} {Z : GaussianFoundations.Flow} (n : ℕ) [HasField n]

theorem Moderate.isSharp (𝓜 : F.Moderate) (𝓣 : F.Two) : (𝓜.factor 𝓣).IsSharp :=
  ⟨.one, .flow (𝓜.rough 𝓣).scales, (·.size), fun p => ⟨_, fun _ x _ => x.sharp p⟩⟩

theorem Moderate.isSharp_sq (𝓜 : F.Moderate) (𝓣 : F.Two) : (𝓜.sqFactor 𝓣).IsSharp :=
  ⟨.one, .flow F.sqScales, (·.size), fun p => ⟨_, fun _ x _ => x.sharp p⟩⟩

theorem exists_two (le : legField L n ≤ F.field) : ∃ 𝓣 : F.Two, Graph.Imitates (.mk0 (2 : Fld n) two_ne_zero) atTop fun i => InvertibleMatrixClass.emb F.incl (𝓣.x i) := by
  obtain ⟨x, h⟩ := Graph.exists_imitates L (a := .mk0 (2 : Fld n) two_ne_zero) fun _ _ => by simp [map_ofNat]
  exact (two_of_imitates le h).imp fun _ e => by simpa only [e]

theorem exists_factor (N : Integers.Cover (thetaCode L) Z) (lie : Z.Lie) : ∃ (Z' : GaussianFoundations.Flow) (M : Integers.Cover (thetaCode L) Z'),
    Z'.Lie ∧ N.field ≤ M.field ∧ legField L n ≤ M.field ∧ Nonempty (of M).Moderate ∧ Nonempty (of M).Two := by
  obtain ⟨P, G, _, _, _, _, E, _, -, h⟩ := degree_coverField L (embeddingInAlgebraicClosure₂ n)
  obtain ⟨_, P, -, finite, rfl, -⟩ := (Integers.fieldOfIntegers.2 L (thetaCode L)).1.acts E ⟨{1}, by simp, fun S h => (Subgroup.eq_bot_iff_forall S).2 h⟩
  obtain ⟨Z', M, _, _, l, -, -, -, e⟩ := Motives.GaloisCurveConstruction.exists_sup N P lie finite
  have le : legField L n ≤ M.field := fun _ _ _ m => e.ge (SubField.sup_right ((h _ _).1 m).1)
  exact ⟨Z', M, l, le_sup_left.trans e.ge, le, moderate_of_lie M l, (exists_two (F := of M) n le).nonempty⟩

end CoverField
end FormsAsCovers.Powers
