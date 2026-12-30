import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoboundaryNorm

namespace AbsoluteGrothendieck.DiscClassDeformation.Tr
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

theorem tr_rows {K ι n : Type} [Field K] [Fintype ι] [Fintype n] (A : Matrix ι n K) :
    ∃ e : Fin A.rank → ι, (A.submatrix e id).rank = A.rank := by
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' K A.row
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hc : Fintype.card κ = A.rank := by
    rw [Matrix.rank_eq_finrank_span_row, ← hs, finrank_span_eq_card hl]
  let q := Fintype.equivFinOfCardEq hc
  refine ⟨a ∘ q.symm, ?_⟩
  have := LinearIndependent.rank_matrix (M := A.submatrix (a ∘ q.symm) id) (hl.comp q.symm q.symm.injective)
  rw [this, Fintype.card_fin]

theorem tr_rank {S K K' ι n : Type} [CommRing S] [Field K] [Field K'] [Fintype ι] [Fintype n] (f : S →+* K)
    (hf : Function.Injective f) (g : S →+* K') (G : Matrix ι n S) : (G.map g).rank ≤ (G.map f).rank := by
  classical
  obtain ⟨e, he⟩ := tr_rows (G.map g)
  obtain ⟨e', he'⟩ := tr_rows ((G.map g).submatrix e id).transpose
  have h1 : ((G.map g).submatrix e id).transpose.rank = (G.map g).rank := by rw [Matrix.rank_transpose, he]
  let c : Fin (G.map g).rank → n := e' ∘ Fin.cast h1.symm
  have h2 : ((G.submatrix e c).map g).rank = (G.map g).rank := by
    rw [← Matrix.rank_transpose]
    refine Eq.trans ?_ (he'.trans h1)
    exact Matrix.rank_submatrix (((G.map g).submatrix e id).transpose.submatrix e' id) (finCongr h1.symm) (Equiv.refl _)
  have h3 : ((G.submatrix e c).map g).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit,
      linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row, h2, Fintype.card_fin]
  have h4 : ((G.submatrix e c).map f).det ≠ 0 := fun h => h3 (by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h ⊢
    rw [hf (h.trans (map_zero f).symm), map_zero])
  have h5 := Matrix.rank_of_det_ne_zero h4
  rw [Fintype.card_fin] at h5
  rw [← h5]
  exact Matrix.rank_submatrix_le (G.map f) e c

variable {CC CC' : Type} [NontriviallyNormedField CC] [NontriviallyNormedField CC'] {m m' : ℕ}
  (φ : PS m CC →+* PS m' CC') (hX : φ (MvPowerSeries.X 0) = MvPowerSeries.X 0)

def tr_G : Subring (LeafSeriesFractionField m CC × LeafSeriesFractionField m' CC') where
  carrier := {x | ∃ (B : ℕ) (g : PS m CC), x.1 * sK m CC ^ B = ik g ∧ x.2 * sK m' CC' ^ B = ik (φ g)}
  mul_mem' := by
    rintro x y ⟨B, g, a1, a2⟩ ⟨B', g', b1, b2⟩
    exact ⟨B + B', g * g', by rw [map_mul, ← a1, ← b1, Prod.fst_mul]; ring,
      by rw [map_mul, map_mul, ← a2, ← b2, Prod.snd_mul]; ring⟩
  one_mem' := ⟨0, 1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨B, g, a1, a2⟩ ⟨B', g', b1, b2⟩
    refine ⟨B + B', g * MvPowerSeries.X 0 ^ B' + g' * MvPowerSeries.X 0 ^ B, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, ← fractionCoord_eq_algebraMap_X, ← a1, ← b1, Prod.fst_add]; ring
    · simp only [map_add, map_mul, map_pow, hX, ← fractionCoord_eq_algebraMap_X, ← a2, ← b2, Prod.snd_add]; ring
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨B, g, a1, a2⟩
    exact ⟨B, -g, by rw [map_neg, ← a1, Prod.fst_neg, neg_mul], by rw [map_neg, map_neg, ← a2, Prod.snd_neg, neg_mul]⟩

theorem powerSeries_pair_mem_graph (g : PS m CC) : (ik g, ik (φ g)) ∈ tr_G φ hX := ⟨0, g, by simp, by simp⟩

theorem tr_inv : ((sK m CC)⁻¹, (sK m' CC')⁻¹) ∈ tr_G φ hX :=
  ⟨1, 1, by simp [inv_mul_cancel₀ (fractionCoord_ne_zero (m := m) (CC := CC))],
    by simp [inv_mul_cancel₀ (fractionCoord_ne_zero (m := m') (CC := CC'))]⟩

theorem tr_zero {x' : LeafSeriesFractionField m' CC'} (hx : ((0 : LeafSeriesFractionField m CC), x') ∈ tr_G φ hX) : x' = 0 := by
  obtain ⟨B, g, a1, a2⟩ := hx
  have : g = 0 := toFraction_injective₂ (by rw [← a1, map_zero]; exact zero_mul _)
  rw [this, map_zero, map_zero] at a2
  exact (mul_eq_zero.1 a2).resolve_right (pow_ne_zero _ fractionCoord_ne_zero)

theorem tr_fun {x : LeafSeriesFractionField m CC} {x' x'' : LeafSeriesFractionField m' CC'} (h1 : (x, x') ∈ tr_G φ hX) (h2 : (x, x'') ∈ tr_G φ hX) :
    x' = x'' := sub_eq_zero.1 (tr_zero φ hX (by simpa using (tr_G φ hX).sub_mem h1 h2))

theorem eulerOperator_pair_mem_graph {w : Fin (m + 1) → ℤ} {w' : Fin (m' + 1) → ℤ} (hw : w 0 = 1) (hw' : w' 0 = 1)
    (hE : ∀ g, φ (WeightedEulerOperator w g) = WeightedEulerOperator w' (φ g)) {x : LeafSeriesFractionField m CC} {x' : LeafSeriesFractionField m' CC'} (hx : (x, x') ∈ tr_G φ hX) :
    (EulerDerivationFractionField w x, EulerDerivationFractionField w' x') ∈ tr_G φ hX := by
  obtain ⟨B, g, a1, a2⟩ := hx
  have b1 := congrArg (EulerDerivationFractionField w) a1
  have b2 := congrArg (EulerDerivationFractionField w') a2
  rw [fractionEuler_mul, fractionEuler_sK_pow _ hw, fractionEuler_toFraction] at b1
  rw [fractionEuler_mul, fractionEuler_sK_pow _ hw', fractionEuler_toFraction] at b2
  refine ⟨B, WeightedEulerOperator w g - B * g, ?_, ?_⟩
  · rw [map_sub, map_mul, map_natCast, ← b1, ← a1]; ring
  · rw [map_sub, map_mul, map_natCast, hE, map_sub, map_mul, map_natCast, ← b2, ← a2]; ring

theorem exists_mem_graph_normLe {p h : ℕ} [Fact p.Prime] {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}
    {β' : Fin (m' + 1) → (Fin h → ℤ_[p]) → CC'} {r : Fin (m + 1) → ℝ} {r' : Fin (m' + 1) → ℝ} (hr : r' 0 = r 0)
    (hH : ∀ g K, HLe β r g K → HLe β' r' (φ g) K) {x : LeafSeriesFractionField m CC} {K : ℝ} (hx : NLe β r x K) :
    ∃ x', (x, x') ∈ tr_G φ hX ∧ ∀ x'', (x, x'') ∈ tr_G φ hX → NLe β' r' x'' K := by
  obtain ⟨a, g, e, hg⟩ := hx
  have e' : ik (φ g) / sK m' CC' ^ a * sK m' CC' ^ a = ik (φ g) := div_mul_cancel₀ _ (pow_ne_zero _ fractionCoord_ne_zero)
  have h1 : (x, ik (φ g) / sK m' CC' ^ a) ∈ tr_G φ hX := ⟨a, g, e, e'⟩
  exact ⟨_, h1, fun x'' h2 => tr_fun φ hX h1 h2 ▸ ⟨a, φ g, e', hr ▸ hH _ _ hg⟩⟩

theorem tr_span {ι : Type} [Fintype ι] {R : ℕ} (x : ι → Fin R → LeafSeriesFractionField m CC) (x' : ι → Fin R → LeafSeriesFractionField m' CC')
    (hx : ∀ k i, (x k i, x' k i) ∈ tr_G φ hX) :
    Module.finrank (LeafSeriesFractionField m' CC') (Submodule.span (LeafSeriesFractionField m' CC') (Set.range x')) ≤
      Module.finrank (LeafSeriesFractionField m CC) (Submodule.span (LeafSeriesFractionField m CC) (Set.range x)) := by
  have := tr_rank ((RingHom.fst _ _).comp (tr_G φ hX).subtype) (by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, hab⟩ (rfl : a = 0)
    exact Subtype.ext (Prod.ext rfl (tr_zero φ hX hab))) ((RingHom.snd _ _).comp (tr_G φ hX).subtype)
    (Matrix.of fun k i => ⟨_, hx k i⟩)
  rwa [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row] at this

end
end AbsoluteGrothendieck.DiscClassDeformation.Tr
