import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalKummerFiniteness
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge LarsenPink Polynomial IntermediateField
open scoped IntermediateField

noncomputable section
namespace ArtinGaloisProofs.BoundedDegreeKrasner
variable {p : ℕ} [Fact p.Prime]

lemma exists_embedding_inducing_maximal_ideal : ∃ (j : Qb →+* Qp p) (P : Ideal Zb), P.IsMaximal ∧ Ind j P := by
  let j₀ : Qb →+* Qp p := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Qp p)).toRingHom
  let f : Zb →+* Ol p := (j₀.comp (algebraMap Zb Qb)).codRestrict _ fun x => mem_padicClosureIntegers_iff_norm_le_one₂.2 (norm_j j₀ x)
  let Q := (IsLocalRing.maximalIdeal (Ol p)).comap f
  have hQ : Ind j₀ Q := fun x => by
    rw [Ideal.mem_comap, Valuation.mem_maximalIdeal_iff]
    exact_mod_cast Iff.rfl
  have : Ring.DimensionLEOne Zb := Ring.DimensionLEOne.of_isIntegral ℤ Zb
  have mQ : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (fun e => (Fact.out : p.Prime).ne_zero (by simpa [e] using Ind.mem hQ)) inferInstance
  exact ⟨j₀, Q, mQ, hQ⟩

lemma dense_Q (j : Qb →+* Qp p) (x : Qp p) {ε : ℝ} (hε : 0 < ε) : ∃ y : Qb, ‖x - j y‖ < ε ∧
    (minpoly ℚ y).natDegree ≤ (minpoly ℚ_[p] x).natDegree := by
  set f := minpoly ℚ_[p] x
  have hi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have fm : f.Monic := minpoly.monic hi
  have d0 : 0 < f.natDegree := minpoly.natDegree_pos hi
  have M0 : 0 < max ‖x‖ 1 := by positivity
  obtain ⟨g, gm, hd, hg⟩ := Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
    (K := ℚ) (Padic.denseRange_ratCast p) fm
    (ε := (ε / max ‖x‖ 1) ^ f.natDegree / (f.natDegree + 1)) (by positivity)
  obtain ⟨b, hb, h1⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt (by positivity)
    (minpoly.aeval ℚ_[p] x) fm (gm.map _) (by simp [hd, f]) hg (IsAlgClosed.splits _)
  rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) d0.ne',
    div_mul_cancel₀ _ M0.ne'] at h1
  have hb' := hb
  have e : ((g.map (algebraMap ℚ ℚ_[p])).map (algebraMap _ (Qp p))) =
      (g.map (algebraMap ℚ Qb)).map j := by
    rw [Polynomial.map_map, Polynomial.map_map]; congr 1; exact RingHom.ext_rat _ _
  rw [Polynomial.aroots_def, e, (IsAlgClosed.splits _).roots_map, Multiset.mem_map] at hb'
  obtain ⟨y, hy, rfl⟩ := hb'
  refine ⟨y, h1, ?_⟩
  have hy0 : aeval y g = 0 := by
    rw [aeval_def, ← eval_map]; exact (mem_roots'.1 hy).2
  rw [hd]
  exact natDegree_le_natDegree (minpoly.min ℚ y gm hy0)

lemma krasnerQ (j : Qb →+* Qp p) (x : Qp p) :
    ∃ y : Qb, (minpoly ℚ y).natDegree ≤ (minpoly ℚ_[p] x).natDegree ∧ x ∈ ℚ_[p]⟮j y⟯ := by
  have hi : ∀ x : Qp p, IsIntegral ℚ_[p] x := fun x => Algebra.IsIntegral.isIntegral x
  obtain ⟨δ, d0, hδ⟩ : ∃ δ > 0, ∀ x' ∈ (minpoly ℚ_[p] x).rootSet (Qp p), x ≠ x' → δ ≤ ‖x - x'‖ := by
    have hf := Polynomial.rootSet_finite (minpoly ℚ_[p] x) (Qp p)
    have ho : IsOpen ((minpoly ℚ_[p] x).rootSet (Qp p) \ {x})ᶜ :=
      (hf.subset Set.sdiff_subset).isClosed.isOpen_compl
    obtain ⟨δ, d0, h⟩ := Metric.isOpen_iff.1 ho x (by simp)
    refine ⟨δ, d0, fun x' a b => not_lt.1 fun c => h (?_ : x' ∈ _) ⟨a, b.symm⟩⟩
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
  obtain ⟨y, h1, h2⟩ := dense_Q j x d0
  exact ⟨y, h2, IsKrasner.krasner (Algebra.IsSeparable.isSeparable _ x)
    (IsAlgClosed.splits _) (hi _) fun x' a b => h1.trans_le
      (hδ x' ((isConjRoot_iff_mem_minpoly_rootSet (hi _)).1 a) b)⟩

end ArtinGaloisProofs.BoundedDegreeKrasner
