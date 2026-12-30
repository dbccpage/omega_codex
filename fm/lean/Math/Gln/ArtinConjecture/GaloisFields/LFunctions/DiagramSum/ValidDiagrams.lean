import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramSum.AlgebraicIdentity
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ExpansionCollapse
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
open ArtinGaloisProofs.LoneResidue (Ctx Sm Pt' xv preFlipVariables wg integrable_lineWeight box box_meas finite_kinds_sum_rkK_le ks kindPool_of_mem_kindTuples exists_small_of_large_parameter finite_KPool_of_large_T placeNorm_pos₆ th_pos)
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {m r n : ℕ}

theorem fs_eq' {α : Type} {P : α → Prop} (f : α → ℂ) (h : {x | P x}.Finite) :
    (∑ᶠ (x) (_ : P x), f x) = ∑ x ∈ h.toFinset, f x :=
  finsum_mem_eq_finite_toFinset_sum f h

theorem a0_bound' (hpl : B.toPlaces.HasBoundedNormMultiplicity) {a : B.P → ℂ}
    {K : ℝ} (h : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)) :
    ∃ K, 0 ≤ K ∧ ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  refine ⟨|K|, abs_nonneg K, fun p => (h p).trans ?_⟩
  have hn : (1 : ℝ) ≤ nm p := by exact_mod_cast placeNorm_pos₆ hpl p
  have := th_pos c
  exact mul_le_mul (le_abs_self K) (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
    (Real.rpow_nonneg (by linarith) _) (abs_nonneg K)

theorem supp_fin' (hm : MeanValueSeriesProperties.Mono) (hpl : B.toPlaces.HasBoundedNormMultiplicity) (Y : ℝ) :
    {p : B.P | (nm p : ℝ) ≤ Y}.Finite := ((hm B.toPlaces hpl).2.1 Y).1

theorem valid_iff (s : Finset (Fin r)) (g : Fin m → Option (Fin r)) (cL : Fin r → Fin m) (cM : Fin n → Fin m)
    (Ed : Finset (Fin m × Fin m)) (Se : Finset (Fin m)) :
    (⟨s, g, cL, cM, Ed, Se⟩ : Dg m r n).Valid ↔ ExpansionCollapseAssembly.IsAdmissibleGroupMap s g ∧ cL ∈ LongLegCarriers s g ∧ Ed ∈ (IncreasingIndexPairs m).powerset := by
  simp only [Dg.Valid, ExpansionCollapseAssembly.IsAdmissibleGroupMap, LongLegCarriers, IncreasingIndexPairs, Fintype.mem_piFinset, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun l => ?_, h3⟩
    by_cases hl : l ∈ s
    · simp only [hl, if_true, Finset.mem_filter, Finset.mem_univ, true_and]; exact h2 l hl
    · simp [hl]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun l hl => ?_, h3⟩
    have := h2 l
    simp only [hl, if_true, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this

theorem sum_valid_diagrams_eq (f : Dg m r n → ℂ) : ∑ᶠ (d : Dg m r n) (_ : d.Valid), f d =
    ∑ s : Finset (Fin r), ∑ g ∈ Finset.univ.filter (fun g : Fin m → Option (Fin r) => ExpansionCollapseAssembly.IsAdmissibleGroupMap s g),
      ∑ cL ∈ LongLegCarriers s g, ∑ cM : Fin n → Fin m, ∑ Ed ∈ (IncreasingIndexPairs m).powerset, ∑ Se : Finset (Fin m),
        f ⟨s, g, cL, cM, Ed, Se⟩ := by
  let e : (Finset (Fin r) × (Fin m → Option (Fin r)) × (Fin r → Fin m) × (Fin n → Fin m) ×
      Finset (Fin m × Fin m) × Finset (Fin m)) ≃ Dg m r n :=
    ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩,
      fun d => (d.s, d.g, d.cL, d.cM, d.Edges₂, d.MarkedVertices), fun _ => rfl, fun _ => rfl⟩
  haveI : Fintype (Dg m r n) := Fintype.ofEquiv _ e
  rw [fs_eq' _ (Set.toFinite _)]
  rw [show (Set.toFinite {d : Dg m r n | d.Valid}).toFinset = Finset.univ.filter (fun d => d.Valid) by
    ext; simp]
  rw [Finset.sum_filter, ← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : ExpansionCollapseAssembly.IsAdmissibleGroupMap s g
  · rw [if_pos hg, ← Finset.sum_subset (Finset.subset_univ (LongLegCarriers s g))]
    · refine Finset.sum_congr rfl fun cL hcL => Finset.sum_congr rfl fun cM _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ ((IncreasingIndexPairs m).powerset))]
      · refine Finset.sum_congr rfl fun Ed hEd => Finset.sum_congr rfl fun Se _ => ?_
        exact if_pos ((valid_iff s g cL cM Ed Se).2 ⟨hg, hcL, hEd⟩)
      · intro Ed _ hEd
        exact Finset.sum_eq_zero fun Se _ => if_neg fun h => hEd ((valid_iff s g cL cM Ed Se).1 h).2.2
    · intro cL _ hcL
      exact Finset.sum_eq_zero fun cM _ => Finset.sum_eq_zero fun Ed _ => Finset.sum_eq_zero fun Se _ =>
        if_neg fun h => hcL ((valid_iff s g cL cM Ed Se).1 h).2.1
  · rw [if_neg hg]
    exact Finset.sum_eq_zero fun cL _ => Finset.sum_eq_zero fun cM _ => Finset.sum_eq_zero fun Ed _ =>
      Finset.sum_eq_zero fun Se _ => if_neg fun h => hg ((valid_iff s g cL cM Ed Se).1 h).1

end ArtinGaloisProofs.ExpansionCollapse
