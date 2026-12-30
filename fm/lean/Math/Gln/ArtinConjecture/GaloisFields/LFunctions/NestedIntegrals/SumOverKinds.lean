import Gln.ArtinConjecture.GaloisFields.LFunctions.NestedIntegrals.ChangeOfVariables
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Nest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

theorem R3 (e₂ : ℝ) {r : ℕ} (s : Finset (Fin r)) (F : List (Grp B) → ℂ) (d : Fin (s.card + 1) → KindTuple B) :
    cm (d 0).1 * cD (Fin.tail d) * (((2 * Real.pi : ℂ) ^ s.card)⁻¹ * ∫ θ' : Fin s.card → ℝ, gD W i e₂ θ' *
      ∫ p, w1 W c i M (d 0).2 p.1 * (wD W c i M (Fin.tail d) p.2 *
        F ((0, l1 W i M (d 0).2 p.1) :: gsD W i M θ' (Fin.tail d) p.2))
        ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d)))) = FlattenedNestedIntegral W c i M e₂ s F (blockSizes d) (κf d) := by
  have hinner : ∀ θ' : Fin s.card → ℝ, ∫ p, w1 W c i M (d 0).2 p.1 * (wD W c i M (Fin.tail d) p.2 *
        F ((0, l1 W i M (d 0).2 p.1) :: gsD W i M θ' (Fin.tail d) p.2))
        ∂((bm W c i (d 0).2).prod (productBoxMeasure W c i (Fin.tail d))) =
      ∫ t in Set.univ.pi fun a => rng W c i (κf d a),
        innerPairFactors W (blockSizes d) (fun a => pt W i M (κf d a) (t a)) * (∏ a, wt W c i (pt W i M (κf d a) (t a))) *
          F (groupsOfFlatConfig (blockSizes d) (gv W i s (θf s θ')) fun a => pt W i M (κf d a) (t a)) := by
    intro θ'
    refine Eq.trans ?_ (flat_int W c i d (fun u => innerPairFactors W (blockSizes d) (fun a => pt W i M (κf d a) (u a)) *
      (∏ a, wt W c i (pt W i M (κf d a) (u a))) * F (groupsOfFlatConfig (blockSizes d) (gv W i s (θf s θ')) fun a => pt W i M (κf d a) (u a))))
    rw [show productBoxMeasure W c i d = Measure.pi fun j => bm W c i (d j).2 from rfl, int_pi_cons]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [innerPairFactors_eq, flattened_groups_eq_cons, nestedWeight_succ, Fin.cons_zero, Fin.tail_cons]
    rw [mul_assoc]
  simp_rw [hinner]
  unfold FlattenedNestedIntegral
  have hc : cm (d 0).1 * cD (Fin.tail d) =
      (∏ j, ((blockSizes d j).factorial : ℂ))⁻¹ * ((2 * Real.pi : ℂ) ^ (∑ j, blockSizes d j))⁻¹ := by
    rw [show cm (d 0).1 * cD (Fin.tail d) = cD d from by unfold cD; rw [Fin.prod_univ_succ]; rfl]
    unfold cD cm
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_inv]
  rw [hc, pow_add, mul_inv]
  ring

section R1
variable {P : Finset (Kind B)} (hy : Hy W c i M P) (e₂ : ℝ) (hga : Integrable (ga W i e₂)) {r : ℕ}
  (s : Finset (Fin r)) (F : List (Grp B) → ℂ) (hFv : ∀ gs, c.R < rkG gs → F gs = 0)
  (hFm : ∀ (ms : Fin (s.card + 1) → ℕ) (κ : Fin (∑ j, ms j) → Kind B), (∀ a, IsAdmissibleKind W c i M (κ a)) →
    Measurable fun q : (s → ℝ) × (Fin (∑ j, ms j) → ℝ) => F (groupsOfFlatConfig ms (gv W i s q.1) fun a => pt W i M (κ a) (q.2 a)))
  (hFb : ∃ K, ∀ (ms : Fin (s.card + 1) → ℕ) (κ : Fin (∑ j, ms j) → Kind B) (θ : s → ℝ) (t : Fin (∑ j, ms j) → ℝ),
    (∀ a, IsAdmissibleKind W c i M (κ a) ∧ t a ∈ rng W c i (κ a)) → ‖F (groupsOfFlatConfig ms (gv W i s θ) fun a => pt W i M (κ a) (t a))‖ ≤ K)
include hy hga hFv hFm hFb

theorem R1 (ms : Fin (s.card + 1) → ℕ) :
    (∏ j, ((ms j).factorial : ℂ))⁻¹ * (((2 * Real.pi : ℂ) ^ ((∑ j, ms j) + s.card))⁻¹ * ∫ θ : s → ℝ,
      (∏ l, ((W.T i ^ e₂ : ℝ) : ℂ) ^ (((4 * W.ι i : ℝ) : ℂ) + θ l * I) * kk (((4 * W.ι i : ℝ) : ℂ) + θ l * I)) *
      ∑ᶠ (κ : Fin (∑ j, ms j) → Kind B) (_ : (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R),
        ∫ t in Set.univ.pi fun a => rng W c i (κ a),
          innerPairFactors W ms (fun a => pt W i M (κ a) (t a)) * (∏ a, wt W c i (pt W i M (κ a) (t a))) *
            F (groupsOfFlatConfig ms (gv W i s θ) fun a => pt W i M (κ a) (t a))) =
    ∑ κ ∈ Fintype.piFinset (fun _ : Fin (∑ j, ms j) => P), FlattenedNestedIntegral W c i M e₂ s F ms κ := by
  obtain ⟨K, hK⟩ := hFb
  obtain ⟨Fb, hFb0, hFbd⟩ := flat_bd W c i M hy
  have hfs : ∀ θ : s → ℝ, (∑ᶠ (κ : Fin (∑ j, ms j) → Kind B) (_ : (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R),
        ∫ t in Set.univ.pi fun a => rng W c i (κ a),
          innerPairFactors W ms (fun a => pt W i M (κ a) (t a)) * (∏ a, wt W c i (pt W i M (κ a) (t a))) *
            F (groupsOfFlatConfig ms (gv W i s θ) fun a => pt W i M (κ a) (t a))) =
      ∑ κ ∈ Fintype.piFinset (fun _ : Fin (∑ j, ms j) => P), ∫ t in Set.univ.pi fun a => rng W c i (κ a),
          innerPairFactors W ms (fun a => pt W i M (κ a) (t a)) * (∏ a, wt W c i (pt W i M (κ a) (t a))) *
            F (groupsOfFlatConfig ms (gv W i s θ) fun a => pt W i M (κ a) (t a)) := by
    intro θ
    refine finsum_cond_eq_sum_of_cond_iff _ fun {κ} hne => ⟨fun h => Fintype.mem_piFinset.2 fun a => (hy.mem _).2 (h.1 a),
      fun h => ⟨fun a => (hy.mem _).1 (Fintype.mem_piFinset.1 h a), ?_⟩⟩
    by_contra hr
    push Not at hr
    apply hne
    have h0 : ∀ t : Fin (∑ j, ms j) → ℝ, F (groupsOfFlatConfig ms (gv W i s θ) fun a => pt W i M (κ a) (t a)) = 0 :=
      fun t => hFv _ (by rw [rkG_groupsOfFlatConfig]; exact hr)
    simp only [h0, mul_zero, integral_zero]
  have hg : ∀ θ' : Fin s.card → ℝ, (∏ l, ((W.T i ^ e₂ : ℝ) : ℂ) ^ (((4 * W.ι i : ℝ) : ℂ) + θf s θ' l * I) *
      kk (((4 * W.ι i : ℝ) : ℂ) + θf s θ' l * I)) = gD W i e₂ θ' := by
    intro θ'
    rw [gD, ← (eθ s).prod_comp]
    simp only [θf_apply]
    rfl
  have hint : ∀ κ ∈ Fintype.piFinset (fun _ : Fin (∑ j, ms j) => P),
      Integrable (fun θ' : Fin s.card → ℝ => gD W i e₂ θ' * ∫ t in Set.univ.pi fun a => rng W c i (κ a),
          innerPairFactors W ms (fun a => pt W i M (κ a) (t a)) * (∏ a, wt W c i (pt W i M (κ a) (t a))) *
            F (groupsOfFlatConfig ms (gv W i s (θf s θ')) fun a => pt W i M (κ a) (t a))) := by
    intro κ hκ
    have hκ' : ∀ a, κ a ∈ P := Fintype.mem_piFinset.1 hκ
    have e : (fun θ' : Fin s.card → ℝ => gD W i e₂ θ' * ∫ t in Set.univ.pi fun a => rng W c i (κ a),
          innerPairFactors W ms (fun a => pt W i M (κ a) (t a)) * (∏ a, wt W c i (pt W i M (κ a) (t a))) *
            F (groupsOfFlatConfig ms (gv W i s (θf s θ')) fun a => pt W i M (κ a) (t a))) =
        fun θ' => gD W i e₂ θ' * ∫ t,
          innerPairFactors W ms (fun a => pt W i M (κ a) (t a)) * (∏ a, wt W c i (pt W i M (κ a) (t a))) *
            F (groupsOfFlatConfig ms (gv W i s (θf s θ')) fun a => pt W i M (κ a) (t a)) ∂bm W c i κ :=
      funext fun θ' => by rw [box_int]; rfl
    rw [e]
    refine int_inner (integrable_gD W i e₂ hga s.card) ?_ (ae_mem_range_boxMeasure W c i κ) (C := Fb (∑ j, ms j) * K) ?_
    · have hθm : Measurable (θf s) := (MeasurableEquiv.piCongrLeft (fun _ : s => ℝ) (eθ s)).measurable
      have hF2 : Measurable fun q : (Fin s.card → ℝ) × (Fin (∑ j, ms j) → ℝ) =>
          F (groupsOfFlatConfig ms (gv W i s (θf s q.1)) fun a => pt W i M (κ a) (q.2 a)) :=
        Measurable.comp (g := fun q : (s → ℝ) × (Fin (∑ j, ms j) → ℝ) =>
            F (groupsOfFlatConfig ms (gv W i s q.1) fun a => pt W i M (κ a) (q.2 a)))
          (f := fun q : (Fin s.card → ℝ) × (Fin (∑ j, ms j) → ℝ) => (θf s q.1, q.2))
          (hFm ms κ (fun a => (hy.mem _).1 (hκ' a))) ((hθm.comp measurable_fst).prodMk measurable_snd)
      have hI1 : Measurable fun q : (Fin s.card → ℝ) × (Fin (∑ j, ms j) → ℝ) =>
          innerPairFactors W ms (fun a => pt W i M (κ a) (q.2 a)) * (∏ a, wt W c i (pt W i M (κ a) (q.2 a))) :=
        (flat_meas W c i M hy ms κ hκ').comp measurable_snd
      exact hI1.mul hF2
    · intro θ' t ht
      rw [norm_mul]
      exact mul_le_mul (hFbd ms κ hκ' t ht) (hK ms κ _ t fun a => ⟨(hy.mem _).1 (hκ' a), ht a⟩)
        (norm_nonneg _) (hFb0 _)
  rw [cov]
  simp_rw [hfs, hg, Finset.mul_sum]
  rw [integral_finsetSum _ hint, Finset.mul_sum, Finset.mul_sum]
  rfl

end R1
end ArtinGaloisProofs.A6Nest
