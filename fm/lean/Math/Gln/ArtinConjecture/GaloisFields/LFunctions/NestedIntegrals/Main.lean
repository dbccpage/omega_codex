import Gln.ArtinConjecture.GaloisFields.LFunctions.NestedIntegrals.SumOverKinds
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly ArtinGaloisProofs.A6Nest

theorem ArtinGalois.NestingAssembly.nest_holds : ArtinGalois.NestingAssembly.Nest := by
  unfold ArtinGalois.NestingAssembly.Nest
  intro B c W hax i M e₂ hT hkk hfin hwb hpb hwm hpm r s F hFv hFm hFb
  have hmem : ∀ κ, κ ∈ hfin.toFinset ↔ IsAdmissibleKind W c i M κ := fun κ => by
    rw [Set.Finite.mem_toFinset]; rfl
  have hy : Hy W c i M hfin.toFinset := by
    refine ⟨hmem, ?_, ?_, fun κ hκ => hwm κ ((hmem κ).1 hκ), fun κ hκ κ' hκ' => hpm κ κ' ((hmem _).1 hκ) ((hmem _).1 hκ')⟩
    · obtain ⟨K, hK⟩ := hwb
      exact ⟨K, fun κ hκ t ht => hK κ ((hmem κ).1 hκ) t ht⟩
    · obtain ⟨K, hK⟩ := hpb
      exact ⟨K, fun κ hκ κ' hκ' t ht t' ht' => hK κ κ' ((hmem _).1 hκ) ((hmem _).1 hκ') t ht t' ht'⟩
  have hga : Integrable (ga W i e₂) := by
    have hpos : 0 < W.T i ^ e₂ := Real.rpow_pos_of_pos hT e₂
    unfold ga
    refine hkk.bdd_mul (c := (W.T i ^ e₂) ^ (4 * W.ι i)) ?_ ?_
    · exact (Continuous.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.2 hpos.ne'))).aestronglyMeasurable
    · refine ae_of_all _ fun θ => ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
  have baseM : ∀ d ∈ Fintype.piFinset (fun _ : Fin (s.card + 1) => LL c hfin.toFinset),
      Measurable fun q : (Fin s.card → ℝ) × ((j : Fin (s.card + 1)) → Fin (d j).1 → ℝ) =>
        F ((0, l1 W i M (d 0).2 (q.2 0)) :: gsD W i M q.1 (Fin.tail d) (Fin.tail q.2)) := by
    intro d hd
    have hp : ∀ a, IsAdmissibleKind W c i M (κf d a) := fun a => (hmem _).1 (kind_mem_of_mem_levels c (Fintype.mem_piFinset.1 hd _) _)
    have hθm : Measurable (θf s) := (MeasurableEquiv.piCongrLeft (fun _ : s => ℝ) (eθ s)).measurable
    have htm : Measurable (tf d) := (eqv d).measurable
    have h1 := Measurable.comp (g := fun q : (s → ℝ) × (Fin (∑ j, blockSizes d j) → ℝ) =>
        F (groupsOfFlatConfig (blockSizes d) (gv W i s q.1) fun a => pt W i M (κf d a) (q.2 a)))
      (f := fun q : (Fin s.card → ℝ) × ((j : Fin (s.card + 1)) → Fin (d j).1 → ℝ) => (θf s q.1, tf d q.2))
      (hFm (blockSizes d) (κf d) hp) ((hθm.comp measurable_fst).prodMk (htm.comp measurable_snd))
    have e : (fun q : (Fin s.card → ℝ) × ((j : Fin (s.card + 1)) → Fin (d j).1 → ℝ) =>
        F ((0, l1 W i M (d 0).2 (q.2 0)) :: gsD W i M q.1 (Fin.tail d) (Fin.tail q.2))) =
        (fun q : (s → ℝ) × (Fin (∑ j, blockSizes d j) → ℝ) =>
          F (groupsOfFlatConfig (blockSizes d) (gv W i s q.1) fun a => pt W i M (κf d a) (q.2 a))) ∘
        (fun q : (Fin s.card → ℝ) × ((j : Fin (s.card + 1)) → Fin (d j).1 → ℝ) => (θf s q.1, tf d q.2)) := by
      funext q
      simp only [Function.comp_apply]
      rw [flattened_groups_eq_cons]
    rw [e]
    exact h1
  have baseB : ∃ K, ∀ d ∈ Fintype.piFinset (fun _ : Fin (s.card + 1) => LL c hfin.toFinset),
      ∀ (θ' : Fin s.card → ℝ) (t : (j : Fin (s.card + 1)) → Fin (d j).1 → ℝ),
      (∀ j a, t j a ∈ rng W c i ((d j).2 a)) →
        ‖F ((0, l1 W i M (d 0).2 (t 0)) :: gsD W i M θ' (Fin.tail d) (Fin.tail t))‖ ≤ K := by
    obtain ⟨K, hK⟩ := hFb
    refine ⟨K, fun d hd θ' t ht => ?_⟩
    have := hK (blockSizes d) (κf d) (θf s θ') (tf d t) fun a =>
      ⟨(hmem _).1 (kind_mem_of_mem_levels c (Fintype.mem_piFinset.1 hd _) _), ht _ _⟩
    rwa [flattened_groups_eq_cons] at this
  obtain ⟨K, hK⟩ := baseB
  have hA : nu' W c i M (fun l => aux' W c i e₂ M s.card fun gs => F ((0, l.flatMap kindPointMembers) :: gs)) =
      nuQ W c i M hfin.toFinset (fun l => DD W c i M e₂ hfin.toFinset s.card (fun gs => F ((0, l) :: gs))) := by
    refine (nu_eq W c i M hmem (fun l => aux' W c i e₂ M s.card fun gs => F ((0, l) :: gs)) ?_).trans ?_
    · intro l hl
      have : (fun gs => F ((0, l) :: gs)) = fun _ => 0 :=
        funext fun gs => hFv _ (by rw [groupRank_cons]; simp only; omega)
      simp only [this, aux_zero]
    · refine levelSum_congr W c i M fun d₀ hd₀ t₀ ht₀ => recursion_eq_nestedIntegral W c i M hy e₂ hga s.card _ ⟨?_, ?_, ?_⟩
      · intro gs hgs; exact hFv _ (by rw [groupRank_cons]; omega)
      · intro d' hd'
        exact (baseM (Fin.cons d₀ d') (mem_cons c hd₀ hd')).comp
          (f := fun q : (Fin s.card → ℝ) × ((j : Fin s.card) → Fin (d' j).1 → ℝ) =>
            (q.1, (Fin.cons t₀ q.2 : (j : Fin (s.card + 1)) → Fin ((Fin.cons d₀ d' : Fin (s.card + 1) → KindTuple B) j).1 → ℝ)))
          (measurable_fst.prodMk (measurable_cons.comp (measurable_const.prodMk measurable_snd)))
      · exact ⟨K, fun d' hd' θ t ht => hK _ (mem_cons c hd₀ hd') θ (Fin.cons t₀ t) (box_cons W c i ht₀ ht)⟩
  rw [hA]
  refine (core W c i M hy e₂ hga (fun l gs => F ((0, l) :: gs)) ?_ ?_).trans ?_
  · intro d₀ hd₀ d' hd'
    exact (baseM (Fin.cons d₀ d') (mem_cons c hd₀ hd')).comp
      (f := fun p : (Fin d₀.1 → ℝ) × (Fin s.card → ℝ) × ((j : Fin s.card) → Fin (d' j).1 → ℝ) =>
        (p.2.1, (Fin.cons p.1 p.2.2 : (j : Fin (s.card + 1)) → Fin ((Fin.cons d₀ d' : Fin (s.card + 1) → KindTuple B) j).1 → ℝ)))
      (measurable_snd.fst.prodMk (measurable_cons.comp (measurable_fst.prodMk measurable_snd.snd)))
  · exact ⟨K, fun d₀ hd₀ d' hd' t₀ θ t' h₀ h' => hK _ (mem_cons c hd₀ hd') θ (Fin.cons t₀ t') (box_cons W c i h₀ h')⟩
  refine (Finset.sum_congr rfl fun d _ => R3 W c i M e₂ s F d).trans ?_
  refine (R2 c hfin.toFinset (FlattenedNestedIntegral W c i M e₂ s F)).trans ?_
  exact Finset.sum_congr rfl fun ms _ => (R1 W c i M hy e₂ hga s F hFv hFm hFb ms).symm
