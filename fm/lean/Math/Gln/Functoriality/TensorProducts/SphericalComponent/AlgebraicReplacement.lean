import Gln.Functoriality.TensorProducts.SphericalComponent.MaximalSubmodule
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac InducedModule.IsotypicModuleQuotient CompactSubgroupAverage AutomorphicRepComparison.ScalarSubquotient AveragedMaximalSubmodule
theorem abstractComponentReplacement_holds : AbstractComponentReplacement := by
  intro G X _ _ _ _ _ τ O I V₀ V₁ C L hC hL ι _ β hI hIi hOI hLI hc hV1 hirr hf hFD hβ hinj hsc
  classical
  obtain ⟨f, hf1, hf0, hfL⟩ := hf
  obtain ⟨s, hs⟩ := hFD
  obtain ⟨sV0, sV1, hlt, hmax⟩ := hirr
  have s0 := stable_union_range_iff.1 sV0
  have s1 := stable_union_range_iff.1 sV1
  have V0I : V₀ ≤ I := hlt.le.trans hV1
  have sFix : ∀ {V : Submodule ℂ X}, Stab O V → V ≤ I → Stab O (V ⊓ fx τ L) := fun {V} hV hVI φ hφ A hA =>
    ⟨hV φ hφ.1 A hA, fun l hl => by rw [← hc A hA l φ (hVI hφ.1), hφ.2 l hl]⟩
  have fM : f ∈ V₁ ⊓ fx τ L := ⟨hf1, hfL⟩
  have avM : ∀ g, ∀ φ ∈ V₁, av τ hL (τ g φ) ∈ V₁ ⊓ fx τ L := fun g φ hφ =>
    ⟨compactAverage_mem (A := V₁) hL (hI (hV1 (s1.2 g φ hφ))) (fun c _ => s1.2 c _ (s1.2 g φ hφ)), fun l hl => apply_av_of_mem hL _ hl⟩
  have gen : ∀ U, Stab O U → V₀ ⊓ fx τ L ≤ U → U ≤ V₁ ⊓ fx τ L →
      (∀ y ∈ s.image fun x => av τ hL (τ x f), y ∈ U) → U = V₁ ⊓ fx τ L := by
    intro U hU h0 h1 hS
    have hUd := stab_Ud hI hIi hOI hLI hc hL sV1 hV1 hU
    have le0 := le_translatesAverageInto hI hIi hL sV0 V0I hlt.le h0
    have fU : f ∈ TranslatesAverageInto τ hL V₁ U := mem_translatesAverageInto.2 ⟨hf1, fun g => by
      obtain ⟨c, hc'⟩ := hs g
      rw [hc' f (hV1 hf1) hfL]
      exact U.sum_mem fun x hx => U.smul_mem _ (hS _ (Finset.mem_image_of_mem _ hx))⟩
    rcases hmax _ hUd le0 Ud_le_left with e | e
    · exact absurd (by rw [← e]; exact fU) hf0
    · refine le_antisymm h1 fun φ hφ => ?_
      have h2 : φ ∈ TranslatesAverageInto τ hL V₁ U := by rw [e]; exact hφ.1
      have := (mem_translatesAverageInto.1 h2).2 1
      rwa [map_one, Module.End.one_apply, compactAverage_eq_self_of_fixed hL (hI (hV1 hφ.1)) hφ.2] at this
  have hne : V₀ ⊓ fx τ L ≠ V₁ ⊓ fx τ L := fun e => hf0 (by
    have : f ∈ V₀ ⊓ fx τ L := by rw [e]; exact fM
    exact this.1)
  obtain ⟨N, hN0, hNirr⟩ := zorn_rel (sFix s0.1 V0I) (sFix s1.1 hV1) (inf_le_inf_right _ hlt.le)
    (s.image fun x => av τ hL (τ x f)) (fun y hy => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy; exact avM x f hf1) hne gen
  have T1 : ∀ φ ∈ V₁, φ ∉ V₀ → ∃ g, av τ hL (τ g φ) ∉ N := by
    intro φ hφ hφ0
    by_contra hcon; push Not at hcon
    have hUd := stab_Ud hI hIi hOI hLI hc hL sV1 hV1 hNirr.1
    have le0 := le_translatesAverageInto hI hIi hL sV0 V0I hlt.le hN0
    rcases hmax _ hUd le0 Ud_le_left with e | e
    · exact hφ0 (by rw [← e]; exact mem_translatesAverageInto.2 ⟨hφ, hcon⟩)
    · apply hNirr.2.2.1.not_ge
      intro ψ hψ
      have h2 : ψ ∈ TranslatesAverageInto τ hL V₁ N := by rw [e]; exact hψ.1
      have := (mem_translatesAverageInto.1 h2).2 1
      rwa [map_one, Module.End.one_apply, compactAverage_eq_self_of_fixed hL (hI (hV1 hψ.1)) hψ.2] at this
  have lineM : Line O (V₁ ⊓ fx τ L) := hLI.mono (inf_le_left.trans hV1)
  obtain ⟨t, Y₀, Y₁, ⟨hY, T', hT'1, hT'2⟩, hY1⟩ := (AutomorphicRepComparison.V.alg X O N (V₁ ⊓ fx τ L) hNirr).2.2.2.2.2 ι β lineM
    (fun s A hA φ hφ => (hβ s φ (hV1 hφ.1)).2.2 A hA) (fun φ hφ => ⟨Set.toFinite _, fun h => hinj φ (hV1 hφ.1) hφ.2 h⟩)
  have Y1I : ∀ y ∈ Y₁, y ∈ I ∧ ∀ k ∈ C, τ k y = y := fun y hy => by
    obtain ⟨φ, hφ, rfl⟩ := hY1 hy
    exact ⟨(hβ t φ (hV1 hφ.1)).1, (hβ t φ (hV1 hφ.1)).2.1⟩
  have Y01 : Y₀ ≤ Y₁ := hY.2.2.1.le
  have T'Y : ∀ φ ∈ V₁ ⊓ fx τ L, T' φ ∈ Y₁ := fun φ hφ => hT'1 ▸ Submodule.mem_sup_left ⟨φ, hφ, rfl⟩
  set V₁' := Submodule.span ℂ {x | ∃ g, ∃ y ∈ Y₁, x = τ g y} with hV₁'
  have gY : ∀ g, ∀ y ∈ Y₁, τ g y ∈ V₁' := fun g y hy => Submodule.subset_span ⟨g, y, hy, rfl⟩
  have Y1V : Y₁ ≤ V₁' := fun y hy => by simpa using gY 1 y hy
  have V1I : V₁' ≤ I := Submodule.span_le.2 (by rintro _ ⟨g, y, hy, rfl⟩; exact hIi g y (Y1I y hy).1)
  have sV1' : Stab (O ∪ Set.range fun g x => τ g x) V₁' := by
    refine stable_union_range_iff.2 ⟨fun φ hφ A hA => ?_, fun g φ hφ => ?_⟩
    · obtain ⟨Λ, hΛ⟩ := (show LinOn I A from ⟨(hLI A hA).1, fun c a _ => (hLI A hA).2 c a⟩).ext
      have : V₁' ≤ V₁'.comap Λ := Submodule.span_le.2 (by
        rintro _ ⟨g, y, hy, rfl⟩
        show Λ (τ g y) ∈ V₁'
        rw [hΛ _ (hIi g y (Y1I y hy).1), hc A hA g y (Y1I y hy).1]
        exact gY g _ (hY.2.1 y hy A hA))
      rw [← hΛ φ (V1I hφ)]; exact this hφ
    · have : V₁' ≤ V₁'.comap (τ g) := Submodule.span_le.2 (by
        rintro _ ⟨g', y, hy, rfl⟩
        show τ g (τ g' y) ∈ V₁'
        rw [← Module.End.mul_apply, ← map_mul]; exact gY _ y hy)
      exact this hφ
  have avY : ∀ g, ∀ φ ∈ V₁', av τ hC (τ g φ) ∈ Y₁ := fun g φ hφ => by
    have : V₁' ≤ Y₁.comap (av τ hC ∘ₗ τ g) := Submodule.span_le.2 (by
      rintro _ ⟨g', y, hy, rfl⟩
      show av τ hC (τ g (τ g' y)) ∈ Y₁
      rw [show τ g (τ g' y) = τ (g * g') y by rw [map_mul, Module.End.mul_apply]]
      obtain ⟨c, e⟩ := hsc (g * g') y (Y1I y hy).1 (Y1I y hy).2
      rw [e]; exact Y₁.smul_mem _ hy)
    exact this hφ
  set V₀' := TranslatesAverageInto τ hC V₁' Y₀ with hV₀'
  have sV0' : Stab (O ∪ Set.range fun g x => τ g x) V₀' := stab_Ud hI hIi hOI hLI hc hC sV1' V1I hY.1
  have Y0V : Y₀ ≤ V₀' := fun y hy => mem_translatesAverageInto.2 ⟨Y1V (Y01 hy), fun g => by
    obtain ⟨c, e⟩ := hsc g y (Y1I y (Y01 hy)).1 (Y1I y (Y01 hy)).2
    rw [e]; exact Y₀.smul_mem _ hy⟩
  have notV0' : ∀ y ∈ Y₁, y ∉ Y₀ → y ∉ V₀' := fun y hy h0 h => h0 (by
    have := (mem_translatesAverageInto.1 h).2 1
    rwa [map_one, Module.End.one_apply, compactAverage_eq_self_of_fixed hC (hI (Y1I y hy).1) (Y1I y hy).2] at this)
  obtain ⟨y₀, hy₀1, hy₀0⟩ := SetLike.exists_of_lt hY.2.2.1
  refine ⟨V₀', V₁', V1I, ⟨sV0', sV1', lt_of_le_of_ne Ud_le_left fun e => notV0' y₀ hy₀1 hy₀0 (by rw [e]; exact Y1V hy₀1),
    fun U hU h1 h2 => ?_⟩, ⟨y₀, Y1V hy₀1, notV0' y₀ hy₀1 hy₀0, (Y1I y₀ hy₀1).2⟩, fun φ hφ hφ0 => ?_⟩
  · by_cases hle : U ≤ V₀'
    · exact .inl (le_antisymm hle h1)
    · right
      obtain ⟨φ, hφU, hφ0⟩ := SetLike.not_le_iff_exists.1 hle
      have hφ1 := h2 hφU
      obtain ⟨g, hg⟩ : ∃ g, av τ hC (τ g φ) ∉ Y₀ := by
        by_contra hcon; push Not at hcon; exact hφ0 (mem_translatesAverageInto.2 ⟨hφ1, hcon⟩)
      have sU := stable_union_range_iff.1 hU
      have zU : av τ hC (τ g φ) ∈ U :=
        compactAverage_mem (A := U) hC (hI (hIi g φ (V1I hφ1))) fun c _ => sU.2 c _ (sU.2 g φ hφU)
      have e := hY.2.2.2 (U ⊓ Y₁) (fun ψ hψ A hA => ⟨sU.1 ψ hψ.1 A hA, hY.2.1 ψ hψ.2 A hA⟩)
        (le_inf (Y0V.trans h1) Y01) inf_le_right
      rcases e with e | e
      · exact absurd (by rw [← e]; exact ⟨zU, avY g φ hφ1⟩) hg
      · refine le_antisymm h2 (Submodule.span_le.2 ?_)
        rintro _ ⟨g', y, hy, rfl⟩
        have : y ∈ U ⊓ Y₁ := by rw [e]; exact hy
        have : y ∈ U := this.1
        exact sU.2 g' y this
  · obtain ⟨g, hg⟩ := T1 φ hφ hφ0
    refine ⟨T' ∘ₗ (av τ hL ∘ₗ τ g), fun h => ?_, fun f' hf' => ⟨?_, fun h0 => ?_, fun A hA => ?_⟩⟩
    · have m := avM g φ hφ
      have h1 : T' (av τ hL (τ g φ)) ∈ Y₁ := T'Y _ m
      exact notV0' _ h1 (fun h' => hg ((hT'2 _ m).1.1 h')) h
    · exact Y1V (T'Y _ (avM g f' hf'))
    · have m := avM g f' hf'
      refine Y0V ((hT'2 _ m).1.2 (hN0 ⟨?_, m.2⟩))
      exact compactAverage_mem (A := V₀) hL (hI (hV1 (s1.2 g f' hf'))) (fun c _ => s0.2 c _ (s0.2 g f' h0))
    · have m := avM g f' hf'
      have e : av τ hL (τ g (A f')) = A (av τ hL (τ g f')) := by
        rw [← hc A hA g f' (hV1 hf'), av_comm_of_mem_operators hI hIi hOI hLI hc hL hA (hIi g f' (hV1 hf'))]
      show T' (av τ hL (τ g (A f'))) - A (T' (av τ hL (τ g f'))) ∈ V₀'
      rw [e]; exact Y0V ((hT'2 _ m).2 A hA)
end FontaineMazurTheory
