import Gln.Functoriality.TensorProducts.SphericalComponent.AverageKernel
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac InducedModule.IsotypicModuleQuotient CompactSubgroupAverage
theorem ProductAverageKernel.mulSingle_mem_subgroup_pi {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] {C : ∀ i, Subgroup (G i)} {i : ι} {c : G i}
    (hc : c ∈ C i) : Pi.mulSingle i c ∈ Subgroup.pi Set.univ C := fun j _ => by
  by_cases e : j = i
  · subst e; simpa using hc
  · rw [Pi.mulSingle_eq_of_ne e]; exact (C j).one_mem
theorem productAveraging_holds : ProductAveraging := by
  intro ι _ _ G _ _ _ X _ _ τ T C hC hP hs hT
  have Ekill : ∀ z ∈ ProductAverageKernel.KilledByAverages τ T C Finset.univ, av τ hP z = 0 := by
    intro z hz
    have : ProductAverageKernel.KilledByAverages τ T C Finset.univ ≤ LinearMap.ker (av τ hP) := Submodule.span_le.2 (by
      rintro _ ⟨i, -, c, hc, Θ, hΘ, rfl⟩
      show av τ hP (τ (Pi.mulSingle i c) Θ - Θ) = 0
      rw [map_sub, av_apply_of_mem hP (hs hΘ) (ProductAverageKernel.mulSingle_mem_subgroup_pi hc), sub_self])
    exact this hz
  refine ⟨fun L s h1 Φ hΦ hL hE => ?_, fun h1 y => ?_⟩
  · by_contra hne
    have claim : ∀ A : Finset ι, ∃ y : ∀ i, G i, (∀ i ∈ A, y i ∈ s i) ∧ (∀ i ∉ A, y i = 1) ∧ ∃ Θ ∈ T, Θ ≠ 0 ∧
        (∀ i ∈ A, ∀ c ∈ C i, τ (Pi.mulSingle i c) Θ = Θ) ∧ (∀ i ∉ A, ∀ l ∈ L i, τ (Pi.mulSingle i l) Θ = Θ) ∧
        Θ - τ y Φ ∈ ProductAverageKernel.KilledByAverages τ T C A := by
      intro A
      induction A using Finset.induction_on with
      | empty => exact ⟨1, fun i h => absurd h (Finset.notMem_empty i), fun i _ => rfl, Φ, hΦ, hne,
          fun i h => absurd h (Finset.notMem_empty i), fun i _ => hL i, by simp⟩
      | insert j A hj ih =>
        obtain ⟨y, hy1, hy2, Θ, hΘ, h0, hfC, hfL, hN⟩ := ih
        have hx : ∃ x ∈ s j, av (τ.comp (MonoidHom.mulSingle G j)) (hC j) (τ (Pi.mulSingle j x) Θ) ≠ 0 := by
          by_contra hc; push Not at hc
          exact h0 (h1 j Θ hΘ (hfL j hj) hc)
        obtain ⟨x, hxs, hx0⟩ := hx
        set Θ' := av (τ.comp (MonoidHom.mulSingle G j)) (hC j) (τ (Pi.mulSingle j x) Θ) with hΘ'
        refine ⟨Pi.mulSingle j x * y, fun i hi => ?_, fun i hi => ?_, Θ', ?_, hx0, fun i hi c hc => ?_,
          fun i hi l hl => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · simp [hy2 _ hj, hxs]
          · have : i ≠ j := fun e => hj (e ▸ hi)
            simp [Pi.mulSingle_eq_of_ne this, hy1 i hi]
        · have : i ≠ j := fun e => hi (e ▸ Finset.mem_insert_self j A)
          simp [Pi.mulSingle_eq_of_ne this, hy2 i (fun h => hi (Finset.mem_insert_of_mem h))]
        · exact compactAverage_mem (A := T) (hC j) (ProductAverageKernel.le_smoothVectors_comp_mulSingle hs j (hT _ _ hΘ)) fun c _ => hT _ _ (hT _ _ hΘ)
        · by_cases hij : i = j
          · subst hij; exact apply_av_of_mem (τ := τ.comp (MonoidHom.mulSingle G _)) (hC _) _ hc
          · have hi' : i ∈ A := (Finset.mem_insert.1 hi).resolve_left hij
            rw [hΘ', ProductAverageKernel.av_mulSingle_comm_of_ne hs hT hij (hC j) c (hT _ _ hΘ), ProductAverageKernel.rep_mulSingle_comm hij, hfC i hi' c hc]
        · have hij : i ≠ j := fun e => hi (e ▸ Finset.mem_insert_self j A)
          rw [hΘ', ProductAverageKernel.av_mulSingle_comm_of_ne hs hT hij (hC j) l (hT _ _ hΘ), ProductAverageKernel.rep_mulSingle_comm hij,
            hfL i (fun h => hi (Finset.mem_insert_of_mem h)) l hl]
        · have e : Θ' - τ (Pi.mulSingle j x * y) Φ =
              (Θ' - τ (Pi.mulSingle j x) Θ) + τ (Pi.mulSingle j x) (Θ - τ y Φ) := by
            rw [map_mul, Module.End.mul_apply, map_sub]; abel
          rw [e]
          refine Submodule.add_mem _ (compactAverage_sub_mem (hC j) (ProductAverageKernel.le_smoothVectors_comp_mulSingle hs j (hT _ _ hΘ)) fun c hc => ?_)
            (ProductAverageKernel.killedByAverages_mono (Finset.subset_insert j A) (ProductAverageKernel.rep_mulSingle_mem_killedByAverages hT hj x hN))
          exact ProductAverageKernel.gen_mem (Finset.mem_insert_self j A) hc (hT _ _ hΘ)
    obtain ⟨y, hy1, -, Θ, hΘ, h0, hfC, -, hN⟩ := claim Finset.univ
    have fΘ := ProductAverageKernel.fix_pi (fun i c hc => hfC i (Finset.mem_univ i) c hc)
    have e2 : av τ hP (Θ - τ y Φ) = 0 := Ekill _ hN
    rw [map_sub, compactAverage_eq_self_of_fixed hP (hs hΘ) fΘ, hE y (fun i => hy1 i (Finset.mem_univ i)), sub_zero] at e2
    exact h0 e2
  · choose c hc using h1
    have claim : ∀ A : Finset ι, ∃ a : ℂ, ∀ Φ ∈ T, (∀ k ∈ Subgroup.pi Set.univ C, τ k Φ = Φ) →
        τ (fun i => if i ∈ A then y i else 1) Φ - a • Φ ∈ ProductAverageKernel.KilledByAverages τ T C A := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        refine ⟨1, fun Φ _ _ => ?_⟩
        have : (fun i => if i ∈ (∅ : Finset ι) then y i else 1) = 1 := funext fun i => by simp
        rw [this]; simp
      | insert j A hj ih =>
        obtain ⟨a, ha⟩ := ih
        refine ⟨c j (y j) * a, fun Φ hΦ hf => ?_⟩
        have e0 : (fun i => if i ∈ insert j A then y i else 1) =
            Pi.mulSingle j (y j) * fun i => if i ∈ A then y i else 1 := funext fun i => by
          by_cases e : i = j
          · subst e; simp [hj]
          · simp [e]
        have fj : ∀ k ∈ C j, τ (Pi.mulSingle j k) Φ = Φ := fun k hk => hf _ (ProductAverageKernel.mulSingle_mem_subgroup_pi hk)
        have e3 := hc j (y j) Φ hΦ fj
        have e : τ (fun i => if i ∈ insert j A then y i else 1) Φ - (c j (y j) * a) • Φ =
            τ (Pi.mulSingle j (y j)) (τ (fun i => if i ∈ A then y i else 1) Φ - a • Φ) +
            a • (τ (Pi.mulSingle j (y j)) Φ - av (τ.comp (MonoidHom.mulSingle G j)) (hC j) (τ (Pi.mulSingle j (y j)) Φ)) := by
          rw [e0, map_mul, Module.End.mul_apply, e3, map_sub, map_smul]; module
        rw [e]
        refine Submodule.add_mem _ (ProductAverageKernel.killedByAverages_mono (Finset.subset_insert j A) (ProductAverageKernel.rep_mulSingle_mem_killedByAverages hT hj _ (ha Φ hΦ hf))) ?_
        refine Submodule.smul_mem _ _ ?_
        rw [← neg_sub]
        refine Submodule.neg_mem _ (compactAverage_sub_mem (hC j) (ProductAverageKernel.le_smoothVectors_comp_mulSingle hs j (hT _ _ hΦ)) fun k hk => ?_)
        exact ProductAverageKernel.gen_mem (Finset.mem_insert_self j A) hk (hT _ _ hΦ)
    obtain ⟨a, ha⟩ := claim Finset.univ
    refine ⟨a, fun Φ hΦ hf => ?_⟩
    have e1 := Ekill _ (ha Φ hΦ hf)
    have e0 : (fun i => if i ∈ (Finset.univ : Finset ι) then y i else 1) = y := funext fun i => by simp
    rw [e0, map_sub, map_smul, compactAverage_eq_self_of_fixed hP (hs hΦ) hf, sub_eq_zero] at e1
    exact e1
end FontaineMazurTheory
