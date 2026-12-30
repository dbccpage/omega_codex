import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.CharacteristicPolynomial.StableLatticeDecay

namespace AbsoluteGrothendieck.DifferentialModuleFamily
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem exists_stable_finite_lattice (y : Point CC μ0 r) (x l : CC) (lam : ℝ) (hlam : 0 ≤ lam) (hl : lam < ‖l‖)
    (hμ : μ0 ≤ ‖l‖) (W : Submodule y.Ψ (Fin r → y.Ψ)) (hW : (W : Set (Fin r → y.Ψ)) = y.GrowthSpace₂ x lam)
    (hsh : ∀ w ∈ W, y.sh x w ∈ W) {d : ℕ} (e : Module.Basis (Fin d) y.Ψ W) :
    ∃ LL : Submodule (pointValuationRing₂ y) (Fin r → y.Ψ), Module.Finite (pointValuationRing₂ y) LL ∧ (∀ v ∈ LL, v ∈ W) ∧
      (∀ i, (e i : Fin r → y.Ψ) ∈ LL) ∧ ∀ v ∈ LL, normalisedShiftedNabla y x l v ∈ LL := by
  have hlpos : 0 < ‖l‖ := lt_of_le_of_lt hlam hl
  obtain ⟨c, hc, hball⟩ := mem_span_basis_of_norm_small y W e
  have he : ∀ i, (e i : Fin r → y.Ψ) ∈ y.GrowthSpace₂ x lam := fun i => by rw [← hW]; exact (e i).2
  obtain ⟨N, hsmall⟩ := exists_norm_normalisedShiftedNabla_pow_le y x l lam hlam hl (fun i => (e i : Fin r → y.Ψ)) he c hc
  have hTkW := normalisedShiftedNabla_pow_mem y x l W hsh
  obtain ⟨gen, hgen⟩ : ∃ gen : Fin (N + 1) × Fin d → Fin r → y.Ψ,
      ∀ kj, gen kj = (normalisedShiftedNabla y x l ^ (kj.1 : ℕ)) (e kj.2 : Fin r → y.Ψ) := ⟨_, fun _ => rfl⟩
  have gen_LL : ∀ kj, gen kj ∈ Submodule.span (pointValuationRing₂ y) (Set.range gen) :=
    fun kj => Submodule.subset_span ⟨kj, rfl⟩
  have e_LL : ∀ i, (e i : Fin r → y.Ψ) ∈ Submodule.span (pointValuationRing₂ y) (Set.range gen) := fun i => by
    have := gen_LL (0, i)
    rw [hgen] at this
    simpa using this
  have δO : ∀ a : pointValuationRing₂ y, l⁻¹ • y.D a.1 ∈ pointValuationRing₂ y := by
    intro a
    rw [mem_pointValuationRing_iff]
    refine (norm_inv_smul_derivation_le y l a.1).trans ?_
    have h1 : μ0 / ‖l‖ ≤ 1 := by rw [div_le_one hlpos]; exact hμ
    have h2 : ‖a.1‖ ≤ 1 := a.2
    exact mul_le_one₀ h1 (norm_nonneg _) h2
  refine ⟨Submodule.span (pointValuationRing₂ y) (Set.range gen), Module.Finite.span_of_finite _ (Set.finite_range _),
    ?_, e_LL, ?_⟩
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem v h => obtain ⟨kj, rfl⟩ := h; rw [hgen]; exact hTkW _ _ (e kj.2).2
    | zero => exact W.zero_mem
    | add u v _ _ hu hv => exact W.add_mem hu hv
    | smul a v _ hv => rw [pointValuationRing_smul_def]; exact W.smul_mem _ hv
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨⟨k, j⟩, rfl⟩ := h
      rw [hgen, ← Module.End.mul_apply, ← pow_succ']
      rcases Nat.lt_or_ge (k : ℕ) N with hk | hk
      · have := gen_LL (⟨k + 1, by omega⟩, j)
        rw [hgen] at this
        exact this
      · have hk' : (k : ℕ) = N := le_antisymm (Nat.lt_succ_iff.mp k.2) hk
        simp only [hk']
        refine (Submodule.span_le.mpr ?_) (hball _ (hTkW _ _ (e j).2) (hsmall j))
        rintro _ ⟨i, rfl⟩
        exact e_LL i
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul a v hv' hv =>
      rw [pointValuationRing_smul_def, normalisedShiftedNabla_smul]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ (⟨l⁻¹ • y.D a.1, δO a⟩ : pointValuationRing₂ y) hv'
      · exact Submodule.smul_mem _ a hv

theorem exists_charPoly_of_stable_growth_space (y : Point CC μ0 r) (x l : CC) (lam : ℝ) (hlam : 0 ≤ lam) (hl : lam < ‖l‖)
    (hμ : μ0 ≤ ‖l‖) (W : Submodule y.Ψ (Fin r → y.Ψ)) (hW : (W : Set (Fin r → y.Ψ)) = y.GrowthSpace₂ x lam)
    (hsh : ∀ w ∈ W, y.sh x w ∈ W) : ∃ P, y.IsGrowthSpaceCharPoly x lam l P := by
  classical
  have hl0 : l ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt hlam hl)
  have e := Module.finBasis y.Ψ W
  obtain ⟨LL, hfin, LL_W, e_LL, T_LL⟩ := exists_stable_finite_lattice y x l lam hlam hl hμ W hW hsh e
  have hfree := free_of_finite_pointValuationRing y LL
  set Bs := Module.Free.chooseBasis (pointValuationRing₂ y) LL
  set bb : Module.Free.ChooseBasisIndex (pointValuationRing₂ y) LL → (Fin r → y.Ψ) := fun i => (Bs i : Fin r → y.Ψ)
  have hliO : LinearIndependent (pointValuationRing₂ y) bb :=
    Bs.linearIndependent.map' LL.subtype (Submodule.ker_subtype _)
  have hli : LinearIndependent y.Ψ bb := (LinearIndependent.iff_fractionRing (pointValuationRing₂ y) y.Ψ).mp hliO
  have hspO : Submodule.span (pointValuationRing₂ y) (Set.range bb) = LL := by
    have : Set.range bb = LL.subtype '' Set.range Bs := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, Bs.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hsp : Submodule.span y.Ψ (Set.range bb) = W := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact LL_W _ (Bs i).2
    · intro w hw
      rw [eq_sum_equivFun_smul_basis y W e w hw]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have h1 : (e i : Fin r → y.Ψ) ∈ Submodule.span (pointValuationRing₂ y) (Set.range bb) := by
        rw [hspO]; exact e_LL i
      exact Submodule.span_le_restrictScalars (pointValuationRing₂ y) y.Ψ _ h1
  set φ := Fintype.equivFin (Module.Free.ChooseBasisIndex (pointValuationRing₂ y) LL)
  have hrange : Set.range (bb ∘ φ.symm) = Set.range bb := φ.symm.surjective.range_comp bb
  have hT_b : ∀ j, ∃ cf : Fin _ → pointValuationRing₂ y, ∑ i, cf i • (bb ∘ φ.symm) i = normalisedShiftedNabla y x l ((bb ∘ φ.symm) j) := by
    intro j
    have : normalisedShiftedNabla y x l ((bb ∘ φ.symm) j) ∈ Submodule.span (pointValuationRing₂ y) (Set.range (bb ∘ φ.symm)) := by
      rw [hrange, hspO]; exact T_LL _ (Bs _).2
    exact (Submodule.mem_span_range_iff_exists_fun (pointValuationRing₂ y)).mp this
  choose cf hcf using hT_b
  refine ⟨_, _, bb ∘ φ.symm, Matrix.of fun i j => (cf j i : y.Ψ),
    hli.comp _ φ.symm.injective, ?_, ?_, ?_, rfl⟩
  · rw [hrange, hsp, hW]
  · intro j
    rw [shifted_nabla_eq_smul_normalised y x l hl0, ← hcf j]
    rfl
  · intro i j; exact (cf j i).2

end
end AbsoluteGrothendieck.DifferentialModuleFamily
