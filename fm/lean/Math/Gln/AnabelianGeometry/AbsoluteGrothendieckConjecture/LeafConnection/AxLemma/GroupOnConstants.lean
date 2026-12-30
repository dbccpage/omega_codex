import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.AxLemmaCompletion

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
open Polynomial
noncomputable section
set_option linter.style.haveILetI false

theorem ax_gal {CC S : Type} [Field CC] [Group S] [MulSemiringAction S CC]
    (L : IntermediateField (FixedPoints.subfield S CC) CC) [FiniteDimensional (FixedPoints.subfield S CC) L]
    [Normal (FixedPoints.subfield S CC) L] (e : L →ₐ[FixedPoints.subfield S CC] L) :
    ∃ s : S, ∀ l : L, s • (l : CC) = (e l : CC) := by
  let ρ0 : S →* (CC ≃ₐ[FixedPoints.subfield S CC] CC) :=
    { toFun := fun s => AlgEquiv.ofRingEquiv (f := MulSemiringAction.toRingEquiv S CC s) (fun r => r.2 s)
      map_one' := by ext x; simp
      map_mul' := fun s t => by ext x; exact mul_smul s t x }
  let ρ : S →* (L ≃ₐ[FixedPoints.subfield S CC] L) := (AlgEquiv.restrictNormalHom L).comp ρ0
  have hρ : ∀ (s : S) (l : L), ((ρ s l : L) : CC) = s • (l : CC) := fun s l =>
    AlgEquiv.restrictNormal_commutes (ρ0 s) L l
  let e' : L ≃ₐ[FixedPoints.subfield S CC] L := AlgEquiv.ofBijective e (Algebra.IsAlgebraic.algHom_bijective e)
  have hmem : e' ∈ IntermediateField.fixingSubgroup (IntermediateField.fixedField ρ.range) := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hK : (x : CC) ∈ FixedPoints.subfield S CC := fun s => by
      rw [← hρ s x, hx (ρ s) ⟨s, rfl⟩]
    exact e'.commutes ⟨x, hK⟩
  rw [IntermediateField.fixingSubgroup_fixedField] at hmem
  obtain ⟨s, hs⟩ := hmem
  exact ⟨s, fun l => by rw [← hρ s l, hs]; rfl⟩

theorem ax_abs {CC E S : Type} [Field CC] [IsAlgClosed CC] [Group S] [MulSemiringAction S CC]
    [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} (hp : p.Prime)
    (hpE : ‖(p : E)‖ = (p : ℝ)⁻¹) (κ : CC →+* E) (ψ : S → E →+* E) (K0 : Subfield E)
    (h0 : ∀ c : CC, (∀ s : S, s • c = c) → κ c ∈ K0) (hψ0 : ∀ s : S, ∀ x ∈ K0, ψ s x = x)
    (hψκ : ∀ (s : S) (c : CC), ψ s (κ c) = κ (s • c)) (T0 : Finset CC)
    (hT : ∀ t ∈ T0, IsIntegral (FixedPoints.subfield S CC) t) (z : E)
    (hz : z ∈ Subfield.closure ((K0 : Set E) ∪ κ '' T0)) (ε : ℝ) (hε : ∀ s : S, ‖ψ s z - z‖ ≤ ε) :
    ∃ y ∈ K0.topologicalClosure, ‖z - y‖ ≤ (p : ℝ) ^ 2 * ε := by
  classical
  set K := FixedPoints.subfield S CC with hK
  let Q : K[X] := ∏ t ∈ T0, minpoly K t
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun t ht => minpoly.monic (hT t ht)
  have hQs : (Q.map (algebraMap K CC)).Splits := IsAlgClosed.splits _
  let κK : K →+* K0 := (κ.comp K.subtype).codRestrict K0 fun c => h0 c c.2
  letI : Algebra K E := (κ.comp K.subtype).toAlgebra
  let κA : CC →ₐ[K] E := { κ with commutes' := fun _ => rfl }
  let f : K0[X] := Q.map κK
  have hfm : f.map (algebraMap K0 E) = Q.map (algebraMap K E) := by
    rw [Polynomial.map_map]; rfl
  have hfs : (f.map (algebraMap K0 E)).Splits := by
    have := hQs.map κ
    rw [Polynomial.map_map] at this
    rw [hfm]; exact this
  have hroot : f.rootSet E = κ '' Q.rootSet CC := by
    have h1 : f.rootSet E = Q.rootSet E := by
      simp only [rootSet_def, aroots_def, hfm]
    rw [h1]; exact (hQs.image_rootSet κA).symm
  have hf0 : f ≠ 0 := (hQm.map κK).ne_zero
  set D := Subring.closure ((K0 : Set E) ∪ f.rootSet E) with hD
  have hT0 : (T0 : Set CC) ⊆ Q.rootSet CC := fun t ht => by
    rw [mem_rootSet]
    refine ⟨hQm.ne_zero, ?_⟩
    rw [map_prod]
    exact Finset.prod_eq_zero ht (minpoly.aeval K t)
  have hzD : z ∈ D := by
    have h1 : z ∈ IntermediateField.adjoin K0 (f.rootSet E) := by
      refine (Subfield.closure_le (t := (IntermediateField.adjoin K0 (f.rootSet E)).toSubfield)).2 ?_ hz
      rintro x (hx | hx)
      · exact (IntermediateField.adjoin K0 (f.rootSet E)).algebraMap_mem ⟨x, hx⟩
      · exact IntermediateField.subset_adjoin _ _ (hroot ▸ Set.image_mono hT0 hx)
    have h2 : z ∈ Algebra.adjoin K0 (f.rootSet E) := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun x hx => ⟨f, hf0, (mem_rootSet.1 hx).2⟩)]
      exact h1
    have h3 : z ∈ (Algebra.adjoin K0 (f.rootSet E)).toSubring := h2
    rw [Algebra.adjoin_eq_ring_closure] at h3
    refine Subring.closure_mono (Set.union_subset_union_left _ ?_) h3
    rintro _ ⟨x, rfl⟩
    exact x.2
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxRing.ax_lemma_topologicalClosure hp hpE K0 f hfs z hzD ε fun τ hτ => ?_
  let L := IntermediateField.adjoin K (Q.rootSet CC)
  haveI : IsSplittingField K L Q := IntermediateField.adjoin_rootSet_isSplittingField hQs
  haveI : FiniteDimensional K L := IsSplittingField.finiteDimensional L Q
  haveI : Normal K L := Normal.of_isSplittingField Q
  have hLD : ∀ l ∈ L, κ l ∈ D := by
    intro l hl
    have h2 : l ∈ Algebra.adjoin K (Q.rootSet CC) := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun x hx => ⟨Q, hQm.ne_zero, (mem_rootSet.1 hx).2⟩)]
      exact hl
    induction h2 using Algebra.adjoin_induction with
    | mem x hx => exact Subring.subset_closure (Or.inr (hroot ▸ ⟨x, hx, rfl⟩))
    | algebraMap c => exact Subring.subset_closure (Or.inl (h0 c c.2))
    | add x y hx hy ihx ihy =>
      rw [map_add]
      exact D.add_mem (ihx (IntermediateField.algebra_adjoin_le_adjoin _ _ hx))
        (ihy (IntermediateField.algebra_adjoin_le_adjoin _ _ hy))
    | mul x y hx hy ihx ihy =>
      rw [map_mul]
      exact D.mul_mem (ihx (IntermediateField.algebra_adjoin_le_adjoin _ _ hx))
        (ihy (IntermediateField.algebra_adjoin_le_adjoin _ _ hy))
  let κL : L →+* E := κ.comp (algebraMap L CC)
  letI : Algebra L E := κL.toAlgebra
  haveI : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ0 : L →+* E := D.subtype.comp (τ.comp (κL.codRestrict D fun l => hLD l l.2))
  let φ : L →ₐ[K] E := { φ0 with commutes' := fun c => congrArg Subtype.val (hτ (κ c) (h0 c c.2)) }
  obtain ⟨s, hs⟩ := ax_gal L (φ.restrictNormal L)
  have hφ : ∀ l : L, (τ ⟨κ l, hLD l l.2⟩ : E) = κ (s • (l : CC)) := fun l => by
    rw [hs l]
    exact (AlgHom.restrictNormal_commutes φ L l).symm
  have key : ∀ d (hd : d ∈ D), (τ ⟨d, hd⟩ : E) = ψ s d := by
    intro d hd
    induction hd using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact (congrArg Subtype.val (hτ x hx)).trans (hψ0 s x hx).symm
      · have hx' : x ∈ κ '' Q.rootSet CC := hroot ▸ hx
        obtain ⟨l, hl, rfl⟩ := hx'
        exact (hφ ⟨l, IntermediateField.subset_adjoin _ _ hl⟩).trans (hψκ s l).symm
    | zero => exact (congrArg Subtype.val (map_zero τ)).trans (map_zero (ψ s)).symm
    | one => exact (congrArg Subtype.val (map_one τ)).trans (map_one (ψ s)).symm
    | add x y hx hy ihx ihy =>
      rw [map_add, ← ihx, ← ihy]
      exact congrArg Subtype.val (map_add τ ⟨x, hx⟩ ⟨y, hy⟩)
    | neg x hx ihx =>
      rw [map_neg, ← ihx]
      exact congrArg Subtype.val (map_neg τ ⟨x, hx⟩)
    | mul x y hx hy ihx ihy =>
      rw [map_mul, ← ihx, ← ihy]
      exact congrArg Subtype.val (map_mul τ ⟨x, hx⟩ ⟨y, hy⟩)
  rw [key z hzD]
  exact hε s

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
