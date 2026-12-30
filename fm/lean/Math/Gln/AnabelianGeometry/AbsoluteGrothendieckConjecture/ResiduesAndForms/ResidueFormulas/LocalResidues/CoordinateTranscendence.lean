import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PlacesComparisonStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Constants

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem mem_algebraicClosure_of_isAlgebraic_of_le {F0 Ω : Type} [Field F0] [Field Ω] [Algebra F0 Ω] (S : Type) [Field S]
    [Algebra S Ω] (hS : ∀ s : S, algebraMap S Ω s ∈ algebraicClosure F0 Ω) (z : Ω)
    (hz : IsAlgebraic S z) : z ∈ algebraicClosure F0 Ω := by
  obtain ⟨p, hp0, hp⟩ := hz
  let ι : S →+* algebraicClosure F0 Ω :=
    RingHom.codRestrict (algebraMap S Ω) (algebraicClosure F0 Ω) hS
  have hC : IsAlgebraic (algebraicClosure F0 Ω) z := by
    refine ⟨p.map ι, (Polynomial.map_ne_zero_iff ι.injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.aeval_def] at hp
    exact hp
  exact mem_algebraicClosure_iff.mpr (hC.restrictScalars F0)

theorem transcendental_coordinate_omitVarAlgClosure (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
    (D' : Fin (d + 1) → Derivation ℤ HH HH) {Y : Type} [Fintype Y] (u : Y → Fin (d + 1) → HH)
    (M : Y → HH) {Γ : Type} [Fintype Γ] (x : Γ → Fin (d + 1) → K)
    (h : isHyperplaneMomentData K d HH D' u M x) [Algebra K HH]
    (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (a : Fin (d + 1)) (y : Y) (b i : Fin (d + 1))
    (hi : D' i (u y b) ≠ 0) :
    Transcendental (omitVarAlgClosure K d HH Ω k a) (algebraMap HH Ω (u y b)) := by
  classical
  have : CharZero (GaussCompletion K d) :=
    (RingHom.charZero_iff (gaussCompletionConst K d).injective).mp inferInstance
  have : CharZero HH :=
    charZero_of_injective_algebraMap (algebraMap (GaussCompletion K d) HH).injective
  set E : Subfield HH := Subfield.closure
    (Set.range (extensionConstHom K d HH) ∪ (extensionVar K d HH) '' {l | l ≠ a}) with hE
  have hDE : ∀ c ∈ E, D' a c = 0 := by
    have hle : E ≤ derivationConstantsSubfield (D' a) := by
      rw [hE, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨l, hl, rfl⟩)
      · show D' a (extensionConstHom K d HH c) = 0
        rw [extensionConstHom, RingHom.comp_apply, h.1, gaussCompletionPderiv_κ, map_zero]
      · show D' a (extensionVar K d HH l) = 0
        rw [extensionVar, h.1, gaussCompletionPderiv_th, if_neg hl, map_zero]
    exact fun c hc => hle hc
  let _ : Algebra E Ω := ((algebraMap HH Ω).comp E.subtype).toAlgebra
  have hEC : ∀ e : E, algebraMap E Ω e ∈ algebraicClosure E Ω := fun e =>
    IntermediateField.algebraMap_mem _ e
  have hKC : ∀ c : K, algebraMap K Ω c ∈ algebraicClosure E Ω := by
    intro c
    have hc : extensionConstHom K d HH c ∈ E := Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
    rw [hKΩ, hKH]
    exact hEC ⟨_, hc⟩
  have hkC : ∀ c : k, algebraMap k Ω c ∈ algebraicClosure E Ω := fun c =>
    mem_algebraicClosure_of_isAlgebraic_of_le K hKC _ ((hk.isAlgebraic c).algebraMap)
  have hθC : ∀ l, l ≠ a → algebraMap HH Ω (extensionVar K d HH l) ∈ algebraicClosure E Ω := by
    intro l hl
    have hc : extensionVar K d HH l ∈ E := Subfield.subset_closure (Or.inr ⟨l, hl, rfl⟩)
    exact hEC ⟨_, hc⟩
  let Dk : IntermediateField k Ω :=
    { (algebraicClosure E Ω).toSubfield with algebraMap_mem' := hkC }
  have hL0 : omitVarAdjoinField K d HH Ω k a ≤ Dk := by
    rw [omitVarAdjoinField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    exact hθC l.1 l.2
  have hL0C : ∀ s : omitVarAdjoinField K d HH Ω k a,
      algebraMap (omitVarAdjoinField K d HH Ω k a) Ω s ∈ algebraicClosure E Ω := fun s => hL0 s.2
  have hkaC : ∀ s : omitVarAlgClosure K d HH Ω k a,
      algebraMap (omitVarAlgClosure K d HH Ω k a) Ω s ∈ algebraicClosure E Ω := by
    intro s
    have hs : (s : Ω) ∈ algebraicClosure (omitVarAdjoinField K d HH Ω k a) Ω := s.2
    exact mem_algebraicClosure_of_isAlgebraic_of_le _ hL0C _ (mem_algebraicClosure_iff.mp hs)
  intro halg
  have hu : algebraMap HH Ω (u y b) ∈ algebraicClosure E Ω := mem_algebraicClosure_of_isAlgebraic_of_le _ hkaC _ halg
  rw [mem_algebraicClosure_iff] at hu
  obtain ⟨p, hp0, hp⟩ := hu
  have hEalg : IsAlgebraic E (u y b) := by
    refine ⟨p, hp0, ?_⟩
    apply (algebraMap HH Ω).injective
    rw [map_zero, ← hp, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hint := hEalg.isIntegral
  have hsep : (minpoly E (u y b)).Separable := (minpoly.irreducible hint).separable
  have hm := minpoly.aeval E (u y b)
  have hm' := hsep.aeval_derivative_ne_zero hm
  have hD := derivation_aeval_of_kills_subfield E (D' a) hDE (u y b) (minpoly E (u y b))
  rw [hm, map_zero] at hD
  have hDa : D' a (u y b) = 0 := (mul_eq_zero.mp hD.symm).resolve_left hm'
  have e := h.2.2.2.2.2.2.2.1 y i b a
  rw [hDa, zero_mul] at e
  exact hi ((mul_eq_zero.mp e).resolve_right (h.2.2.2.1 y a))

theorem coordinateTranscendence_holds : coordinateTranscendence := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h _ hKH Ω _ _ _ _ hKΩ k _ _ _ _ _ hk a y b i hi
  exact transcendental_coordinate_omitVarAlgClosure K d HH D' u M x h hKH Ω hKΩ k hk a y b i hi

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
