import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F]

def procyclicConjugateUnion (c : F) : Set F :=
  (fun q : F × F => q.1 * q.2 * q.1⁻¹) '' (Set.univ ×ˢ ((Cyc c : Subgroup F) : Set F))

theorem isClosed_procyclicConjugateUnion (c : F) : IsClosed (procyclicConjugateUnion c) := by
  have hc : IsCompact ((Cyc c : Subgroup F) : Set F) :=
    (Subgroup.isClosed_topologicalClosure (Subgroup.zpowers c)).isCompact
  exact ((isCompact_univ.prod hc).image
    ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)).isClosed

theorem conjCyc_iff_mem_procyclicConjugateUnion {c x : F} (hx : MaxCyc x) : ConjCyc c x ↔ x ∈ procyclicConjugateUnion c := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 : x ∈ Cyc (t * c * t⁻¹) := ht ▸ self_mem_cyc₃ x
    have h2 := conj_mem_cyc_conj_of_mem₂ t⁻¹ h1
    have e : t⁻¹ * (t * c * t⁻¹) * t⁻¹⁻¹ = c := by group
    rw [e] at h2
    refine ⟨(t, t⁻¹ * x * t⁻¹⁻¹), Set.mk_mem_prod (Set.mem_univ _) h2, ?_⟩
    show t * (t⁻¹ * x * t⁻¹⁻¹) * t⁻¹ = x
    group
  · rintro ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
    have hle : Cyc (t * y * t⁻¹) ≤ Cyc (t * c * t⁻¹) := cyc_le_cyc_of_mem (conj_mem_cyc_conj_of_mem₂ t hy)
    exact ⟨t, le_antisymm hle (hx.2 _ hle)⟩
end

theorem boundedOrbitOpenStabiliser_holds : boundedOrbitOpenStabiliser p := by
  classical
  intro _ H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e hL c hc B hB
  have hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hG.2.1
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  let S : Subgroup H0 :=
    { carrier := {σ | ConjCyc c (ρ σ c)}
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one, MulAut.one_apply]
        exact conjCyc_refl₂ c
      mul_mem' := fun {σ τ} hσ hτ => by
        simp only [Set.mem_ofPred_eq, map_mul, MulAut.mul_apply] at hσ hτ ⊢
        exact conjCyc_trans hσ (conjCyc_action p hA σ hτ)
      inv_mem' := fun {σ} hσ => by
        simp only [Set.mem_ofPred_eq] at hσ ⊢
        have h := conjCyc_action p hA σ⁻¹ hσ
        rw [action_inv_apply_apply₂ p σ] at h
        exact conjCyc_symm₂ h }
  have hSK : ∀ σ : H0, σ ∈ S ↔ ρ σ c ∈ procyclicConjugateUnion c := fun σ =>
    conjCyc_iff_mem_procyclicConjugateUnion (maxCyc_action p hA σ hc)
  have hcont : Continuous fun σ : H0 => ρ σ c := hA.comp (continuous_id.prodMk continuous_const)
  have hScl : IsClosed (S : Set H0) := by
    have : (S : Set H0) = (fun σ : H0 => ρ σ c) ⁻¹' procyclicConjugateUnion c := by
      ext σ
      exact hSK σ
    rw [this]
    exact (isClosed_procyclicConjugateUnion c).preimage hcont
  let Q : ℕ → Prop := fun k =>
    ∃ τ : Fin k → H0, ∀ i j, i ≠ j → ¬ ConjCyc (ρ (τ i) c) (ρ (τ j) c)
  have hQ0 : Q 0 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  obtain ⟨τ, hτ⟩ : Q (Nat.findGreatest Q B) := Nat.findGreatest_spec (Nat.zero_le B) hQ0
  have hcov : ∀ σ : H0, ∃ i, ConjCyc (ρ (τ i) c) (ρ σ c) := by
    intro σ
    by_contra hno
    push Not at hno
    have hQ1 : Q (Nat.findGreatest Q B + 1) := by
      refine ⟨Fin.cons σ τ, ?_⟩
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact fun h => hno j' (conjCyc_symm₂ h)
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact hno i'
        | succ j' =>
          simp only [Fin.cons_succ]
          exact hτ i' j' (fun h => hij (by rw [h]))
    have hle : Nat.findGreatest Q B + 1 ≤ B := by
      obtain ⟨τ', hτ'⟩ := hQ1
      exact hB _ τ' hτ'
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle hQ1
  have hsurj : Function.Surjective
      (fun i : Fin (Nat.findGreatest Q B) => (QuotientGroup.mk (τ i) : H0 ⧸ S)) := by
    intro q
    refine QuotientGroup.induction_on q fun σ => ?_
    obtain ⟨i, hi⟩ := hcov σ
    refine ⟨i, QuotientGroup.eq.mpr ?_⟩
    show ConjCyc c (ρ ((τ i)⁻¹ * σ) c)
    have h := conjCyc_action p hA (τ i)⁻¹ hi
    rw [action_inv_apply_apply₂ p] at h
    rw [map_mul, MulAut.mul_apply]
    exact h
  have : Finite (H0 ⧸ S) := Finite.of_surjective _ hsurj
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hSo : IsOpen (S : Set H0) := S.isOpen_of_isClosed_of_finiteIndex hScl
  refine ⟨S.map H0.subtype, ?_, Subgroup.map_subtype_le S, ?_⟩
  · rw [Subgroup.coe_map]
    show IsOpen (Subtype.val '' (S : Set H0))
    exact hH0.isOpenEmbedding_subtypeVal.isOpenMap _ hSo
  · intro σ hσ
    exact (Subgroup.mem_map_iff_mem H0.subtype_injective (x := σ)).mp hσ

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
