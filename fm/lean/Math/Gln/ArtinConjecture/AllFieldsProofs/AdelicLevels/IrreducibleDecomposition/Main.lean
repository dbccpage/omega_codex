import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.IrreducibleComponentSpan
open NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open UnitaryBaseChange.UnitaryDescentAscent UnitaryBaseChange.AdelicMatching UnitaryBaseChange.InertHeckeOperators UnitaryBaseChange.LocC

section gen
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra k 𝔅] [StarRing 𝔅]
  [StarModule k 𝔅] [FiniteDimensional k 𝔅] (Z : Fr k n 𝔅) {M : Rp (FiniteAdelicUnitaryGroup₃ k 𝔅)} {N : Submodule ℂ M.Y}

theorem exists_pull {w : Pl k} (hw : w ∉ Z.SB) (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) : ∃ σ, Z.pull hw σ = ρ := by
  obtain ⟨Y, π⟩ := ρ
  refine ⟨⟨Y, π.comp (Units.map (Z.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom)⟩, ?_⟩
  show (⟨Y, _⟩ : Rp (LocalisedAlgebra 𝔅 w)ˣ) = ⟨Y, π⟩
  congr 1
  refine MonoidHom.ext fun x => ?_
  show π _ = π x
  congr 1
  ext
  simp

theorem exists_comp (hSB : Z.SB = ∅) (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) : ∃ σ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w),
    ∀ w (hw : w ∉ Z.SB), cP w ≠ w → IsSplitLocalComponent₂ M N w (Z.pull hw (σ w)) := by
  have e : ∀ w, ∃ σ : Rp (GLv (Fin (2 * n + 1)) w), ∀ hw : w ∉ Z.SB, cP w ≠ w → IsSplitLocalComponent₂ M N w (Z.pull hw σ) := fun w => by
    by_cases h : cP w ≠ w
    · obtain ⟨ρ, hρ⟩ := Up.g_ex Z hM hN h
      have hw : w ∉ Z.SB := by simp [hSB]
      obtain ⟨σ, rfl⟩ := exists_pull Z hw ρ
      exact ⟨σ, fun _ _ => hρ⟩
    · exact ⟨⟨ℂ, 1⟩, fun _ h' => (h h').elim⟩
  choose σ hσ using e
  exact ⟨σ, hσ⟩

theorem mem_inertMaximalCompact_iff {v : UnitaryLift.V k} (hv : ¬ UnitaryLift.Split v) (s : UnitaryLift.LocalOddUnitary n v) : s ∈ UnitaryLift.OddUnitaryIntegralPoints n v ↔ inG s ∈ IntegralLevelSubgroup n v := by
  rw [mem_integralLevelSubgroup_of_inert hv (UnitaryLift.chosenPlaceAbove₂ v), ev'_mem]
  constructor
  · intro h
    exact Subgroup.mem_iInf.1 h (UnitaryLift.chosenPlaceAbove₂ v)
  · intro h
    refine Subgroup.mem_iInf.2 fun u => ?_
    have e : u = UnitaryLift.chosenPlaceAbove₂ v := Subtype.ext (inert_eq hv u.2 (UnitaryLift.chosenPlaceAbove₂ v).2)
    subst e; exact h

theorem spherical_of_fixed_at_inert_places (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) {y : M.Y} (hy : y ∈ N) (y0 : y ≠ 0)
    (hfix : ∀ u : FiniteAdelicUnitaryGroup₃ k 𝔅, (∀ w, prW w u.1 ∈ Z.K w) → (∀ w, cP w ≠ w → prW w u.1 = 1) → M.π u y = y) :
    IsSphericalAtNonsplitPlaces Z M N := fun v hv => by
  obtain ⟨ρ, ho, -⟩ := Up.i_ex Z hM hN hv
  refine ⟨ρ, ho, Up.fixes_iff.2 (Up.fixedVectors_ne_bot_of_occurs (localSplitting_unitary_inert Z hv) hN hM ((localComponent_inert_iff_occurs Z hv M N ρ).1 ho) hy y0
    fun x hx => hfix _ (fun w => ?_) fun w hc => ?_)⟩
  · by_cases e : w ∈ v.1
    · rw [K_iff Z hv e, coe_iG_eq_iH_inG, prI_iH_eq_self]; exact (mem_inertMaximalCompact_iff hv x).1 hx
    · rw [coe_iG_eq_iH_inG, prW_iH_eq_one Z hv _ e]; exact one_mem _
  · rw [coe_iG_eq_iH_inG, prW_iH_eq_one Z hv _ fun e => hc (conjPlace_eq_of_inert hv e)]

def jointEigenspace₃ (M : Rp (FiniteAdelicUnitaryGroup₃ k 𝔅)) (P : FiniteAdelicUnitaryGroup₃ k 𝔅 → Prop) (c : FiniteAdelicUnitaryGroup₃ k 𝔅 → ℂ) : Submodule ℂ M.Y where
  carrier := {y | ∀ u, P u → M.π u y = c u • y}
  add_mem' {a b} ha hb u hu := by rw [map_add, ha u hu, hb u hu, smul_add]
  zero_mem' u _ := by rw [map_zero, smul_zero]
  smul_mem' r a ha u hu := by rw [map_smul, ha u hu, smul_comm]

theorem functionSpace_jointEigenspace₃ (P : FiniteAdelicUnitaryGroup₃ k 𝔅 → Prop) (c : FiniteAdelicUnitaryGroup₃ k 𝔅 → ℂ) : Fn M (jointEigenspace₃ M P c) := fun f a y hy u hu => by
  rw [← a, hy u hu, map_smul]

theorem span_jointEigenspace₃ (hSB : Z.SB = ∅) (hM : IsSmoothAdmissibleUnitarisable M) (P : FiniteAdelicUnitaryGroup₃ k 𝔅 → Prop) (c : FiniteAdelicUnitaryGroup₃ k 𝔅 → ℂ)
    (h : ∀ u : FiniteAdelicUnitaryGroup₃ k 𝔅, (∀ w, prW w u.1 ∈ Z.K w) → (∀ w, cP w ≠ w → prW w u.1 = 1) → P u ∧ c u = 1) :
    jointEigenspace₃ M P c ≤ ⨆ N : {N : Submodule ℂ M.Y // ∃ σ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w),
      (IsIrreducibleSubrepresentation M N ∧ ∀ w (hw : w ∉ Z.SB), cP w ≠ w → IsSplitLocalComponent₂ M N w (Z.pull hw (σ w))) ∧ IsSphericalAtNonsplitPlaces Z M N}, N.1 ⊓ jointEigenspace₃ M P c := by
  intro y hy
  have hi : IsInvariantSubmodule M ⊤ := fun _ _ _ => trivial
  refine SetLike.le_def.1 (iSup_le fun N => ?_) ((ss Sf.locallyProfinite_finAdelicUnitary hM).span_fn hi (functionSpace_jointEigenspace₃ P c) ⟨trivial, hy⟩)
  rcases eq_or_ne (N.1 ⊓ jointEigenspace₃ M P c) ⊥ with e | e
  · rw [e]; exact bot_le
  obtain ⟨x, ⟨x1, x2⟩, x0⟩ := (Submodule.ne_bot_iff _).1 e
  obtain ⟨σ, hσ⟩ := exists_comp Z hSB hM N.2.1
  exact le_iSup_of_le (ι := {N : Submodule ℂ M.Y // ∃ σ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w),
    (IsIrreducibleSubrepresentation M N ∧ ∀ w (hw : w ∉ Z.SB), cP w ≠ w → IsSplitLocalComponent₂ M N w (Z.pull hw (σ w))) ∧ IsSphericalAtNonsplitPlaces Z M N})
    ⟨N.1, σ, ⟨N.2.1, hσ⟩, spherical_of_fixed_at_inert_places Z hM N.2.1 x1 x0 fun u a b => by rw [x2 u (h u a b).1, (h u a b).2, one_smul]⟩ le_rfl
end gen

section frame
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem span_levelCharacterVectors (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))
    (M : Rp (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (w₁ : Pl k) (hc : cP w₁ ≠ w₁) (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (m : ℕ)
    (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ) (hM : IsSmoothAdmissibleUnitarisable M)
    (hθ : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, θ (g * h) = θ g * θ h)
    (hθ' : ∃ m', ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m', θ g = 1) :
    LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ ⊤ ⊆ Submodule.span ℂ (⋃ N ∈ {N : Submodule ℂ M.Y | ∃ σ,
      IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N σ ∧ IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N}, LevelCharacterVectors (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M w₁ h₁ m θ N) := by
  obtain ⟨m', hm'⟩ := hθ'
  have θ1 : θ 1 = 1 := hm' 1 (one_mem _)
  intro y hy
  let P : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Prop := fun u => (∀ w, w ≠ w₁ → w ≠ cP w₁ → prW w u.1 ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w) ∧
    (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).gl h₁ (prW w₁ u.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m
  let c : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → ℂ := fun u => θ ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).gl h₁ (prW w₁ u.1))
  have e := span_jointEigenspace₃ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) (M := M) rfl hM P c (fun u a b =>
    ⟨⟨fun w _ _ => a w, by rw [b w₁ hc, map_one]; exact one_mem _⟩,
      by simp only [c]; rw [b w₁ hc, map_one, θ1]⟩) (show y ∈ jointEigenspace₃ M P c from fun u hu => hy.2 u hu.1 hu.2)
  refine SetLike.le_def.1 (iSup_le fun N => SetLike.le_def.2 fun x hx => ?_) e
  obtain ⟨σ, hσ⟩ := N.2
  exact Submodule.subset_span (Set.mem_biUnion (show (N.1 : Submodule ℂ M.Y) ∈ {N : Submodule ℂ M.Y | ∃ σ,
      IsConstituentWithLocalComponents (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N σ ∧ IsSphericalAtNonsplitPlaces (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) M N} from ⟨σ, hσ⟩)
    ⟨hx.1, fun u a b => hx.2 u ⟨a, b⟩⟩)
end frame

end ArtinAllFieldsProofs.IrreducibleComponentSpan
