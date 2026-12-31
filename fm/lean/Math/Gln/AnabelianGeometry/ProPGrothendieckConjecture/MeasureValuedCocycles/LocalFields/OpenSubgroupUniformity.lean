import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.OnePlaceOverPrime

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Gam)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ chi)
variable (l : ℕ) [Fact l.Prime]

theorem cyclotomicChar_eq_of_compatible {k : Type} [Field k] [CharZero k] {ι : Kb k →+* Qb l} {σ : AbsGaloisGroup₂ k} {τ : padicAbsGaloisGroup l}
    (h : ∀ z, ι (σ z) = τ (ι z)) : chi l k σ = padicCyclotomicChar τ := by
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have : NeZero (l : k) := ⟨Nat.cast_ne_zero.2 hl0⟩
  have := fun i : ℕ => AlgebraicClosure.hasEnoughRootsOfUnity_pow k l i
  ext1
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  have : NeZero (l ^ n) := ⟨pow_ne_zero n hl0⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Kb k) (l ^ n)
  apply ZMod.val_injective
  refine (hz.map_of_injective ι.injective).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← padicCyclotomicChar_bar n (ι z) (by rw [← map_pow, hz.pow_eq_one, map_one]) τ, ← h, ← map_pow]
  exact congrArg ι (cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (AbsGaloisGroup₂ k) (Kb k) σ) z hz.pow_eq_one).symm

theorem isClosed_galois_fibreProduct {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] {pr : E →* AbsGaloisGroup₂ k}
    (hc : Continuous pr) (ι : Kb k →+* Qb l) : IsClosed (Gam pr l ι : Set (E × padicAbsGaloisGroup l)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  obtain ⟨z, hz⟩ : ∃ z, ι (pr g.1 z) ≠ g.2 (ι z) := not_forall.1 hg
  have a1 := ((AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover.gm_lc z).comp_continuous (hc.comp (continuous_fst (Y := padicAbsGaloisGroup l)))).eventually_eq g
  have a2 := ((AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover.gm_lc (K := ℚ_[l]) (ι z)).comp_continuous (continuous_snd (X := E))).eventually_eq g
  filter_upwards [a1, a2] with g' b1 b2 hg'
  apply hz
  have b3 := hg' z
  simp only [Function.comp_apply] at b1 b2
  rw [← b1, ← b2]
  exact b3

variable {H0 : Subgroup (padicInertiaSubgroup l)} {F : Type} [Group F] [TopologicalSpace F]

def eigenHomSpan (ρ : H0 →* MulAut F) (U : Subgroup F) (H : Subgroup (padicInertiaSubgroup l)) : Submodule ℂ_[l] (U → ℂ_[l]) :=
  Submodule.span ℂ_[l] {ψ | ∃ m : ℤ, isCyclotomicEigenHom l ρ U H m ψ}

theorem eigenHomSpan_anti (ρ : H0 →* MulAut F) (U : Subgroup F) {H H' : Subgroup (padicInertiaSubgroup l)} (h : H' ≤ H) :
    eigenHomSpan l ρ U H ≤ eigenHomSpan l ρ U H' :=
  Submodule.span_mono fun _ ⟨m, a, b⟩ => ⟨m, a, fun σ hσ => b σ (h hσ)⟩

def eigenHomSpanUnion (ρ : H0 →* MulAut F) (U : Subgroup F) : Submodule ℂ_[l] (U → ℂ_[l]) where
  carrier := {φ | ∃ H : Subgroup (padicInertiaSubgroup l), IsOpen (H : Set (padicInertiaSubgroup l)) ∧ φ ∈ eigenHomSpan l ρ U H}
  zero_mem' := ⟨⊤, isOpen_univ, zero_mem _⟩
  add_mem' := fun ⟨A, a, a'⟩ ⟨B, b, b'⟩ => ⟨A ⊓ B, a.inter b,
    add_mem (eigenHomSpan_anti l ρ U inf_le_left a') (eigenHomSpan_anti l ρ U inf_le_right b')⟩
  smul_mem' := fun c _ ⟨A, a, a'⟩ => ⟨A, a, Submodule.smul_mem _ c a'⟩

theorem exists_isOpen_forall_mem_eigenHomSpan (ρ : H0 →* MulAut F) (U : Subgroup F) (t : Finset (U → ℂ_[l])) (ht : ∀ φ ∈ t, φ ∈ eigenHomSpanUnion l ρ U) :
    ∃ H : Subgroup (padicInertiaSubgroup l), IsOpen (H : Set (padicInertiaSubgroup l)) ∧ ∀ φ ∈ t, φ ∈ eigenHomSpan l ρ U H := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨⊤, isOpen_univ, by simp⟩
  | insert a t _ ih =>
    obtain ⟨A, hA, hA'⟩ := ih fun φ h => ht φ (Finset.mem_insert_of_mem h)
    obtain ⟨B, hB, hB'⟩ := ht a (Finset.mem_insert_self a t)
    refine ⟨A ⊓ B, hA.inter hB, fun φ h => ?_⟩
    rcases Finset.mem_insert.1 h with rfl | h
    · exact eigenHomSpan_anti l ρ U inf_le_right hB'
    · exact eigenHomSpan_anti l ρ U inf_le_left (hA' φ h)

theorem uniform_open_of_forall_mem_eigenHomSpanUnion [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (hP : ProP l F) (hFr : IsFreeProP l (⊤ : Subgroup F)) (h0 : IsOpen (H0 : Set (padicInertiaSubgroup l))) (ρ : H0 →* MulAut F)
    (hA : isJointlyContinuousAction l H0 F ρ)
    (h : ∀ U : Subgroup F, IsOpen (U : Set F) → ∀ φ, isContinuousHomToCp l U φ → φ ∈ eigenHomSpanUnion l ρ U) : openSubgroupHomologyHodgeTate l H0 F ρ := by
  intro U hU
  obtain ⟨t, ht⟩ : (AbsoluteGrothendieck.SenOperatorFreeProP.ContinuousPadicComplexHoms l U).FG := Module.Finite.iff_fg.1 (AbsoluteGrothendieck.ThricePuncturedLine.finiteDimensional_continuousHoms_of_isOpen l hP hFr U hU)
  obtain ⟨A, hAo, hA'⟩ := exists_isOpen_forall_mem_eigenHomSpan l ρ U t fun φ hφ => h U hU φ (by
    have : φ ∈ AbsoluteGrothendieck.SenOperatorFreeProP.ContinuousPadicComplexHoms l U := ht ▸ Submodule.subset_span hφ
    exact this)
  obtain ⟨B, hBo, hB0, hB⟩ := AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction.keeps_open l ρ h0 hA U hU
  refine ⟨A ⊓ B, hAo.inter hBo, inf_le_right.trans hB0, fun σ hσ => hB σ hσ.2, fun φ hφ => ?_⟩
  have h1 : φ ∈ AbsoluteGrothendieck.SenOperatorFreeProP.ContinuousPadicComplexHoms l U := hφ
  rw [← ht] at h1
  have h2 : φ ∈ eigenHomSpan l ρ U (A ⊓ B) := eigenHomSpan_anti l ρ U inf_le_left (Submodule.span_le.2 (fun ψ hψ => hA' ψ hψ) h1)
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 h2
  exact ⟨n, c, fun i => (g i).1, fun i => (g i).2.choose, fun i => (g i).2.choose_spec, by
    funext u; simp [Finset.sum_apply]⟩

end ProPGrothendieck.MeasureValuedCocycles
