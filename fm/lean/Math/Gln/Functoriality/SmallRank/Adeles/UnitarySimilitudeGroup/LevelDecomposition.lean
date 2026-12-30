import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.WeightedOrbitSums
open scoped Classical
open MulAction
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
open WeightedOrbitSum₂ Hk
section top
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Δ : Subgroup Γ}

variable (Γ) in
def OpenCompactSubgroups₂ : Set (Subgroup Γ) := {L | IsOpen (L : Set Γ) ∧ IsCompact (L : Set Γ)}

theorem mem_openCompactSubgroups_of_le {L M : Subgroup Γ} (hL : L ∈ OpenCompactSubgroups₂ Γ) (hM : IsOpen (M : Set Γ)) (h : M ≤ L) : M ∈ OpenCompactSubgroups₂ Γ :=
  ⟨hM, hL.2.of_isClosed_subset (Subgroup.isClosed_of_isOpen M hM) h⟩

theorem system_openCompactSubgroups (f1 : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → IsCompact (K : Set Γ) →
      ∃ X : Finset Γ, ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b)
    (f2 : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → IsCompact (K : Set Γ) →
      ∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}.Finite) (hne : (OpenCompactSubgroups₂ Γ).Nonempty) : Sys Δ (OpenCompactSubgroups₂ Γ) where
  inf L hL M hM := mem_openCompactSubgroups_of_le hL (by
    rw [Subgroup.coe_inf]
    exact hL.1.inter hM.1) inf_le_left
  cj g L hL := by
    have e : (cg g L : Set Γ) = (fun l => g * l * g⁻¹) '' (L : Set Γ) := by
      ext l
      rw [SetLike.mem_coe, mem_cg]
      constructor
      · intro h
        exact ⟨_, h, by group⟩
      · rintro ⟨y, hy, rfl⟩
        have e : g⁻¹ * (g * y * g⁻¹) * g = y := by group
        show g⁻¹ * (g * y * g⁻¹) * g ∈ L
        rw [e]
        exact hy
    have hc : Continuous fun l : Γ => g⁻¹ * l * g := by fun_prop
    have hc' : Continuous fun l : Γ => g * l * g⁻¹ := by fun_prop
    refine ⟨?_, e ▸ hL.2.image hc'⟩
    have e' : (cg g L : Set Γ) = (fun l : Γ => g⁻¹ * l * g) ⁻¹' (L : Set Γ) := by
      ext l
      rw [SetLike.mem_coe, mem_cg]
      rfl
    rw [e']
    exact hL.1.preimage hc
  idx L hL M hM := HS.fin_idx hL.2 hM.1
  orb L hL := by
    obtain ⟨X, hX⟩ := f1 L hL.1 hL.2
    refine Finite.of_surjective (α := X) (fun a => Quotient.mk'' ((a.1 : Γ) : Γ ⧸ L)) fun ω => ?_
    induction ω using Quotient.inductionOn' with
    | h t =>
      induction t using QuotientGroup.induction_on with
      | H x =>
        obtain ⟨γ, hγ, a, ha, b, hb, rfl⟩ := hX x
        refine ⟨⟨a, ha⟩, Quotient.eq''.2 (orbitRel_apply.2 ⟨⟨γ⁻¹, Δ.inv_mem hγ⟩, ?_⟩)⟩
        show ((γ⁻¹ * (γ * a * b) : Γ) : Γ ⧸ L) = (a : Γ ⧸ L)
        refine QuotientGroup.eq.2 ?_
        have : (γ⁻¹ * (γ * a * b))⁻¹ * a = b⁻¹ := by group
        rw [this]
        exact L.inv_mem hb
  finiteStabilizer L hL t := by
    induction t using QuotientGroup.induction_on with
    | H x =>
      have := (f2 L hL.1 hL.2 x).to_subtype
      refine Finite.of_injective (β := {b | b ∈ L ∧ x * b * x⁻¹ ∈ Δ})
        (fun d => ⟨x⁻¹ * (d.1 : Γ) * x, ?_, ?_⟩) fun d d' h => ?_
      · have h1 : (((d.1 : Γ) * x : Γ) : Γ ⧸ L) = (x : Γ ⧸ L) := d.2
        have h2 := QuotientGroup.eq.1 h1
        have := L.inv_mem h2
        convert this using 1
        group
      · have : x * (x⁻¹ * (d.1 : Γ) * x) * x⁻¹ = d.1 := by group
        rw [this]
        exact d.1.2
      · have h1 := congrArg Subtype.val h
        have h2 : (d.1 : Γ) = d'.1 := by simpa using h1
        exact Subtype.ext (Subtype.ext h2)
  ne := hne

theorem dec_top (f1 : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → IsCompact (K : Set Γ) →
      ∃ X : Finset Γ, ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b)
    (f2 : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → IsCompact (K : Set Γ) →
      ∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}.Finite) {K K' : Subgroup Γ} (hK : IsOpen (K : Set Γ))
    (hKc : IsCompact (K : Set Γ)) (hle : K' ≤ K) (hK' : IsOpen (K' : Set Γ)) :
    ∃ (n : ℕ) (P : Fin n → Submodule ℂ (Γ → ℂ)), (∀ i, IsIrreducibleConstituent Δ (OpenCompactSubgroups₂ Γ) (P i)) ∧ iSupIndep P ∧
      DoubleCosetFunctions K' Δ = ⨆ i, P i ⊓ subgroupFixedVectors K' (rt Γ) ∧ DoubleCosetFunctions K Δ = ⨆ i, P i ⊓ subgroupFixedVectors K (rt Γ) := by
  have hoc : K ∈ OpenCompactSubgroups₂ Γ := ⟨hK, hKc⟩
  obtain ⟨n, P, h1, h2, h3⟩ := dec_sys (system_openCompactSubgroups f1 f2 ⟨K, hoc⟩) (mem_openCompactSubgroups_of_le hoc hK' hle)
  exact ⟨n, P, h1, h2, h3 _ le_rfl, h3 _ hle⟩
end top

section gu
open scoped NumberField TensorProduct Matrix
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {C : AdConj k}

theorem dec (tg : IsTopologicalGroup (UnitarySimilitudeGroupType B C))
    (f1 : ∀ K : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) →
      ∃ X : Finset (UnitarySimilitudeGroupType B C), ∀ x, ∃ γ ∈ Del B C, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b)
    (f2 : ∀ K : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) →
      ∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Del B C}.Finite)
    {K K' : Subgroup (UnitarySimilitudeGroupType B C)} (hK : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) (hKc : IsCompact (K : Set (UnitarySimilitudeGroupType B C)))
    (hle : K' ≤ K) (hK' : IsOpen (K' : Set (UnitarySimilitudeGroupType B C))) :
    ∃ (n : ℕ) (P : Fin n → Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)),
      (∀ i, ConstU (P i)) ∧ iSupIndep P ∧ DoubleCosetFunctions K' (Del B C) = ⨆ i, P i ⊓ subgroupFixedVectors K' (rt _) ∧
      DoubleCosetFunctions K (Del B C) = ⨆ i, P i ⊓ subgroupFixedVectors K (rt _) := by
  obtain ⟨n, P, h1, h2⟩ := dec_top f1 f2 hK hKc hle hK'
  refine ⟨n, P, fun i => ?_, h2⟩
  obtain ⟨c1, c2⟩ := h1 i
  exact ⟨fun f hf => by
    obtain ⟨L, hL, h⟩ := c1 f hf
    exact ⟨L, hL.1, h⟩, c2⟩
end gu

end UnitarySimilitudeShimura.AdelicSimilitudeGroup
