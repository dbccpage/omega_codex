import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.MagnusMap.StandardCommutators

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Classical
open scoped commutatorElement

namespace PadicSections
namespace G

theorem truncated_magnus_holds : GenusZeroPrimeToP.MagnusMapOnLowerCentral := by
  intro l _ G _ _ _ _ _ _ d x hfree _ j hj c
  have hl : l.Prime := Fact.out
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hR0 : ((l ^ c : ℕ) : ZMod (l ^ c)) = 0 := ZMod.natCast_self _
  obtain ⟨hPg, hPf⟩ := isPGroup_truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (c := c) (j + 1) hl hR0
  choose u hu using fun i : Fin d => exists_unit_hasLeadingTermInDegree_one_generator (R := ZMod (l ^ c)) (j + 1) i
  obtain ⟨φ, hφo, hφx⟩ := @hfree.2 (truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (j + 1) 1) _ hPf hPg
    (fun i => ⟨u i, mem_truncatedUnitFiltration_one_of_leadingTerm le_rfl (hu i)⟩)
  set ψ : G →* (truncatedFreeAlgebra (ZMod (l ^ c)) (Fin d) (j + 1))ˣ :=
    (truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (j + 1) 1).subtype.comp φ with hψ
  set H : ℕ → Subgroup G := fun k => (truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (j + 1) k).comap ψ
    with hH
  have hker : ∀ k, φ.ker ≤ H k := by
    intro k g hg
    show ψ g ∈ truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (j + 1) k
    rw [MonoidHom.mem_ker] at hg
    simp only [hψ, MonoidHom.coe_comp, Function.comp_apply, hg, map_one]
    exact Subgroup.one_mem _
  have hHc : ∀ k, IsClosed (H k : Set G) := fun k =>
    Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (hker k) hφo)
  have hlcs : ∀ n, (⊤ : Subgroup G).lowerCentralSeries n ≤ H (n + 1) := by
    intro n
    induction n with
    | zero => intro g _; exact (φ g).2
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro a ha b _
      show ψ ⁅a, b⁆ ∈ truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (j + 1) (n + 1 + 1)
      rw [map_commutatorElement]
      exact commutator_mem_unitFiltration_add (by omega) le_rfl (ih ha) (φ b).2
  have hGa : ∀ k, 1 ≤ k → NrLE.ClosedLowerCentralTerm G k ≤ H k := by
    intro k hk
    have e : k = (k - 1) + 1 := by omega
    unfold NrLE.ClosedLowerCentralTerm
    refine Subgroup.topologicalClosure_minimal _ ?_ (hHc k)
    rw [e]; simpa using hlcs (k - 1)
  let μ : G → FreeAlgebra (ZMod (l ^ c)) (Fin d) := fun g =>
    if h : ψ g ∈ truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (j + 1) j then
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
        (Multiplicative.toAdd (unitLeadingDegreePiece j hj ⟨ψ g, h⟩))
    else 0
  have hval : ∀ g (h : ψ g ∈ truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (j + 1) j)
      (a : MonoidAlgebra (ZMod (l ^ c)) (FreeMonoid (Fin d))),
      (a : truncatedFreeAlgebra (ZMod (l ^ c)) (Fin d) (j + 1)) = ψ g →
      μ g = FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (wordDegreePiece j (a - 1)) := by
    intro g h a ha
    simp only [μ, dif_pos h]
    rw [unitLeadingDegreePiece_eq j hj ⟨ψ g, h⟩ a ha]
  have hzero : ∀ g, ψ g ∈ truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (j + 1) (j + 1) →
      μ g = 0 := by
    intro g hg
    obtain ⟨a, ha, ha1⟩ := hg
    rw [hval g (truncatedUnitFiltration_le_of_le (by omega) ⟨a, ha, ha1⟩) a ha, wordDegreePiece_F ha1, map_zero]
  refine ⟨μ, φ.ker, hφo, φ.normal_ker, ?_, ?_, ?_, ?_⟩
  · intro g hg h hh
    have hg' : ψ g ∈ truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (j + 1) j := hGa j hj hg
    have hh' : ψ h ∈ truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (j + 1) j := hGa j hj hh
    have hgh' : ψ (g * h) ∈ truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (j + 1) j :=
      hGa j hj (Subgroup.mul_mem _ hg hh)
    simp only [μ, dif_pos hg', dif_pos hh', dif_pos hgh']
    have e : (⟨ψ (g * h), hgh'⟩ : truncatedUnitFiltration (R := ZMod (l ^ c)) (X := Fin d) (j + 1) j) =
        ⟨ψ g, hg'⟩ * ⟨ψ h, hh'⟩ := Subtype.ext (map_mul ψ g h)
    rw [e, map_mul, toAdd_mul, map_add]
  · intro g hg
    exact hzero g (hGa (j + 1) (by omega) hg)
  · intro g hg
    exact hzero g (hker (j + 1) hg)
  · intro w hw hwl
    have hx : ∀ i, hasLeadingTermInDegree (j + 1) 1 (ψ (x i))
        (MonoidAlgebra.single (FreeMonoid.of i) (1 : ZMod (l ^ c))) := by
      intro i
      have : ψ (x i) = u i := by
        simp only [hψ, MonoidHom.coe_comp, Function.comp_apply, hφx]; rfl
      rw [this]; exact hu i
    obtain ⟨hLT, hHm⟩ := leadingTerm_standardCommutator_eq_standardBracket (j + 1) ψ x hx w.length w hw.1 le_rfl
    rw [hwl] at hLT hHm
    have hU := LT_U hLT
    obtain ⟨_, a, ha, ha1⟩ := hLT
    show μ (GenusZeroPrimeToP.standardCommutatorAux x w.length w) = LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι (ZMod (l ^ c))) w.length w
    rw [hwl, hval _ hU a ha]
    have e : a - 1 = (a - 1 - FreeAlgebra.equivMonoidAlgebraFreeMonoid
        (LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι (ZMod (l ^ c))) j w)) +
        FreeAlgebra.equivMonoidAlgebraFreeMonoid (LyndonWordBrackets.standardBracketAux (FreeAlgebra.ι (ZMod (l ^ c))) j w) := by
      abel
    rw [e, map_add, wordDegreePiece_F ha1, zero_add, wordDegreePiece_eq_self_of_isHomogeneous hHm, AlgEquiv.symm_apply_apply]
