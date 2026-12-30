import Gln.AnabelianGeometry.TeichmullerForms.Hecke.CompactLevels
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Extremal
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.FiniteIsogenyClasses
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.PrymAtlas
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Main
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Monodromy
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Continuity
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Immersion

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open Moduli

theorem hasBaseLevels {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} [Rigidity.RiemannExistence]
    (I : OrbitInputs) (faltings : ∀ n, Siegel.Faltings p (Fin n) (Fin n)) (hg : 2 ≤ g)
    (hP : IsProSurfaceGroup p g P) (𝒳 : GenericCurve g P) : 𝒳.HasBaseLevels p := fun N₀ => by
  classical
  have T : ThetaInputs p := ⟨fun _ => Siegel.transformation p _, fun _ => Siegel.uniqueness p _,
    fun _ => Siegel.immersion p _, fun _ => Siegel.continuity p _⟩
  have torelli := Prym.torelliLevels hg hP
  have h𝒳 := Prym.hasPrymLevels hg hP 𝒳
  obtain ⟨ψ, hψ⟩ := Prym.exists_isPrymMap 𝒳 hg hP
  obtain ⟨N, hN, -, Λ, hΛ, hγ⟩ := torelli N₀
  obtain ⟨A, rfl, hA⟩ := hψ N Λ hΛ
  have hX := hA.isCompactLevel
  obtain ⟨Q, hQ⟩ := exists_isAnalytification T (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom A
  obtain ⟨𝒜, h𝒜⟩ := exists_isAbelAtlas hg hP hΛ hγ hA hQ
  have hU : IsInterior A 𝒳.interior :=
    ⟨fun _ => hX.isOpen hg hP, fun _ => hX.free hg hP, fun _ => hX.ramified hg hP h𝒳⟩
  obtain ⟨S, hS⟩ := hU.exists_finiteClasses I T faltings hQ h𝒜.noExtremalDisc
  obtain ⟨S', hS'⟩ := A.fg
  obtain ⟨N₁, hN₁⟩ := 𝒳.exists_subset_levelField (S ∪ S')
  obtain ⟨N', hN', -, Λ', hΛ', -⟩ := torelli (N ⊓ N₁)
  obtain ⟨A', e, hX', -⟩ := hψ N' Λ' hΛ'
  have hsub : ∀ f ∈ S ∪ S', f ∈ A'.X := fun f hf =>
    hX'.le (𝒳.moduliField_antitone (hN'.trans inf_le_right) (hN₁ hf))
  have hle : A.X ≤ A'.X :=
    hS'.ge.trans (IntermediateField.adjoin_le_iff.2 fun f hf => hsub f (Finset.mem_union_right _ hf))
  have h : IsAbove A' A := ⟨hle, hX.stalk_eq hg hP hX' (hN'.trans inf_le_left) hle⟩
  exact ⟨N', (hN'.trans inf_le_left).trans hN, h.prod e, h.isCompactLevel_prod e hX',
    hS A' h e fun f hf => hsub f (Finset.mem_union_left _ hf), Prym.exists_arithmetic_monodromy _⟩

end MainClauses.AnabelianReciprocity.Forms.Hecke
