import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.CuspLefschetzStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Density
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes

noncomputable section

namespace PadicSections
namespace G
namespace Fin0SqGen

open B HR FiniteSupportSections

private theorem fin0SqGen_norm (k' : Type) [Field k'] : PtNorm (a0 k') := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [a0]
  · intro i
    fin_cases i <;> simp [a0]

private theorem fin0SqGen_sum {R : Type} [AddCommMonoid R] (f : {i : Fin 3 // i.1 ≠ 2} → R) :
    ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have hu : (Finset.univ : Finset {i : Fin 3 // i.1 ≠ 2}) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext ⟨i, hi⟩
    fin_cases i <;> simp_all
    exact (hi rfl).elim
  rw [hu, Finset.sum_pair]
  intro h
  have := congrArg (fun x : {i : Fin 3 // i.1 ≠ 2} => x.1.1) h
  simp at this

theorem fin0SqGen01 (l : ℕ) [Fact l.Prime]
    (k' : Type) [Field k'] [IsAlgClosed k'] (hl0 : (l : k') ≠ 0)
    (W₀ W₁ : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS (a0 k')))
    (hW₀ : twOverSet k' (RatFunc k') {V | OverPt (a0 k' 0) V} _ W₀.1)
    (hW₁ : twOverSet k' (RatFunc k') {V | OverPt (a0 k' 1) V} _ W₁.1)
    (c₀ : MarkedLineGaloisGroup l (a0 k')) (hc₀ : c₀ ∈ twStab W₀)
    (hg₀ : (Subgroup.zpowers c₀).topologicalClosure = twStab W₀)
    (c₁ : MarkedLineGaloisGroup l (a0 k')) (hc₁ : c₁ ∈ twStab W₁)
    (hg₁ : (Subgroup.zpowers c₁).topologicalClosure = twStab W₁) :
    (Subgroup.closure {c₀, c₁}).topologicalClosure = ⊤ := by
  classical
  have hl : l.Prime := Fact.out
  obtain ⟨-, -, ch, -, -, -, -, -, -, hcomb, hstab⟩ :=
    kummerCharactersOfPuncturedLine_holds k' l hl0 3 le_rfl (a0 k') (fin0SqGen_norm k')
  obtain ⟨e₀, hche₀, -, hunit₀⟩ := hstab 0 W₀ hW₀ c₀ hc₀
  obtain ⟨e₁, hche₁, -, hunit₁⟩ := hstab 1 W₁ hW₁ c₁ hc₁
  have he₀ : PadicInt.toZMod e₀ ≠ 0 := by
    intro h0
    exact not_isUnit_zero (h0 ▸ (hunit₀.mpr hg₀).map PadicInt.toZMod)
  have he₁ : PadicInt.toZMod e₁ ≠ 0 := by
    intro h0
    exact not_isUnit_zero (h0 ▸ (hunit₁.mpr hg₁).map PadicInt.toZMod)
  let i0 : {i : Fin 3 // i.1 ≠ 2} := ⟨0, by decide⟩
  let i1 : {i : Fin 3 // i.1 ≠ 2} := ⟨1, by decide⟩
  have hB : twBase k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l :=
    ⟨inferInstance, RatFuncLinearPrimes.isFunField, inferInstance, inferInstance, hl, hl0⟩
  obtain ⟨-, hCa, hTDa, hProA⟩ :=
    galois_towerGroup_isProL k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS (a0 k')) hB
  have := hCa; have := hTDa
  have hsep : ∀ χ₁ χ₂ : CgChar l (⊤ : Subgroup (MarkedLineGaloisGroup l (a0 k'))),
      (∀ i, χ₁.1 ⟨![c₀, c₁] i, Subgroup.mem_top _⟩ = χ₂.1 ⟨![c₀, c₁] i, Subgroup.mem_top _⟩) →
        χ₁ = χ₂ := by
    intro χ₁ χ₂ h
    let ιt : MarkedLineGaloisGroup l (a0 k') →* (⊤ : Subgroup (MarkedLineGaloisGroup l (a0 k'))) :=
      (MonoidHom.id _).codRestrict ⊤ (fun σ => Subgroup.mem_top σ)
    have hιc : Continuous ιt := continuous_id.subtype_mk _
    let ψ : MarkedLineGaloisGroup l (a0 k') →* Multiplicative (ZMod l) := (χ₁.1.comp ιt) * (χ₂.1.comp ιt)⁻¹
    have hψo : IsOpen ((ψ.ker : Subgroup (MarkedLineGaloisGroup l (a0 k'))) : Set (MarkedLineGaloisGroup l (a0 k'))) := by
      refine Subgroup.isOpen_mono (H₁ := (χ₁.1.comp ιt).ker ⊓ (χ₂.1.comp ιt).ker) ?_ ?_
      · intro σ hσ
        simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hσ
        simp [ψ, MonoidHom.mem_ker, hσ.1, hσ.2]
      · rw [Subgroup.coe_inf]
        exact (χ₁.2.preimage hιc).inter (χ₂.2.preimage hιc)
    have hψx : ∀ i, ψ (![c₀, c₁] i) = 1 := by
      intro i
      change χ₁.1 (ιt (![c₀, c₁] i)) * (χ₂.1 (ιt (![c₀, c₁] i)))⁻¹ = 1
      rw [show ιt (![c₀, c₁] i) = ⟨![c₀, c₁] i, Subgroup.mem_top _⟩ from rfl, h i, mul_inv_cancel]
    obtain ⟨v, hv⟩ := hcomb ψ hψo
    have e1 := hv c₀
    rw [show c₀ = ![c₀, c₁] 0 from rfl, hψx 0, toAdd_one] at e1
    have e2 := hv c₁
    rw [show c₁ = ![c₀, c₁] 1 from rfl, hψx 1, toAdd_one] at e2
    change (0 : ZMod l) = ∑ i, v i * PadicInt.toZMod (Multiplicative.toAdd (ch i c₀)) at e1
    change (0 : ZMod l) = ∑ i, v i * PadicInt.toZMod (Multiplicative.toAdd (ch i c₁)) at e2
    rw [fin0SqGen_sum] at e1 e2
    rw [hche₀ i0, hche₀ i1] at e1
    rw [hche₁ i0, hche₁ i1] at e2
    simp [i0, i1] at e1 e2
    have hv0 : v i0 = 0 ∧ v i1 = 0 :=
      ⟨(e1.resolve_right he₀), (e2.resolve_right he₁)⟩
    have hψ1 : ∀ σ, ψ σ = 1 := by
      intro σ
      apply Multiplicative.toAdd.injective
      rw [hv σ, toAdd_one, fin0SqGen_sum, hv0.1, hv0.2]
      simp
    apply Subtype.ext
    ext ⟨σ, hσ⟩
    have := hψ1 σ
    simp only [ψ, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, mul_inv_eq_one]
      at this
    exact this
  have hden := cgA1Dense_holds l (MarkedLineGaloisGroup l (a0 k')) 2 hl hProA ![c₀, c₁] hsep
  have hs : Set.range ![c₀, c₁] = ({c₀, c₁} : Set (MarkedLineGaloisGroup l (a0 k'))) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  apply SetLike.coe_injective
  rw [Subgroup.topologicalClosure_coe, ← hs, Subgroup.coe_top]
  exact hden.closure_eq

end Fin0SqGen
end G
end PadicSections
