import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FiltrationMembership
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RegularRepresentation

namespace PadicSections
namespace MagnusFiltration

theorem StepBot.eq_of_gen {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {ι : Type} (x : ι → F) (hd : Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F))
    {E : Type} [Group E] (ψ χ : F →* E) (hψ : IsOpen (ψ.ker : Set F))
    (hχ : IsOpen (χ.ker : Set F)) (h : ∀ i, ψ (x i) = χ (x i)) (f : F) : ψ f = χ f := by
  have hO : IsOpen ((ψ.eqLocus χ : Subgroup F) : Set F) := by
    refine Subgroup.isOpen_mono (H₁ := ψ.ker ⊓ χ.ker) (fun g hg => ?_) ?_
    · have h1 : ψ g = 1 := hg.1
      have h2 : χ g = 1 := hg.2
      show ψ g = χ g
      rw [h1, h2]
    · rw [Subgroup.coe_inf]
      exact hψ.inter hχ
  have hC := Subgroup.isClosed_of_isOpen _ hO
  have hcl : Subgroup.closure (Set.range x) ≤ ψ.eqLocus χ :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  have hf : f ∈ closure ((Subgroup.closure (Set.range x) : Subgroup F) : Set F) := by
    rw [hd.closure_eq]
    trivial
  exact (closure_minimal (fun g hg => hcl hg) hC) hf

theorem StepBot.iInf_eq_bot (hE : MagnusMapExistsUnique) (p : ℕ) [Fact p.Prime] {X : Type} [Finite X]
    (wt : X → ℕ) (hwt : ∀ i, 1 ≤ wt i) {F : Type} [Group F] [TopologicalSpace F] (x : X → F)
    (hF : IsPresented p F x ∅) : (⨅ n, Step p wt x n) = ⊥ := by
  have := hF.prop.grp
  have := hF.prop.compact
  have := hF.prop.t2
  have := hF.prop.td
  refine eq_bot_iff.mpr fun f hf => ?_
  rw [Subgroup.mem_bot]
  by_contra hf1
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := f)) (by simpa [eq_comm] using hf1)
  let U : Subgroup F := (H : Subgroup F)
  have hfU : f ∉ U := fun h => hH h rfl
  have hUo : IsOpen (U : Set F) := H.toOpenSubgroup.isOpen
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
  have hQ : IsPGroup p (F ⧸ U) := hF.prop.pgroup U hUo
  let ρ := StepReg.reg p (F ⧸ U)
  obtain ⟨N, hN⟩ := StepNil.nil hQ ρ
  obtain ⟨M, hM⟩ := (Set.finite_range wt).bddAbove
  have hM' : ∀ i, wt i ≤ M := fun i => hM ⟨i, rfl⟩
  let q : X → F ⧸ U := fun i => (x i : F ⧸ U)
  let y : X → Module.End (ZMod p) (F ⧸ U → ZMod p) := fun i => ρ (q i) - 1
  have hy : ∀ l : List X, N * (M + 1) ≤ (l.map wt).sum → (l.map y).prod = 0 := by
    intro l hl
    have := hN (l.map q) (by rw [List.length_map]; exact StepReg.len wt M N hM' l hl)
    rw [List.map_map] at this
    exact this
  let L := StepReg.truncatedRingLift p wt (N * (M + 1)) y hy
  obtain ⟨φ, hφ, -⟩ := hE p X wt hwt F x hF (N * (M + 1))
  let ψ := (Units.map L.toMonoidHom).comp φ
  let χ := (MonoidHom.toHomUnits ρ).comp (QuotientGroup.mk' U)
  have hψ : IsOpen (ψ.ker : Set F) := by
    refine Subgroup.isOpen_mono (fun g hg => ?_) hφ.1
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.comp_apply, hg, map_one]
  have hχ : IsOpen (χ.ker : Set F) := by
    refine Subgroup.isOpen_mono (fun g hg => ?_) hUo
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff g).mpr hg, map_one]
  have hgen : ∀ i, ψ (x i) = χ (x i) := by
    intro i
    apply Units.ext
    rw [MonoidHom.comp_apply, Units.coe_map, hφ.2 i, MonoidHom.comp_apply,
      MonoidHom.coe_toHomUnits]
    change L (1 + Trunc.X p wt (N * (M + 1)) i) = ρ (q i)
    rw [map_add, map_one, StepReg.truncatedLift_X]
    exact add_sub_cancel _ _
  have heq := StepBot.eq_of_gen x hF.dense ψ χ hψ hχ hgen f
  have hfn : f ∈ Step p wt x (N * (M + 1)) := Subgroup.mem_iInf.mp hf _
  rw [step_eq_ker hE p wt hwt x hF _ φ hφ, MonoidHom.mem_ker] at hfn
  have h1 : χ f = 1 := by rw [← heq, MonoidHom.comp_apply, hfn, map_one]
  have h2 : ρ (f : F ⧸ U) = 1 := by
    have := congrArg Units.val h1
    rwa [MonoidHom.comp_apply, MonoidHom.coe_toHomUnits, Units.val_one] at this
  exact hfU ((QuotientGroup.eq_one_iff f).mp (StepReg.reg_eq_one p _ h2))

end MagnusFiltration
end PadicSections
