import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Statement
import Mathlib.GroupTheory.Schreier

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section
open AbsoluteGrothendieck.SenOperatorFreeProP

variable {p : ℕ} [Fact p.Prime]

def padicComplexHomKernel {V : Type} [Group V] (φ : V → ℂ_[p]) (hφ : ∀ u v, φ (u * v) = φ u + φ v) : Subgroup V :=
  (MonoidHom.mk' (fun v => Multiplicative.ofAdd (φ v)) fun u v => by simp [hφ]).ker

theorem mem_padicComplexHomKernel {V : Type} [Group V] (φ : V → ℂ_[p]) (hφ : ∀ u v, φ (u * v) = φ u + φ v) (v : V) :
    v ∈ padicComplexHomKernel φ hφ ↔ φ v = 0 := by
  simp [padicComplexHomKernel, MonoidHom.mem_ker]

theorem finiteDimensional_continuousHom_of_isOpen {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (hS : ∃ S : Finset F, (Subgroup.closure (S : Set F)).topologicalClosure = ⊤)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := by
  obtain ⟨S, hS⟩ := hS
  set Γ := Subgroup.closure (S : Set F) with hΓ
  haveI : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr ⟨S, rfl⟩
  haveI : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let Δ : Subgroup Γ := V.comap Γ.subtype
  have hΔi : Δ.index ≠ 0 := by
    rw [Subgroup.index_comap]
    exact Subgroup.relIndex_ne_zero_trans (K := ⊤)
      (by rw [Subgroup.relIndex_top_right]; exact Subgroup.FiniteIndex.index_ne_zero)
      (by rw [Subgroup.relIndex_top_left]; exact one_ne_zero)
  haveI : Δ.FiniteIndex := ⟨hΔi⟩
  haveI : Group.FG Δ := inferInstance
  obtain ⟨T, hT⟩ := (Group.FG.out : (⊤ : Subgroup Δ).FG)
  let gen : T → V := fun t => ⟨((t : Δ) : Γ), (t : Δ).2⟩
  let L : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] (T → ℂ_[p]) :=
    { toFun := fun f t => (f : V → ℂ_[p]) (gen t)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hVc : IsClosed (V : Set F) := Subgroup.isClosed_of_isOpen V hV
  have hdense : Dense (Γ : Set F) := by
    rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hS.trans rfl]; rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    obtain ⟨hfc, hfh⟩ := f.2
    let Kf := padicComplexHomKernel (f : V → ℂ_[p]) hfh
    let Z : Subgroup F := Kf.map V.subtype
    have hZc : IsClosed (Z : Set F) := by
      have h1 : IsClosed ((Kf : Set V)) := by
        have : (Kf : Set V) = (f : V → ℂ_[p]) ⁻¹' {0} := by
          ext v; simp [Kf, mem_padicComplexHomKernel]
        rw [this]; exact isClosed_singleton.preimage hfc
      have : (Z : Set F) = Subtype.val '' (Kf : Set V) := by ext x; simp [Z]
      rw [this]; exact hVc.isClosedMap_subtype_val _ h1
    have hgen : ∀ t : T, ((gen t : V) : F) ∈ Z := fun t =>
      ⟨gen t, (mem_padicComplexHomKernel _ hfh _).mpr (congrFun hf t), rfl⟩
    have hΔ : ∀ x : Δ, ((x : Γ) : F) ∈ Z := by
      intro x
      have hle : Subgroup.closure (T : Set Δ) ≤ Z.comap (Γ.subtype.comp Δ.subtype) :=
        (Subgroup.closure_le _).mpr fun t ht => hgen ⟨t, ht⟩
      exact hle (hT ▸ Subgroup.mem_top x)
    have hVZ : (V : Set F) ⊆ Z := by
      refine (hdense.open_subset_closure_inter hV).trans ?_
      refine closure_minimal (fun x hx => ?_) hZc
      exact hΔ ⟨⟨x, hx.2⟩, hx.1⟩
    apply Subtype.ext
    funext v
    obtain ⟨w, hw, hwv⟩ := hVZ v.2
    have : w = v := Subtype.ext hwv
    subst this
    exact (mem_padicComplexHomKernel _ hfh _).mp hw
  exact Module.Finite.of_injective L hinj

end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
