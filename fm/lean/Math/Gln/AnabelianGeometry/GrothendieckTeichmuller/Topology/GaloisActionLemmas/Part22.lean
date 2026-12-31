import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisActionLemmas.Part24

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem algebraPointsImplication1_holds : galoisTopologyStatement2 := by
  intro hH X Y _ _ O p hv hp
  have : Algebra.Smooth ℂ O := hv.sm
  let e : X ≃ₜ NonPolarizableAndCovers.Pts O := ComplexPointsHomeomorph O hv
  let q : C(Y, NonPolarizableAndCovers.Pts O) := ⟨e ∘ p, e.continuous.comp p.continuous⟩
  have hq : IsCoveringMap q := hp.1.homeomorph_comp e
  have hfin : ∀ φ, Finite (q ⁻¹' {φ}) := by
    intro φ
    obtain ⟨x, rfl⟩ := e.surjective φ
    have : q ⁻¹' {e x} = p ⁻¹' {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact e.injective.eq_iff
    rw [this]
    exact (hp.2 x).to_subtype
  obtain ⟨-, -, hh⟩ := hH.1 O Y q hq hfin
  have hj : Topology.IsEmbedding
      (fun (φ : NonPolarizableAndCovers.Pts (NonPolarizableAndCovers.IntFun q)) (a : NonPolarizableAndCovers.IntFun q) => φ.hom a) :=
    ⟨⟨rfl⟩, fun φ ψ h => AlgHom.ext fun a => congrFun h a⟩
  have hB : Topology.IsEmbedding (fun (y : Y) (b : NonPolarizableAndCovers.IntFun q) => b.1 y) :=
    hj.comp hh.isEmbedding
  have hsub : ∀ f ∈ NonPolarizableAndCovers.IntFun q, f ∈ IntegralFunctions O p :=
    mem_integralFunctions_of_mem_intFun O p q (fun y a => rfl)
  let res : (IntegralFunctions O p → ℂ) → (NonPolarizableAndCovers.IntFun q → ℂ) := fun g b => g ⟨b.1, hsub b.1 b.2⟩
  have hres : Continuous res := continuous_pi fun b => continuous_apply _
  have hF : Continuous (fun (y : Y) (f : IntegralFunctions O p) => f.1 y) :=
    continuous_pi fun f => f.1.continuous
  exact Topology.IsEmbedding.of_comp hF hres hB

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
