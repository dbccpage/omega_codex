import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.LebesgueNumber.IteratedSubdivision
noncomputable section
namespace ArtinSoluble.L.FE
open Filter Topology ArtinGalois.Z
open scoped Classical
open ArtinSoluble.Z.K (cob)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {c c' : ℝ} {A : Type} [AddCommGroup A]

theorem Cyc.exists_small (std : X.Std) {D} (h : Cyc X c D) (O : X.Z → Set X.H) (hO : ∀ z, z.1 ∈ X.cone → O z ∈ 𝓝 z.1) : ∃ D', Cyc X c D' ∧
    (∀ σ ∈ D'.support, ∃ z, z.1 ∈ X.cone ∧ ∀ i, (σ i).1 ∈ O z ∧ (σ i).2 = z.2) ∧
    ∀ {A : Type} [AddCommGroup A] {f : List X.Z → A}, Adm X c f → ev D' f = ev D f := by
  have e : hm (fun a b : Fin N => if a = b then (1 : ℝ) else 0) = 1 := by
    ext a b
    rcases eq_or_ne a b with rfl | h
    · simp [hm]
    · simp [hm, h, Ne.symm h]
  have ne : X.cone.Nonempty := ⟨fun _ a b => if a = b then 1 else 0, fun _ => by
    open scoped ComplexOrder in exact e ▸ Matrix.PosDef.one⟩
  obtain ⟨D', ok, st, sm, e⟩ := IteratedSubdivision.main ne D h.ok h.stokes O hO
  exact ⟨D', ⟨ok, st⟩, sm, fun hf => e hf.toRel hf.coboundaryEqZero⟩

end ArtinSoluble.L.FE
