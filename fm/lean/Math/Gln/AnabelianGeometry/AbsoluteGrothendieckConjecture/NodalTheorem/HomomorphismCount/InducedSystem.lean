import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.ConnectedUniqueness

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
noncomputable section

theorem hom_ext_of_surfaceGenerators {D P : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group P] {g m : ℕ}
    {α β : Fin g → D} {z : Fin m → D} (h : Gens α β z) (f f' : D →* P) (hf : IsLocallyConstant f)
    (hf' : IsLocallyConstant f') (ha : ∀ i, f (α i) = f' (α i)) (hb : ∀ i, f (β i) = f' (β i))
    (hz : ∀ j, f (z j) = f' (z j)) : f = f' := by
  have hcl : IsClosed ((f.eqLocus f' : Subgroup D) : Set D) := by
    have := ((hf.comp₂ hf' fun x y => x * y⁻¹).isClopen_fiber 1).isClosed
    convert this using 1
    ext x
    exact mul_inv_eq_one.symm
  have hle : Subgroup.closure (Set.range α ∪ Set.range β ∪ Set.range z) ≤ f.eqLocus f' := by
    rw [Subgroup.closure_le]
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [ha i, hb i, hz i]
  have := Subgroup.topologicalClosure_minimal _ hle hcl
  rw [h.2] at this
  exact MonoidHom.ext fun x => this (Subgroup.mem_top x)

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} (G : CuspidalGraphOfGroups F k n)
  {P : Type} [Group P]

theorem flagGenerator_ev_eq_z (v : Fin (G.r + 1)) (j : Fin (G.nv v)) : zb G (G.ev v j).1 = G.z v j := by
  have : ∀ b : {b : GraphFlag k n // G.vx b = v}, zb G b.1 = G.z v ((G.ev v).symm b) := by
    rintro ⟨b, rfl⟩
    rfl
  rw [this, Equiv.symm_apply_apply]

def conjRestrictHom (ψ : F →* P) (q : P) (D : Subgroup F) : D →* P := (MulAut.conj q⁻¹).toMonoidHom.comp (ψ.comp D.subtype)

theorem conjRestrictHom_apply (ψ : F →* P) (q : P) (D : Subgroup F) (d : D) : conjRestrictHom ψ q D d = q⁻¹ * ψ d * q := by
  simp [conjRestrictHom]

theorem φ_lc {ψ : F →* P} (h : IsLocallyConstant ψ) (q : P) (D : Subgroup F) : IsLocallyConstant (conjRestrictHom ψ q D) := by
  have : (conjRestrictHom ψ q D : D → P) = (fun x => q⁻¹ * x * q) ∘ ψ ∘ Subtype.val := funext (conjRestrictHom_apply ψ q D)
  rw [this]
  exact (h.comp_continuous continuous_subtype_val).comp _

variable {G}
theorem inducingPair_unique_of_normalised {p : ℕ} [Fact p.Prime] {x : Fin n → F} (hW : HasCompatibleGeneratingSystems G x) (hC : G.Conn p)
    {a a' : ∀ v : Fin (G.r + 1), Fin (G.gv v) → P} {ξ : GraphFlag k n → P} {s : Fin k → P}
    (u u' : (F →* P) × (Fin (G.r + 1) → P)) (h1 : IsLocallyConstant u.1) (h1' : IsLocallyConstant u'.1)
    (h0 : u.2 0 = 1) (h0' : u'.2 0 = 1) (h : Ind G a a' ξ s u.1 u.2) (h' : Ind G a a' ξ s u'.1 u'.2) : u = u' := by
  have hφ : ∀ v, conjRestrictHom u.1 (u.2 v) (G.D v) = conjRestrictHom u'.1 (u'.2 v) (G.D v) := fun v => by
    refine hom_ext_of_surfaceGenerators (hW.1 v).2.2.1 _ _ (φ_lc h1 _ _) (φ_lc h1' _ _) (fun i => ?_) (fun i => ?_) (fun j => ?_)
    · rw [conjRestrictHom_apply, conjRestrictHom_apply, (h.1 v i).1, (h'.1 v i).1]; group
    · rw [conjRestrictHom_apply, conjRestrictHom_apply, (h.1 v i).2, (h'.1 v i).2]; group
    · rw [conjRestrictHom_apply, conjRestrictHom_apply, ← flagGenerator_ev_eq_z, h.2.1, h'.2.1, (G.ev v j).2]; group
  refine MarkedGraphOfGroups.Ps.over_unique_of_connected G hC (fun v => conjRestrictHom u.1 (u.2 v) (G.D v)) s u u' h1 h1' h0 h0' ⟨fun v d => ?_, h.2.2⟩
    ⟨fun v d => ?_, h'.2.2⟩
  · rw [conjRestrictHom_apply]; group
  · beta_reduce; rw [hφ, conjRestrictHom_apply]; group

theorem exists_tuple_inducing_hom {x : Fin n → F} (hW : HasCompatibleGeneratingSystems G x) {c : Fin k → ℕ} (hE : EdgeExponentCondition G P c) (ψ : F →* P)
    (hψ : IsLocallyConstant ψ) (q : Fin (G.r + 1) → P) :
    ∃ (a a' : ∀ v : Fin (G.r + 1), Fin (G.gv v) → P) (ξ : GraphFlag k n → P) (s : Fin k → P),
      SatisfiesGraphRelations G c a a' ξ s ∧ Ind G a a' ξ s ψ q := by
  refine ⟨fun v i => conjRestrictHom ψ (q v) (G.D v) (G.α v i), fun v i => conjRestrictHom ψ (q v) (G.D v) (G.β v i),
    fun b => (q (G.vx b))⁻¹ * ψ (zb G b) * q (G.vx b), fun e => (q (G.vt e))⁻¹ * ψ (G.t e) * q (G.vo e),
    ⟨fun v => ?_, fun e => ?_⟩, fun v i => ⟨?_, ?_⟩, fun b => by group, fun e => by group⟩
  · have h1 := MarkedGraphOfGroups.Ps.ps_map_rel (conjRestrictHom ψ (q v) (G.D v)) (G.α v) (G.β v) (G.z v)
    rw [(hW.1 v).2.2.1.1, map_one] at h1
    rw [h1]
    congr 1
    funext j
    beta_reduce
    rw [Function.comp_apply (f := conjRestrictHom ψ (q v) (G.D v)), conjRestrictHom_apply, flagGenerator_ev_eq_z, (G.ev v j).2]
  · have h1 := hE ψ hψ e
    rw [map_mul, map_mul, map_mul, map_pow, map_inv] at h1
    have h2 : ∀ (y w : P) (m : ℕ), (w⁻¹ * y * w) ^ m = w⁻¹ * y ^ m * w := fun y w m => by
      simpa using conj_pow (a := w⁻¹) (b := y) (i := m)
    show (q (G.vt e))⁻¹ * ψ (G.t e) * q (G.vo e) * ((q (G.vo e))⁻¹ * _ * q (G.vo e)) ^ c e *
      ((q (G.vt e))⁻¹ * ψ (G.t e) * q (G.vo e))⁻¹ * ((q (G.vt e))⁻¹ * _ * q (G.vt e)) = 1
    rw [h2, eq_inv_of_mul_eq_one_right h1]
    generalize ψ (zb G (Sum.inl (e, false))) ^ c e = w
    group
  · beta_reduce; rw [conjRestrictHom_apply]; group
  · beta_reduce; rw [conjRestrictHom_apply]; group

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
