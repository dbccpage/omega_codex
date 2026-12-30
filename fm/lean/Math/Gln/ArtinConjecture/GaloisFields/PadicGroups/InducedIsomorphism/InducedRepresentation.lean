import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducedIsomorphism.Pullback
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
noncomputable section
namespace ArtinGaloisProofs.LocalInductionIsomorphism

theorem isIrr_of {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (h : SymplecticTransfer.Irred π) : π.IsIrreducible := by
  obtain ⟨hn, hW⟩ := h
  have : Nontrivial (Subrepresentation π) :=
    ⟨⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule e)⟩⟩
  exact ⟨fun W => (hW W.toSubmodule fun g x hx => W.apply_mem_toSubmodule g hx).imp
    (fun e => Subrepresentation.toSubmodule_injective e) (fun e => Subrepresentation.toSubmodule_injective e)⟩

section tr
variable {K : Type} [Field K] [NumberField K] {k : Type} [Field k] [NumberField k] {w : AdelicSymplecticBasics.Pl K}
  {v : AdelicSymplecticBasics.Pl k} {c : AdelicSymplecticBasics.Fv K w ≃+* AdelicSymplecticBasics.Fv k v} {n : ℕ} {β : SymplecticTransfer.Blocks n}
  {π : ∀ i, Rp (GLv (β.B i) v)} {z : Fin β.r → ℂ}

theorem gm_symm_gm (g : GLv (Fin n) w) : AutomorphicRepresentationsGL.Ld.gm c.symm (AutomorphicRepresentationsGL.Ld.gm c g) = g := by
  ext i j; simp [AutomorphicRepresentationsGL.Ld.gm, Matrix.GeneralLinearGroup.map]

theorem dn_mem (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) {f : GLv (Fin n) w → ⨂[ℂ] i, (π i).Y}
    (hf : f ∈ ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.Ld.pull c (π i)) z) : f ∘ AutomorphicRepresentationsGL.Ld.gm c.symm ∈ ParabolicInducedSpace β π z := by
  have := AutomorphicRepresentationsGL.Lc.mem_I.1 (h.symm.ind hf)
  exact AutomorphicRepresentationsGL.Lc.mem_I.2 ⟨this.1, fun l p g e => (this.2 l p g e).trans
    (congrArg (fun A => (_ • PiTensorProduct.map A) _) (funext fun i => congrArg (π i).π (AutomorphicRepresentationsGL.Ld.gm_gm _)))⟩

theorem irr_back (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c)
    (hirr : ∀ W ≤ ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.Ld.pull c (π i)) z, SymplecticTransfer.IsRightInvariantSpace W → W = ⊥ ∨ W = ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.Ld.pull c (π i)) z) :
    ∀ W ≤ ParabolicInducedSpace β π z, SymplecticTransfer.IsRightInvariantSpace W → W = ⊥ ∨ W = ParabolicInducedSpace β π z := by
  intro W hW hR
  let Φ : (GLv (Fin n) v → ⨂[ℂ] i, (π i).Y) →ₗ[ℂ] (GLv (Fin n) w → ⨂[ℂ] i, (π i).Y) :=
    LinearMap.funLeft ℂ _ (AutomorphicRepresentationsGL.Ld.gm c)
  have hW' : W.map Φ ≤ ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.Ld.pull c (π i)) z := by
    rintro _ ⟨f, hf, rfl⟩; exact h.ind (hW hf)
  have hR' : SymplecticTransfer.IsRightInvariantSpace (W.map Φ) := by
    rintro g _ ⟨f, hf, rfl⟩
    refine ⟨SymplecticTransfer.rt (AutomorphicRepresentationsGL.Ld.gm c g) f, hR _ f hf, ?_⟩
    funext x
    simp [Φ, SymplecticTransfer.rt, LinearMap.funLeft, map_mul]
  rcases hirr _ hW' hR' with e | e
  · left
    rw [eq_bot_iff]
    intro f hf
    have h0 : Φ f = 0 := by
      have : Φ f ∈ W.map Φ := ⟨f, hf, rfl⟩
      rw [e] at this
      exact (Submodule.mem_bot ℂ).1 this
    rw [Submodule.mem_bot]
    funext x
    obtain ⟨y, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := c) x
    exact congrFun h0 y
  · right
    refine le_antisymm hW fun f hf => ?_
    have : Φ f ∈ W.map Φ := e ▸ h.ind hf
    obtain ⟨f', hf', e'⟩ := this
    have : f' = f := by
      funext x
      obtain ⟨y, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := c) x
      exact congrFun e' y
    exact this ▸ hf'

theorem ne_back (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (hne : ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.Ld.pull c (π i)) z ≠ ⊥) : ParabolicInducedSpace β π z ≠ ⊥ := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine fun e => hf0 ?_
  have h1 := dn_mem h hf
  rw [e, Submodule.mem_bot] at h1
  funext x
  have := congrFun h1 (AutomorphicRepresentationsGL.Ld.gm c x)
  simpa [Function.comp, gm_symm_gm] using this

abbrev rep (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (z : Fin β.r → ℂ) : Rp (GLv (Fin n) v) :=
  AutomorphicComparison.invariantSubrepresentation (ParabolicInducedSpace β π z) (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π z)

theorem rep_apply (g : GLv (Fin n) v) (f : ParabolicInducedSpace β π z) :
    @Subtype.val _ (· ∈ ParabolicInducedSpace β π z) ((rep β π z).π g f) = SymplecticTransfer.rt g f.1 := rfl

theorem quo_pull (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) : Quo (ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.Ld.pull c (π i)) z) (AutomorphicRepresentationsGL.Ld.pull c (rep β π z)) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (ParabolicInducedSpace β π z)
  let pr := Submodule.linearProjOfIsCompl _ C hC
  refine ⟨pr ∘ₗ LinearMap.funLeft ℂ _ (AutomorphicRepresentationsGL.Ld.gm c.symm), ?_, ?_⟩
  · rw [eq_top_iff]
    rintro y -
    refine ⟨y.1 ∘ AutomorphicRepresentationsGL.Ld.gm c, h.ind y.2, ?_⟩
    have e : (y.1 ∘ AutomorphicRepresentationsGL.Ld.gm c) ∘ AutomorphicRepresentationsGL.Ld.gm c.symm = y.1 := funext fun g => congrArg y.1 (AutomorphicRepresentationsGL.Ld.gm_gm g)
    show pr ((y.1 ∘ AutomorphicRepresentationsGL.Ld.gm c) ∘ AutomorphicRepresentationsGL.Ld.gm c.symm) = y
    rw [e]
    exact Submodule.linearProjOfIsCompl_apply_left hC y
  · intro g f hf
    have h1 : f ∘ AutomorphicRepresentationsGL.Ld.gm c.symm ∈ ParabolicInducedSpace β π z := dn_mem h hf
    have h2 : SymplecticTransfer.rt g f ∘ AutomorphicRepresentationsGL.Ld.gm c.symm ∈ ParabolicInducedSpace β π z := dn_mem h (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _ g f hf)
    show pr (SymplecticTransfer.rt g f ∘ AutomorphicRepresentationsGL.Ld.gm c.symm) = (rep β π z).π (AutomorphicRepresentationsGL.Ld.gm c g) (pr (f ∘ AutomorphicRepresentationsGL.Ld.gm c.symm))
    rw [show pr (SymplecticTransfer.rt g f ∘ AutomorphicRepresentationsGL.Ld.gm c.symm) = ⟨_, h2⟩ from Submodule.linearProjOfIsCompl_apply_left hC ⟨_, h2⟩,
      show pr (f ∘ AutomorphicRepresentationsGL.Ld.gm c.symm) = ⟨_, h1⟩ from Submodule.linearProjOfIsCompl_apply_left hC ⟨_, h1⟩]
    apply Subtype.ext
    funext x
    show f (AutomorphicRepresentationsGL.Ld.gm c.symm x * g) = f (AutomorphicRepresentationsGL.Ld.gm c.symm (x * AutomorphicRepresentationsGL.Ld.gm c g))
    rw [map_mul, gm_symm_gm]
end tr

end ArtinGaloisProofs.LocalInductionIsomorphism
