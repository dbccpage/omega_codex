import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.HeisenbergGroup.Main

noncomputable section

namespace PadicSections.G.HeisenbergCorollary

open PadicSections.G.ThetaVarieties

theorem heisenberg_eigenvectors_translate_of_isotropic {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {M : Type} [AddCommGroup M]
    (L : IntermediateField K Ω) [IsAlgClosed L] {G : Type} [AddCommGroup G] [Finite G]
    (V : Submodule L (M → Ω)) [FiniteDimensional L V]
    (Φ : G → (M → Ω) →ₗ[L] (M → Ω)) (hstab : ∀ x, ∀ v ∈ V, Φ x v ∈ V)
    (hinj : ∀ x v, Φ x v = 0 → v = 0)
    (e : G → G → Lˣ) (hcard : (Nat.card G : L) ≠ 0) (hnd : ∀ a, (∀ b, e a b = 1) → a = 0)
    (hcomm : ∀ a b, ∀ v ∈ V, Φ a (Φ b v) = (e a b : L) • Φ b (Φ a v))
    (hadd : ∀ a b, ∃ c : Lˣ, ∀ v ∈ V, Φ (a + b) v = (c : L) • Φ a (Φ b v))
    (hdim : Module.finrank L V ^ 2 = Nat.card G)
    (W : AddSubgroup G) (hiso : ∀ a ∈ W, ∀ b ∈ W, e a b = 1)
    {g f' : M → Ω} (hg : g ∈ V) (hf' : f' ∈ V) (hg0 : g ≠ 0) (hf0 : f' ≠ 0)
    (μ μ' : G → L) (hμ : ∀ a ∈ W, Φ a g = μ a • g) (hμ' : ∀ a ∈ W, Φ a f' = μ' a • f')
    (hperp : ∀ b, (∀ a ∈ W, e a b = 1) → ∃ c : L, Φ b g = c • g) :
    ∃ b : G, ∃ c : L, f' = c • Φ b g := by
  classical
  have hinj' : ∀ x, Function.Injective ((Φ x).restrict (hstab x)) := by
    intro x
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    exact hinj x v (congrArg Subtype.val hv)
  let Tq : G → V ≃ₗ[L] V := fun x => LinearEquiv.ofInjectiveEndo _ (hinj' x)
  have hT : ∀ x (v : V), ((Tq x v : V) : M → Ω) = Φ x v := fun x v => rfl
  have H := heisenbergEigenspaceStatement_holds L G V e Tq hcard hnd
    (fun a b v => Subtype.ext (by rw [SetLike.val_smul, hT, hT, hT, hT]; exact hcomm a b v.1 v.2))
    (fun a b => by
      obtain ⟨c, hc⟩ := hadd a b
      exact ⟨c, fun v => Subtype.ext (by rw [SetLike.val_smul, hT, hT, hT]; exact hc v.1 v.2)⟩)
    hdim W hiso
  let g' : V := ⟨g, hg⟩
  let f'' : V := ⟨f', hf'⟩
  have hgE : g' ∈ JointEigenspace₅ Tq W μ := by
    refine Submodule.mem_iInf _ |>.2 fun a => Submodule.mem_iInf _ |>.2 fun ha => ?_
    refine Module.End.mem_eigenspace_iff.2 (Subtype.ext ?_)
    rw [SetLike.val_smul]
    exact hμ a ha
  have hfE : f'' ∈ JointEigenspace₅ Tq W μ' := by
    refine Submodule.mem_iInf _ |>.2 fun a => Submodule.mem_iInf _ |>.2 fun ha => ?_
    refine Module.End.mem_eigenspace_iff.2 (Subtype.ext ?_)
    rw [SetLike.val_smul]
    exact hμ' a ha
  have hne : JointEigenspace₅ Tq W μ ≠ ⊥ := by
    intro h0
    rw [h0, Submodule.mem_bot] at hgE
    exact hg0 (congrArg Subtype.val hgE)
  have hne' : JointEigenspace₅ Tq W μ' ≠ ⊥ := by
    intro h0
    rw [h0, Submodule.mem_bot] at hfE
    exact hf0 (congrArg Subtype.val hfE)
  obtain ⟨-, -, htrans, hirr⟩ := H.2 μ hne
  obtain ⟨b, hb⟩ := htrans μ' hne'
  have hspan : (L ∙ g') = JointEigenspace₅ Tq W μ := by
    rcases hirr (L ∙ g') ((Submodule.span_singleton_le_iff_mem _ _).2 hgE) (fun b' hb' => by
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem,
        Submodule.mem_span_singleton]
      obtain ⟨c, hc⟩ := hperp b' hb'
      exact ⟨c, Subtype.ext (by rw [SetLike.val_smul]; exact hc.symm)⟩) with h0 | h0
    · exfalso
      exact hg0 (congrArg Subtype.val (Submodule.span_singleton_eq_bot.1 h0))
    · exact h0
  rw [← hb, ← hspan] at hfE
  obtain ⟨v, hv, hvf⟩ := Submodule.mem_map.1 hfE
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  refine ⟨b, c, ?_⟩
  rw [LinearEquiv.coe_coe, map_smul] at hvf
  have := congrArg Subtype.val hvf
  rw [SetLike.val_smul, hT] at this
  exact this.symm

end PadicSections.G.HeisenbergCorollary

end
