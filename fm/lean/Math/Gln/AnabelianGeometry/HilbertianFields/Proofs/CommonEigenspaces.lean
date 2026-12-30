import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.CommonEigenspaces
open Module
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V) (C : Subgroup G)

def CommonEigenspace₃ (χ : C → k) : Submodule k V := ⨅ a : C, End.eigenspace (ρ a) (χ a)
theorem mem_commonEigenspace₃ {χ : C → k} {v : V} : v ∈ CommonEigenspace₃ ρ C χ ↔ ∀ a : C, ρ a v = χ a • v := by
  simp only [CommonEigenspace₃, Submodule.mem_iInf, End.mem_eigenspace_iff]

theorem representation_apply_apply (g h : G) (v : V) : ρ g (ρ h v) = ρ (g * h) v := by
  rw [map_mul]
  rfl

theorem exists_commonEigenspace_ne_bot [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V] (hc : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a) :
    ∃ χ, CommonEigenspace₃ ρ C χ ≠ ⊥ := by
  obtain ⟨W, ⟨W0, Wi⟩, mn⟩ := (wellFounded_lt (α := Submodule k V)).has_min
    {W | W ≠ ⊥ ∧ ∀ a ∈ C, ∀ v ∈ W, ρ a v ∈ W} ⟨⊤, top_ne_bot, fun _ _ _ _ => Submodule.mem_top⟩
  have := Submodule.nontrivial_iff_ne_bot.2 W0
  have key : ∀ a : C, ∃ c : k, W ≤ End.eigenspace (ρ a) c := fun a => by
    obtain ⟨c, hc'⟩ := End.exists_eigenvalue ((ρ a).restrict (Wi a a.2))
    obtain ⟨v, hv⟩ := hc'.exists_hasEigenvector
    refine ⟨c, inf_eq_left.1 (by_contra fun n => mn (W ⊓ End.eigenspace (ρ a) c) ⟨?_, fun b hb u hu => ⟨Wi b hb u hu.1, ?_⟩⟩
      (lt_of_le_of_ne inf_le_left n))⟩
    · exact (Submodule.ne_bot_iff _).2 ⟨v, ⟨v.2, End.mem_eigenspace_iff.2 (congrArg Subtype.val hv.apply_eq_smul)⟩,
        fun z => hv.2 (Subtype.ext z)⟩
    · refine End.mem_eigenspace_iff.2 ?_
      rw [representation_apply_apply, hc a a.2 b hb, ← representation_apply_apply, End.mem_eigenspace_iff.1 hu.2, map_smul]
  choose χ hχ using key
  exact ⟨χ, fun z => W0 (le_bot_iff.1 (z ▸ le_iInf hχ))⟩

theorem iSupIndep_commonEigenspace (hc : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a) : iSupIndep (CommonEigenspace₃ ρ C) := by
  refine (End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun a : C => ρ a) fun a b φ =>
    End.mapsTo_maxGenEigenspace_of_comm ?_ φ).mono fun χ => iInf_mono fun a => (End.genEigenspace (ρ a) (χ a)).monotone le_top
  show ρ b * ρ a = ρ a * ρ b
  rw [← map_mul, ← map_mul, hc a a.2 b b.2]

variable [n : C.Normal]
def conjugateCharacter₃ (g : G) (χ : C → k) : C → k := fun a => χ ⟨g⁻¹ * a * g, n.conj_mem' _ a.2 g⟩
theorem apply_mem_commonEigenspace_conjugateCharacter (g : G) {χ : C → k} {v : V} (h : v ∈ CommonEigenspace₃ ρ C χ) : ρ g v ∈ CommonEigenspace₃ ρ C (conjugateCharacter₃ C g χ) := by
  refine (mem_commonEigenspace₃ ρ C).2 fun a => ?_
  have e := (mem_commonEigenspace₃ ρ C).1 h ⟨g⁻¹ * a * g, n.conj_mem' _ a.2 g⟩
  rw [conjugateCharacter₃, ← map_smul, ← e, representation_apply_apply, representation_apply_apply]
  congr 2
  show _ = g * (g⁻¹ * a * g)
  group

@[reducible] def occurringCharacterAction : MulAction G {χ : C → k // CommonEigenspace₃ ρ C χ ≠ ⊥} where
  smul g χ := ⟨conjugateCharacter₃ C g χ.1, by
    obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 χ.2
    refine (Submodule.ne_bot_iff _).2 ⟨_, apply_mem_commonEigenspace_conjugateCharacter ρ C g hv, fun z => v0 ?_⟩
    have := congrArg (ρ g⁻¹) z
    rwa [representation_apply_apply, inv_mul_cancel, map_one, map_zero] at this⟩
  one_smul χ := Subtype.ext (funext fun a => congrArg χ.1 (Subtype.ext (show (1 : G)⁻¹ * a * 1 = a by group)))
  mul_smul g h χ := Subtype.ext (funext fun a => congrArg χ.1 (Subtype.ext
    (show (g * h)⁻¹ * a * (g * h) = h⁻¹ * (g⁻¹ * a * g) * h by group)))

theorem exists_normal_index_le_factorial_stable_subspace [IsAlgClosed k] [FiniteDimensional k V] (hc : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a)
    (hs : ∃ a ∈ C, ¬ ∃ c : k, ∀ v, ρ a v = c • v) : ∃ B : Subgroup G, B.Normal ∧ B.index ≤ (finrank k V).factorial ∧
      ∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g ∈ B, ∀ v ∈ W, ρ g v ∈ W := by
  obtain ⟨a, ha, hs⟩ := hs
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun _ => hs ⟨0, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨χ, hχ⟩ := exists_commonEigenspace_ne_bot ρ C hc
  let _ := occurringCharacterAction ρ C
  let _ := (iSupIndep_commonEigenspace ρ C hc).fintypeNeBotOfFiniteDimensional
  refine ⟨(MulAction.toPermHom G {χ : C → k // CommonEigenspace₃ ρ C χ ≠ ⊥}).ker, inferInstance, ?_, CommonEigenspace₃ ρ C χ, hχ, fun z => hs
    ⟨χ ⟨a, ha⟩, fun v => (mem_commonEigenspace₃ ρ C).1 (z ▸ Submodule.mem_top) ⟨a, ha⟩⟩, fun g hg v hv => ?_⟩
  · rw [Subgroup.index_ker]
    refine (Subgroup.card_le_card_group _).trans ?_
    rw [Nat.card_perm, Nat.card_eq_fintype_card]
    exact Nat.factorial_le (iSupIndep_commonEigenspace ρ C hc).subtype_ne_bot_le_finrank
  · have e0 := DFunLike.congr_fun (MonoidHom.mem_ker.1 hg) (⟨χ, hχ⟩ : {χ : C → k // CommonEigenspace₃ ρ C χ ≠ ⊥})
    have e : conjugateCharacter₃ C g χ = χ := congrArg Subtype.val e0
    have := apply_mem_commonEigenspace_conjugateCharacter ρ C g hv
    rwa [e] at this
end HilbertianFields.HilbertianProofs.CommonEigenspaces
