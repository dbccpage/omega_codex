import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FiniteLevelTraceDefs

variable {D : Type} [Group D] [TopologicalSpace D]

def ContinuousHomToZMod (U : Subgroup D) (q : ℕ) : Submodule (ZMod q) (U → ZMod q) where
  carrier := {f | (∀ a b, f (a * b) = f a + f b) ∧
    ∃ V : Subgroup D, IsOpen (V : Set D) ∧ ∀ u : U, (u : D) ∈ V → f u = 0}
  add_mem' := by
    rintro f f' ⟨h1, V, hV, hV'⟩ ⟨h1', V', hW, hW'⟩
    refine ⟨fun a b => by simp only [Pi.add_apply, h1, h1']; abel, V ⊓ V', hV.inter hW,
      fun u hu => by simp [hV' u hu.1, hW' u hu.2]⟩
  zero_mem' := ⟨fun a b => by simp, ⊤, isOpen_univ, fun u _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨h1, V, hV, hV'⟩
    exact ⟨fun a b => by simp [h1, mul_add], V, hV, fun u hu => by simp [hV' u hu]⟩

def twConj (α : D ≃* D) (g u : D) : D := α.symm (g⁻¹ * u * g)

def Stable (α : D ≃* D) (U : Subgroup D) : Prop := ∀ u : D, u ∈ U ↔ α u ∈ U

lemma twConj_mem {α : D ≃* D} {U : Subgroup D} (hN : U.Normal) (hS : Stable α U) (g : D)
    (u : U) : twConj α g u ∈ U := by
  rw [hS, twConj, MulEquiv.apply_symm_apply]
  simpa [mul_assoc] using hN.conj_mem _ u.2 g⁻¹

def twistedConjAction (α : D ≃* D) {U : Subgroup D} (hN : U.Normal) (hS : Stable α U) (g : D) (q : ℕ)
    [IsTopologicalGroup D] (hc : Continuous α.symm) : ContinuousHomToZMod U q →ₗ[ZMod q] ContinuousHomToZMod U q where
  toFun f := ⟨fun u => f.1 ⟨twConj α g u, twConj_mem hN hS g u⟩, by
    obtain ⟨h1, V, hV, hV'⟩ := f.2
    refine ⟨fun a b => ?_, ?_⟩
    · have : (⟨twConj α g ↑(a * b), twConj_mem hN hS g (a * b)⟩ : U) =
          ⟨twConj α g a, twConj_mem hN hS g a⟩ * ⟨twConj α g b, twConj_mem hN hS g b⟩ := by
        ext; simp [twConj, mul_assoc]
      show f.1 _ = f.1 _ + f.1 _
      rw [this, h1]
    · have ho : IsOpen ((fun u : D => twConj α g u) ⁻¹' (V : Set D)) := by
        apply hV.preimage
        unfold twConj
        exact hc.comp ((continuous_const.mul continuous_id).mul continuous_const)
      refine ⟨V.comap ((α.symm.toMonoidHom).comp (MulAut.conj g⁻¹).toMonoidHom), ?_, ?_⟩
      · convert ho using 1
        ext u; simp [twConj, MulAut.conj_apply, mul_assoc]
      · intro u hu
        apply hV'
        simpa [twConj, MulAut.conj_apply, mul_assoc] using hu⟩
  map_add' f f' := by ext u; simp
  map_smul' c f := by ext u; simp

def twistedCentralizerCard (α : D ≃* D) (U : Subgroup D) (g : D) : ℕ :=
  Nat.card {h : D ⧸ U // ∃ h' : D, (h' : D ⧸ U) = h ∧ g⁻¹ * (h' * g * (α h')⁻¹) ∈ U}

def TwSim (α : D ≃* D) (U : Subgroup D) (g g' : D) : Prop :=
  ∃ h : D, g'⁻¹ * (h * g * (α h)⁻¹) ∈ U

def ContinuousOneCocycles {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] (ρ : Representation k D M) :
    Submodule k (D → M) where
  carrier := {z | (∀ g h, z (g * h) = z g + ρ g (z h)) ∧
    ∃ V : Subgroup D, IsOpen (V : Set D) ∧ ∀ v ∈ V, z v = 0}
  add_mem' := by
    rintro a b ⟨ha, V, hV, hV'⟩ ⟨hb, V', hW, hW'⟩
    refine ⟨fun g h => ?_, V ⊓ V', hV.inter hW, fun v hv => by simp [hV' v hv.1, hW' v hv.2]⟩
    have h1 := ha g h
    have h2 := hb g h
    simp only [Pi.add_apply, map_add]
    rw [h1, h2]; abel
  zero_mem' := ⟨fun g h => by simp, ⊤, isOpen_univ, fun v _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨ha, V, hV, hV'⟩
    refine ⟨fun g h => ?_, V, hV, fun v hv => by simp [hV' v hv]⟩
    have h1 := ha g h
    simp only [Pi.smul_apply, map_smul]
    rw [h1, smul_add]

def Coc {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] (ρ : Representation k D M) :
    Submodule k (D → M) where
  carrier := {z | ∀ g h, z (g * h) = z g + ρ g (z h)}
  add_mem' := by
    intro a b ha hb g h
    have h1 := ha g h
    have h2 := hb g h
    simp only [Pi.add_apply, map_add]
    rw [h1, h2]; abel
  zero_mem' := by intro g h; simp
  smul_mem' := by
    intro c a ha g h
    have h1 := ha g h
    simp only [Pi.smul_apply, map_smul]
    rw [h1, smul_add]

end FiniteLevelTraceDefs
end G
end PadicSections
