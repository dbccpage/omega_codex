import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
noncomputable section
namespace ArtinAllFields.Cx
open Ch
variable {p N : ℕ} {K R W W' : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
  (X : Side p K) (S : Set (Pl K)) (A : Set (Pos K)) (𝒮 : Submodule R (GA K N → W)) (𝒮' : Submodule R (GA K N → W'))
  (φ : List (GA K N) → (GA K N → W) → W')

def locCap (s : List (GA K N)) (f : GA K N → W) (x : GA K N) : W' := φ (s.map fun g => part S (x⁻¹ * g)) fun a => f (x * part S a)

def Side.ratCap (t : List (SubspaceFlagVertex K N)) : (GA K N → W) → GA K N → W' := locCap S φ (t.map fun v => X.emb v.g)

structure Side.IsSmoothCap : Prop where
  lin : ∀ s, LinOn 𝒮 (locCap S φ s)
  mem : ∀ s, ∀ f ∈ 𝒮, locCap S φ s f ∈ 𝒮'
  smooth : ∀ n, ∀ f ∈ 𝒮, IsLocallyConstant fun w : Fin n → GA K N => locCap S φ (.ofFn w) f
  null : ∀ t s, ∀ f ∈ 𝒮, f ∈ vanish R W (X.alive A t) → locCap S φ s f ∈ vanish R W' (X.alive A t)

variable {X S A 𝒮 𝒮' φ}
theorem Side.IsSmoothCap.isCap (h : X.IsSmoothCap S A 𝒮 𝒮' φ) (g : ℕ) : (X.sys 𝒮 A).IsCap (X.sys 𝒮' A) id id g (X.ratCap S φ) where
  act _ _ := rfl
  lin _ _ := h.lin _
  eqv γ t _ f _ := funext fun x => by
    have : ∀ v : SubspaceFlagVertex K N, (γ • v).g = γ * v.g := fun _ => rfl
    simp only [ratCap, locCap, sys, id, List.map_map, Function.comp_def, this, map_mul, mul_inv_rev, inv_inv, mul_assoc]
  sub _ _ _ _ f hf := h.mem _ f hf
  null s _ _ _ f hf z := by rw [List.map_id]; exact h.null s _ f hf z

end ArtinAllFields.Cx
