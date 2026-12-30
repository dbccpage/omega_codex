import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.ExteriorValue
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.Defs
namespace ArtinAllFields.CyclicPatchedModules.Frame.Over
open CategoryTheory Ideal
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {r p q : ℕ} {E X : Cx A} {Φ : Frame r E X}
  {u dL : Fin (r + 1) → A} {σ : Fin (r + 1)} {g j : ℤ} {𝔯 𝔞 : Ideal A} {L : Bool → A} {L' : A}

theorem acyclic (h : Φ.Over p q u σ g j 𝔯 L dL) (hp : Reg 𝔯 (p : A)) (hL : IsUnit (L false)) (i : ℤ) : cyc X ⊥ i ≤ boundary₂ X ⊥ i := ExteriorSigns.acyclic h hp hL i

theorem exterior (h : Φ.Over p q u σ g j 𝔯 L dL) (d : IsSimple p σ 𝔯 (L false) L' dL) (hq : L true - L false - q * L' ∈ 𝔯) :
    IsExterior p u Φ.capX (j - g) (𝔯 ⊔ span {(p : A), L false}) dL := 
  let ⟨_, _, _, C⟩ := ExteriorSigns.exists_exteriorFunctional_data h d.reg_p d.reg_L; C.exterior d hq

theorem top (h : Φ.Over p q u σ g j 𝔯 L dL) (d : IsSimple p σ 𝔯 (L false) L' dL) (hq : L true - L false - q * L' ∈ 𝔯)
    (t : IsTop X ⊥ (j - g) 𝔞) :
    𝔞 ⊔ ParameterIdeal u = 𝔯 ⊔ span {L false} ∧ ∃ x, (∀ a, u a * x ∈ 𝔞) ∧ x - q * L' ∈ 𝔯 ⊔ span {L false} := 
  let ⟨_, _, _, C⟩ := ExteriorSigns.exists_exteriorFunctional_data h d.reg_p d.reg_L; C.top d hq t

theorem value (h : Φ.Over p q u σ g j 𝔯 L dL) (d : IsSimple p σ 𝔯 (L false) L' dL) (hq : L true - L false - q * L' ∈ 𝔯)
    {f : Φ.FrameOperator} (hf : f.IsBdry u g) {a b : A} (ha : HasVal (ParameterIdeal u) j f.onE a) (hb : HasVal ⊥ (j - g) f.onX b) :
    b - a ∈ 𝔯 ⊔ span {L false} := 
  let ⟨_, _, _, C⟩ := ExteriorSigns.exists_exteriorFunctional_data h d.reg_p d.reg_L; C.value d hq hf ha hb

end ArtinAllFields.CyclicPatchedModules.Frame.Over
