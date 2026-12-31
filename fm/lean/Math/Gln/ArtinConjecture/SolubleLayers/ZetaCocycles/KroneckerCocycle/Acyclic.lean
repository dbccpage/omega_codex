import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Depth.TorsionLineBundles
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.Main
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.MultiplicativeCharacter
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K

section
variable {J I : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {U : I → Set (J → ℂ)} {U₀ : Set (J → ℂ)}

def bundle (y : AddChar L ℂ) (U : Set (J → ℂ)) : Set ((J → ℂ) → ℂ) :=
  {G | (∃ L' ≤ L, IsReg L' U G) ∧ ∀ a : L, ∀ z ∈ U, G (z + a) = y a * G z}

theorem IsAff.exactAt (h₀ : IsAff L U₀) (h : ∀ i, IsAff L (U i)) (s : Finset (J → ℂ))
    (hc : ∀ z ∈ U₀, (∃ i, z ∈ U i) ∨ ∃ x ∈ s, z - x ∈ L) {r : ℕ} (hr : s = ∅ ∨ r < Fintype.card J) :
    ExactAt (fun s => {G | IsReg L (U₀ ∩ meet U s) G}) (fun s => {G | EqOn G 0 (U₀ ∩ meet U s)}) r :=
  Depth.exactAt_aff h₀ h s hc hr

theorem exactAt_bundle (h : ∀ i, IsAff L (U i)) (hc : ⋃ i, U i = univ) {y : AddChar L ℂ} (hy : y ≠ 1) (r : ℕ) :
    ExactAt (unaugmented fun s => bundle y (meet U s)) (fun s => {G | EqOn G 0 (meet U s)}) r := CechAcyclicity.exactAt_complex h hc hy r

end

namespace CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]
  {L : Submodule ℤ (n × X.Φ → ℂ)} {I : Type}

def small (a : ℂ) (T : Set (n × X.Φ → ℂ)) : Set ((n × X.Φ → ℂ) → ℂ) := {G | ∀ x ∈ T, ‖X.ι (G x)‖ ≤ ‖X.ι a‖}

theorem exactAt_chart (hL : X.IsLevel L) (c₀ : Chart X.ι L) (c : I → Chart X.ι L) (hn : ∀ i, (c i).tube.Nonempty)
    (s : Finset (n → k)) (hc : ∀ z, (∃ i, emb X.Φ z ∈ (c i).tube) ∨ ∃ x ∈ s, X.IsConn L (z - x)) (y : AddChar L ℂ) (a : ℂ)
    {r : ℕ} (hr : s = ∅ ∨ r < dim k n) (ha : a ≠ 0) :
    ExactAt (fun s => bundle y (c₀.gen ∩ meet (fun i => (c i).gen) s) ∩ X.small 1 (c₀.tube ∩ meet (fun i => (c i).tube) s))
      (fun s => X.small a (c₀.tube ∩ meet (fun i => (c i).tube) s)) r :=
  Depth.exactAt_chart hL c₀ c s (fun z _ => hc z) y ha hr

theorem exactAt_bundle (hL : X.IsLevel L) (c : I → Chart X.ι L) (hn : ∀ i, (c i).tube.Nonempty)
    (hc : ∀ z, ∃ i, emb X.Φ z ∈ (c i).tube) {y : AddChar L ℂ} {w : Pl k} (hw : w ∈ X.mult)
    (hy : ∀ b ∉ w.asIdeal, ∃ x h, y ⟨_, hL.smul b x h⟩ ≠ 1) (a : ℂ) (r : ℕ) :
    ExactAt (unaugmented fun s => bundle y (meet (fun i => (c i).gen) s) ∩ X.small 1 (meet (fun i => (c i).tube) s))
      (fun s => X.small a (meet (fun i => (c i).tube) s)) r := 
  CechAcyclicity.exactAt_cm hL.lat hL.tors c hn hc (fun _ t => CechAcyclicity.far_mult hL t hw hy) a r

end CMTypeData
end ArtinSoluble.Z.K
