import Gln.ArtinConjecture.AllFields.Selmer.Statements
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.KummerTorsion.Kummer
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionPushforward.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble DiscreteCohomology Dual

variable {p : ℕ} [Fact p.Prime]

theorem smul_obstruction_push {K : LimitField p} {S : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p}
    {R R' M M' Q R₁ R₁' M₁ M₁' : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    [AddCommGroup Q] [Ring R₁] [Ring R₁'] [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₁'] [Module R₁' M₁']
    {ρ : Representation R K.toSubgroup M} {ρ' : Representation R' K.toSubgroup M'} {B : M →+ M' →+ Q}
    {ρ₁ : Representation R₁ K.toSubgroup M₁} {ρ₁' : Representation R₁' K.toSubgroup M₁'} {B₁ : M₁ →+ M₁' →+ Q}
    (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (hB : IsDual ρ ρ' B) (hu : ∀ w ∉ S, TrivialOn ρ w.I)
    (hB₁ : IsDual ρ₁ ρ₁' B₁) (hu₁ : ∀ w ∉ S, TrivialOn ρ₁ w.I)
    (L : σ → Submodule R (K.toSubgroup → M)) (hL : ∀ i, B1 ρ (v i).D ≤ L i ∧ L i ≤ Z1 ρ (v i).D)
    (L₁ : σ → Submodule R₁ (K.toSubgroup → M₁)) (hL₁ : ∀ i, B1 ρ₁ (v i).D ≤ L₁ i ∧ L₁ i ≤ Z1 ρ₁ (v i).D)
    (k : M →+ M) (k' : M' →+ M') (hk : ∀ g m, k (ρ g m) = ρ g (k m)) (hk' : ∀ g m, k' (ρ' g m) = ρ' g (k' m))
    (hkB : ∀ m m', B (k m) m' = B m (k' m'))
    (π : M →+ M₁) (hπ : ∀ g m, π (ρ g m) = ρ₁ g (π m)) (ι' : M₁' →+ M') (hι : ∀ m m₁, B m (ι' m₁) = B₁ (π m) m₁)
    (hdual : ∀ y ∈ Z1S ρ' S, (∀ i, ∀ x ∈ L i, pair (v i) B x y = 0) →
      ∃ y₁ ∈ Z1S ρ₁' S, (∀ i, ∀ x ∈ L₁ i, pair (v i) B₁ x y₁ = 0) ∧ (fun a => k' (y a) - ι' (y₁ a)) ∈ B1 ρ' ⊤)
    {c : K.toSubgroup → K.toSubgroup → M} (hc : c ∈ Z2 ρ ⊤) (hl : ∀ w ∉ S, Unram2 ⊤ w c) (t : σ → K.toSubgroup → M)
    (hs : ∀ i, SmoothOn (v i).D (t i))
    (ht : ∀ i (a b : K.toSubgroup), ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = ρ a (t i b) - t i (a * b) + t i a)
    (hkill : ∃ u₁ : K.toSubgroup → M₁, SmoothOn ⊤ u₁ ∧ (∀ w ∉ S, ∀ a j : K.toSubgroup, (j : 𝔾 p) ∈ w.I → u₁ (a * j) = u₁ a) ∧
      (∀ a b, π (c a b) = ρ₁ a (u₁ b) - u₁ (a * b) + u₁ a) ∧ ∀ i, (fun a => π (t i a)) - u₁ ∈ L₁ i) :
    ∃ u : K.toSubgroup → M, SmoothOn ⊤ u ∧ (∀ w ∉ S, ∀ a j : K.toSubgroup, (j : 𝔾 p) ∈ w.I → u (a * j) = u a) ∧
      (∀ a b, k (c a b) = ρ a (u b) - u (a * b) + u a) ∧ ∀ i, (fun a => k (t i a)) - u ∈ L i :=
  ArtinAllFieldsProofs.EndoObstructionModPullback.push_core hK hS hv hB hu hB₁ hu₁ L hL L₁ hL₁ k k' hk hkB π hπ ι' hι hdual hc hl t hs ht hkill

theorem kummer_tors {E : ImagQuad p} {F : Fld E} {M₁ M₁' Q : Type} [AddCommGroup M₁] [AddCommGroup M₁'] [AddCommGroup Q]
    {ρ₁ : Representation ℤ F.G M₁} {ρ₁' : Representation ℤ F.G M₁'} {B₁ : M₁ →+ M₁' →+ Q} (hB₁ : IsDual ρ₁ ρ₁' B₁)
    (htriv : ∀ g, ρ₁ g = 1) (w : F.Prime) (hw : Wild w) (χ : F.G → M₁) (hχ : ∀ a b : Dec w, χ (a * b) = χ a + χ b)
    (hχs : SmoothOn w.place.D χ) (hχt : ∀ g : Dec w, ↑g ∈ Tors w → χ g = 0) (e : M₁') (he : ∀ g, ρ₁' g e = pmul (F.ε g : ℤ_[p]) e) :
    pair w.place B₁ χ (fun g => pmul (F.dε g) e) = 0 :=
  ArtinAllFieldsProofs.KummerTorsionPairing.pair_kummer_tors hB₁ w χ hχ hχs hχt e

end ArtinAllFieldsProofs.BasePointObstruction
