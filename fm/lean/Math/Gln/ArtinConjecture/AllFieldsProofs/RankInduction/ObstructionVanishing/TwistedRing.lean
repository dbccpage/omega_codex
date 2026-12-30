import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.Selmer.Statements
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionEndomorphism.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing

section Tw
variable {C : Type} [CommRing C]

def sqz (N : Ideal C) : Subalgebra C (DualNumber C) where
  carrier := {x | x.snd ∈ N}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at *
    exact N.add_mem (N.mul_mem_left _ hb) (N.mul_mem_right _ ha)
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, TrivSqZeroExt.snd_add] at *; exact N.add_mem ha hb
  algebraMap_mem' c := by simp [TrivSqZeroExt.algebraMap_eq_inl]

def twist (N : Ideal C) (l : C) : Ideal (sqz N) :=
  Ideal.span {x | ∃ m ∈ N, (x : DualNumber C) = TrivSqZeroExt.inl m - TrivSqZeroExt.inr (l * m)}

abbrev TwistedSquareZeroRing (N : Ideal C) (l : C) : Type := sqz N ⧸ twist N l

def ιT (N : Ideal C) (l : C) : C →+* TwistedSquareZeroRing N l :=
  (Ideal.Quotient.mk (twist N l)).comp ((TrivSqZeroExt.inlAlgHom C C C).codRestrict (sqz N) fun c =>
    show (TrivSqZeroExt.inl c : DualNumber C).snd ∈ N by simp).toRingHom

def twKer (N : Ideal C) (l : C) : Ideal (TwistedSquareZeroRing N l) :=
  (RingHom.ker ((Ideal.Quotient.mk N).comp ((TrivSqZeroExt.fstHom C C C).toRingHom.comp (sqz N).val.toRingHom))).map
    (Ideal.Quotient.mk (twist N l))

instance instAlgebraTw (N : Ideal C) (l : C) {O : Type} [CommRing O] [Algebra O C] : Algebra O (TwistedSquareZeroRing N l) :=
  ((ιT N l).comp (algebraMap O C)).toAlgebra
end Tw

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

section Shared
open DiscreteCohomology Dual

theorem smul_obstruction_endo {K : LimitField p} {S : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p}
    {R R' M M' Q : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    [AddCommGroup Q] {ρ : Representation R K.toSubgroup M} {ρ' : Representation R' K.toSubgroup M'} {B : M →+ M' →+ Q}
    (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (hB : IsDual ρ ρ' B) (hu : ∀ w ∉ S, TrivialOn ρ w.I)
    (L : σ → Submodule R (K.toSubgroup → M)) (hL : ∀ i, B1 ρ (v i).D ≤ L i ∧ L i ≤ Z1 ρ (v i).D)
    (k : M →+ M) (k' : M' →+ M') (hk : ∀ g m, k (ρ g m) = ρ g (k m)) (hk' : ∀ g m, k' (ρ' g m) = ρ' g (k' m))
    (hkB : ∀ m m', B (k m) m' = B m (k' m')) (hkL : ∀ i, ∀ x ∈ L i, (fun a => k (x a)) ∈ L i)
    (hdual : ∀ y ∈ Z1S ρ' S, (∀ i, ∀ x ∈ L i, pair (v i) B x y = 0) → (fun a => k' (y a)) ∈ B1 ρ' ⊤)
    {c : K.toSubgroup → K.toSubgroup → M} (hc : c ∈ Z2 ρ ⊤) (hl : ∀ w ∉ S, Unram2 ⊤ w c) (t : σ → K.toSubgroup → M)
    (hs : ∀ i, SmoothOn (v i).D (t i))
    (ht : ∀ i (a b : K.toSubgroup), ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = ρ a (t i b) - t i (a * b) + t i a) :
    ∃ u : K.toSubgroup → M, SmoothOn ⊤ u ∧ (∀ w ∉ S, ∀ a j : K.toSubgroup, (j : 𝔾 p) ∈ w.I → u (a * j) = u a) ∧
      (∀ a b, k (c a b) = ρ a (u b) - u (a * b) + u a) ∧ ∀ i, (fun a => k (t i a)) - u ∈ L i :=
  ArtinAllFieldsProofs.EquivariantEndoObstruction.smul_obstruction_endo_core hK hS hv hB hu L hL k k' hk hkB hdual hc hl t hs ht

end Shared

end ArtinAllFieldsProofs.BasePointObstruction
