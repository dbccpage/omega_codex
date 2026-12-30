import Gln.ArtinConjecture.AllFields.Assembly.AnnihilationWithParameters
import Gln.ArtinConjecture.AllFields.Assembly.Statement
import Gln.ArtinConjecture.AllFields.Assembly.UniformAnnihilator
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Field
noncomputable section
open NumberField
open AdelicSymplecticBasics (Pl)
namespace ArtinAllFields.Top
open ArtinSoluble Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {n : ℕ} {W O : Type} [CommRing W] [IsCoef p W] [CommRing O] [Algebra ℤ_[p] O]

structure Entry (Pa : CyclicPatchedModules.Patched E W) (le : F' ≤ F) (r : MatRep F.G (Fin (n + 1)) O) (u : Place p → (Mat n O)ˣ) (S : F'.Lev) : Type 1 where
  Y : Type
  Z : Type
  D : Type
  [ringY : CommRing Y]
  [isCompleteNoetherianLocal_Y : CA.IsCNL Y]
  [algebra : Algebra ℤ_[p] Y]
  [ringZ : CommRing Z]
  [isCompleteNoetherianLocal_Z : CA.IsCNL Z]
  [ringD : CommRing D]
  [domain : IsDomain D]
  [charZero : CharZero D]
  int : ∀ y : Y, ∃ a : ℤ, y - a ∈ maximalIdeal Y
  π : Y →+* Z
  [isLocal : IsLocalHom π]
  φ : Z →+* D
  injective : Function.Injective (φ ∘ π)
  δ : Pt W (S.Tor (n + 1)) Z
  [δ_local : IsLocalHom δ]
  R : Subalgebra ℤ_[p] Y
  sp : R →ₐ[ℤ_[p]] O
  spec : IsSpec sp
  wild : ∀ w ∈ pPlaces p, ∀ g : F'.G, ↑g ∈ w.D → ∀ i, ∃ y : R, π y = δ.chr (S.emb i (S.loc w g)) ∧
    sp y = ((u w)⁻¹.1 * r (Fld.res le g) * (u w).1) i i
  fixed : ∀ w ∈ S, w ∉ pPlaces p → w.IsFixed → ∀ g ∈ w.I, ∀ i, δ.chr (S.emb i (S.loc w g)) = 1
  deep : ∀ w ∈ S.primes, ¬ w.place.IsFixed → w.place.IsDeep F'.G ∧
    Function.Injective (fun i => φ (δ.chr (S.emb i (S.loc w.place (frob w))))) ∧ ∃ η : Polynomial R, (∀ i, sp (η.coeff i) = 0) ∧
    ∀ i, δ.chr (S.emb i (S.loc w.place (tau w))) = 1 + η.eval₂ (π.comp R.val.toRingHom) (δ.chr (S.emb i (S.loc w.place (frob w))))
  θ : F'.Prime → ℕ → R
  hecke : ∀ w ∉ S, ∀ g : F'.G, w.IsFrob F'.G g → ∀ i, sp (θ (F'.prime w) i) = (r (Fld.res le g)).charpolyRev.coeff i
  sees : ∃ (Γ : Type) (_ : CommGroup Γ) (_ : TopologicalSpace Γ) (_ : IsFiniteZpModule p Γ) (ι : S.Tor (n + 1) →ₜ* Γ) (x : Pt W Γ Z), IsLocalHom x ∧ x.pull ι = δ ∧
    ∀ (t : Terms S R) (c : R → Z), (∀ a ∈ t, ∀ w ∈ a.2, w.1.1.place.IsFixed) → KilledAt Pa ι x t c (topDeg S (n + 1)) →
    t.eval (fun y => φ (c y)) (fun w i => φ (π (θ w i))) = 0

attribute [instance] Entry.ringY Entry.isCompleteNoetherianLocal_Y Entry.algebra Entry.ringZ Entry.isCompleteNoetherianLocal_Z Entry.ringD Entry.domain Entry.charZero Entry.isLocal
  Entry.δ_local

structure BelongsS (r : MatRep F.G (Fin (n + 1)) O) (u : Place p → (Mat n O)ˣ) {K : IntermediateField ℚ Qb}
    [NumberField K] (c : Chr K (n + 1) O) (θ : Pl K × Fin (n + 1) → O) : Prop where
  mem : ∀ v : Pl K, (p : 𝓞 K) ∈ v.asIdeal → v ∈ c.S
  small : CompactOpen c.S c.A
  chr : ∀ art, LocalCorrespondence.IsArt art → ∀ v : Pl K, (p : 𝓞 K) ∈ v.asIdeal → ∀ a ∈ c.A v, ∀ P g (h : ofAbsGaloisRat p g ∈ F.G), IsArtin art v P g a → ∀ i,
    c.χ v i a = ((u (.ofQ p P))⁻¹.1 * r ⟨_, h⟩ * (u (.ofQ p P)).1).diag (idx E (.ofQ p P) i) *
      algebraMap ℤ_[p] O (F.ε ⟨_, h⟩) ^ (i.rev : ℕ)
  tame : ∀ v ∈ c.S, (p : 𝓞 K) ∉ v.asIdeal → ∀ a ∈ c.A v, ∀ i, c.χ v i a = 1
  hecke : ∀ v ∉ c.S, ∀ (P : QPlace) (g : GQ) (h : ofAbsGaloisRat p g ∈ F.G), v.asIdeal = P.ideal.under (𝓞 K) → DworkFamily.St.IsFrob K P.ideal g⁻¹ →
    ∀ i : Fin (n + 1), (r ⟨_, h⟩).charpoly.coeff (n - i) =
      (-1) ^ (i.1 + 1) * (Ideal.absNorm v.asIdeal : O) ^ (i.1 + 1).choose 2 * θ (v, i)

def Enters (Pa : CyclicPatchedModules.Patched E W) : Prop := ∀ {F F' : Fld E} {le : F' ≤ F} {n : ℕ} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {r : MatRep F.G (Fin (n + 1)) O} {u S},
  Entry Pa le r u S → ∀ {K : IntermediateField ℚ Qb} [NumberField K] {c : Chr K (n + 1) O} {θ}, F'.K = LimitField.ofField p K →
  (∀ P, Place.ofQ p P ∈ S ↔ C.Zeta.pl K P ∈ c.S) → BelongsS r u c θ → ∃ k, F'.d * (n + 2).choose 2 ≤ k + 1 ∧ ¬ c.Absent θ k
end ArtinAllFields.Top
