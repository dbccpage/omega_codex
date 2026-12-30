import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.GaloisSide
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.LocalRank
set_option autoImplicit false
noncomputable section
open ArtinSoluble ArtinGalois.ReciprocityTheoremAssembly

namespace ArtinGaloisProofs.RayClassCharacter

def IsFixedBySubgroup₂ (U : Subgroup GQ) (y : Qb) : Prop := ∀ σ ∈ U, σ y = y
def IsFixedSUnit (U : Subgroup GQ) (S : Set QPlace) (y : Qb) : Prop := IsFixedBySubgroup₂ U y ∧ y ≠ 0 ∧ ∀ v, v ∉ S → UnitAt v y
def orb (U : Subgroup GQ) (v : QPlace) : Set QPlace := {w | ∃ σ ∈ U, σ • v = w}
def GeneratesPrimeInSIntegers (U : Subgroup GQ) (S : Set QPlace) (v : QPlace) (x : Qb) : Prop :=
  IsFixedSUnit U (S ∪ orb U v) x ∧ ∀ w ∈ orb U v, IntAt w x ∧ ¬ UnitAt w x ∧
    ∀ y, IsFixedBySubgroup₂ U y → IntAt w y → ¬ UnitAt w y → IntAt w (y / x)

def ExistsRayClassCharacter : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (U : Subgroup GQ), IsOpen (U : Set GQ) →
  ∀ (S : Set QPlace) (vu vl : QPlace) (x : Qb) (n : ℕ),
  (∀ σ ∈ U, ∀ v ∈ S, σ • v ∈ S) → (QPlace.char '' S).Finite → (∀ v : QPlace, v.char = p → v ∈ S) →
  (∀ v : QPlace, v.char ≠ p → v ∉ S → ∃ y, GeneratesPrimeInSIntegers U S v y) →
  vu.char ≠ p → vu ∉ S → GeneratesPrimeInSIntegers U S vu x → 0 < n →
  vl.char ≠ p → vl ∉ S → vl ∉ orb U vu →
  (∀ σ ∈ U, σ ∈ vl.D → ∀ y : Qb, IsFixedSUnit U S (y ^ p ^ n) → σ y = y) →
  (∃ σ ∈ U, σ ∈ vl.D ∧ ∃ y : Qb, y ^ p = x ∧ σ y ≠ y) →
  ∃ χ : U →* Multiplicative (ZMod (p ^ n)), Function.Surjective χ ∧ IsOpen (χ.ker : Set U) ∧
    (∀ v ∈ S, ∀ g : U, (g : GQ) ∈ v.D → χ g = 1) ∧
    (∀ g : U, (g : GQ) ∈ vu.I → χ g = 1) ∧ (∀ a, ∃ g : U, (g : GQ) ∈ vu.D ∧ χ g = a) ∧
    (∀ a, ∃ g : U, (g : GQ) ∈ vl.I ∧ χ g = a) ∧
    ∀ v : QPlace, v ∉ orb U vl → ∀ g : U, (g : GQ) ∈ v.I → χ g = 1

variable {p : ℕ}

theorem const_inj {a b : ℕ} (h : (Filter.Germ.const a : Filter.Germ (NatHyperfilter : Filter ℕ) ℕ) = Filter.Germ.const b) :
    a = b := Filter.Germ.const_inj.1 h

theorem char_ofQ (v : QPlace) : (Place.ofQ p v).char = Filter.Germ.const v.char :=
  Place.char_ofSeq _

theorem smul_ofQ (σ : GQ) (v : QPlace) : ofAbsGaloisRat p σ • Place.ofQ p v = Place.ofQ p (σ • v) := by
  show ofSeq p (fun _ => σ) • Place.ofSeq p (fun _ => v) = _
  exact Place.ofSeq_smul _ _

theorem toGaloisGroup_mem_of_mem_limitSubgroup {H : Subgroup GQ} (hH : IsClosed (H : Set GQ)) {g : 𝔾 p}
    (hg : g ∈ limSub p fun _ => H) : toAbsoluteGalois p g ∈ H := by
  have := limSub_subset (p := p) (U := fun _ => H) (C := toAbsoluteGalois p ⁻¹' (H : Set GQ))
    (hH.preimage (toAbsoluteGalois p).continuous) (fun s hs => by
      rw [Set.mem_preimage, toAbsGaloisRat_ofSeq]
      exact hH.mem_of_tendsto (tendsto_ultralimit s) (Filter.Eventually.of_forall hs)) hg
  exact this

theorem eq_of_ofQ (k : 𝔾 p) (v w : QPlace) (h : k • Place.ofQ p v = Place.ofQ p w) : toAbsoluteGalois p k • v = w := by
  have h' : k • Place.ofSeq p (fun _ => v) = (1 : 𝔾 p) • Place.ofSeq p (fun _ => w) := by
    rw [one_smul]; exact h
  obtain ⟨s, hs, hd⟩ := (Place.Aux.eq_iff).1 h'
  obtain ⟨m, hm⟩ := hs.exists
  have hC : IsClosed {σ : GQ | (s m)⁻¹ * σ ∈ v.D} := v.isClosed_D.preimage (continuous_const.mul continuous_id)
  have ht : (s m)⁻¹ * ulim s ∈ v.D := hC.mem_of_tendsto (tendsto_ultralimit s) (hs.mono fun m' h => by
    show (s m)⁻¹ * s m' ∈ v.D
    rw [QPlace.mem_D, mul_smul, h, ← hm, inv_smul_smul])
  have hk : (toAbsoluteGalois p k)⁻¹ * ulim s ∈ v.D := by
    have := toGaloisGroup_mem_of_mem_limitSubgroup v.isClosed_D (by simpa using hd)
    simpa [toAbsGaloisRat_ofSeq] using this
  have e1 : ulim s • v = w := by
    have := QPlace.mem_D.1 ht
    rw [mul_smul, inv_smul_eq_iff] at this
    rw [this, hm]
  have e2 := QPlace.mem_D.1 hk
  rw [mul_smul, inv_smul_eq_iff, e1] at e2
  exact e2.symm

theorem mem_prime_iff {U : Subgroup GQ} {F : LimitField p} (hF : ∀ g, g ∈ F ↔ toAbsoluteGalois p g ∈ U) {g0 : 𝔾 p}
    (h0 : toAbsoluteGalois p g0 = 1) (v w : QPlace) :
    Place.ofQ p w ∈ (g0 • Place.ofQ p v).prime F ↔ w ∈ orb U v := by
  constructor
  · rintro ⟨g, hg, e⟩
    refine ⟨toAbsoluteGalois p (g * g0), ?_, ?_⟩
    · rw [map_mul, h0, mul_one]; exact (hF g).1 hg
    · exact eq_of_ofQ _ v w (by rw [mul_smul]; exact e)
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨ofAbsGaloisRat p σ * g0⁻¹, (hF _).2 (by simp [h0, hσ]), ?_⟩
    rw [mul_smul, inv_smul_smul, smul_ofQ]

end ArtinGaloisProofs.RayClassCharacter
