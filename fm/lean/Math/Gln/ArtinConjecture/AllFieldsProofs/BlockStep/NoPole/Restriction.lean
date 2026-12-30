import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.LevelLowering
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.TrivialPrimeCount
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NoPoleAtZeros
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.EF.BlockStep₂
variable {p n h : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O k : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] [Field k]
  [IsDomain O] [IsDiscreteValuationRing O] [Algebra O k] [IsFractionRing O k] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {g : F.G}
  {Z : ZetaOperators h F O} {c : k} {μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T)} {e : List (Name S) →₀ k}

theorem lev_ext {T₁ T₂ : F.Lev} (h : T₁.set = T₂.set) : T₁ = T₂ := by
  cases T₁; cases T₂; cases h; rfl

theorem mem_prime_iff {K : Subgroup (𝔾 p)} {v w : Place p} : v ∈ Place.prime K w ↔ Place.prime K v = Place.prime K w :=
  ⟨Place.prime_eq_of_mem, fun h => h ▸ Place.mem_prime_self K v⟩

theorem prime_subset {K : Subgroup (𝔾 p)} {X : Set (Place p)} (hX : IsStable K X) {w : Place p} (hw : w ∈ X) : Place.prime K w ⊆ X := by
  rintro v ⟨g, hg, rfl⟩; exact hX g hg w hw

theorem not_mem_of_prime {K : Subgroup (𝔾 p)} {X : Set (Place p)} (hX : IsStable K X) {w v : Place p} (hw : w ∉ X) (hv : v ∈ X) :
    v ∉ Place.prime K w := fun h => hw (prime_subset hX hv (by rw [mem_prime_iff] at h ⊢; exact h.symm))

def remove (T : F.Lev) (w : Place p) (hS : pPlaces p ⊆ T.set \ Place.prime F.G w) : F.Lev where
  set := T.set \ Place.prime F.G w
  isLevel := by
    refine ⟨⟨fun g hg v hv => ⟨T.isLevel.stable g hg v hv.1, fun h => hv.2 ?_⟩, T.isLevel.finite.subset (Set.image_mono Set.sdiff_subset)⟩, hS⟩
    obtain ⟨k, hk, e⟩ := h
    refine ⟨g⁻¹ * k, mul_mem (inv_mem hg) hk, ?_⟩
    rw [mul_smul, e, inv_smul_smul]

theorem restrict (H : Hyp S ρ χ g Z c μ e) {T : F.Lev} (good : IsGood S T ρ χ) (hT : RegAt T Z (evalWords id (lets Z c) e) χ) :
    RegAt S Z (evalWords id (lets Z c) e) χ := by
  classical
  suffices key : ∀ n : ℕ, ∀ T : F.Lev, IsGood S T ρ χ → (Place.prime F.G '' (T.set \ S.set)).ncard = n →
      (Place.prime F.G '' (T.set \ S.set)).Finite → RegAt T Z (evalWords id (lets Z c) e) χ → RegAt S Z (evalWords id (lets Z c) e) χ from
    key _ T good rfl (ArtinSoluble.C.finite_primes (K := F.K) T.isLevel.toIsPrimeSet Set.sdiff_subset) hT
  intro n
  induction n with
  | zero =>
    intro T good hn hfin hT
    have hempty : T.set \ S.set = ∅ := by
      have := (Set.ncard_eq_zero hfin).1 hn
      exact Set.image_eq_empty.1 this
    have : T = S := lev_ext (Set.Subset.antisymm (Set.sdiff_eq_empty.1 hempty) good.le)
    exact this ▸ hT
  | succ n ih =>
    intro T good hn hfin hT
    obtain ⟨O', hO'⟩ : (Place.prime F.G '' (T.set \ S.set)).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨w, ⟨hwT, hwS⟩, rfl⟩ := hO'
    have stS := S.isLevel.stable
    have stT := T.isLevel.stable
    have hp : pPlaces p ⊆ T.set \ Place.prime F.G w := fun u hu =>
      ⟨good.le (S.isLevel.pPlaces_subset hu), not_mem_of_prime stS hwS (S.isLevel.pPlaces_subset hu)⟩
    set T' := remove T w hp with hT'
    have hw' : w ∉ T' := fun h => h.2 (Place.mem_prime_self _ w)
    have hadd : T'.add w = T := lev_ext (by
      change (T.set \ Place.prime F.G w) ∪ Place.prime F.G w = T.set
      rw [Set.sdiff_union_self, Set.union_eq_left.2 (prime_subset stT hwT)])
    have good' : IsGood S T' ρ χ := by
      refine ⟨⟨⟨fun u hu => ⟨good.le hu, not_mem_of_prime stS hwS hu⟩, fun v hv hn => good.deep v hv.1 hn⟩,
        fun v hv hn => good.inf v hv.1 hn⟩, fun v hv hn => good.euler v hv.1 hn⟩
    have himage : Place.prime F.G '' (T'.set \ S.set) = Place.prime F.G '' (T.set \ S.set) \ {Place.prime F.G w} := by
      ext P
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, ⟨⟨hvT, hvw⟩, hvS⟩, rfl⟩
        exact ⟨⟨v, ⟨hvT, hvS⟩, rfl⟩, fun h => hvw (mem_prime_iff.2 h)⟩
      · rintro ⟨⟨v, ⟨hvT, hvS⟩, rfl⟩, hne⟩
        exact ⟨v, ⟨⟨hvT, fun h => hne (mem_prime_iff.1 h)⟩, hvS⟩, rfl⟩
    have hn' : (Place.prime F.G '' (T'.set \ S.set)).ncard = n := by
      rw [himage, Set.ncard_sdiff_singleton_of_mem (show Place.prime F.G w ∈ Place.prime F.G '' (T.set \ S.set) from ⟨w, ⟨hwT, hwS⟩, rfl⟩), hn]; simp
    have hfin' : (Place.prime F.G '' (T'.set \ S.set)).Finite := himage ▸ hfin.sdiff
    have goodw : IsGood S (T'.add w) ρ χ := hadd ▸ good
    exact ih T' good' hn' hfin' (step_down H good'.le H.pair good' hw' goodw (hadd ▸ hT))

end ArtinAllFieldsProofs.NoPoleAtZeros
