import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.FiniteHeckeLoci.FlaggedFamilies
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lift
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Scalar
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ValueDefs
noncomputable section
namespace ArtinAllFields.EF.ParallelLoci
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls}

def IsFiniteHeckeLocus {n : ℕ} (S : D.K.Lev) (J : Ideal (𝕋 (OO W) D.K n)) : Prop :=
  ∀ (𝔣 : RankInduction₂.Frame W n S) (𝔫 : Sh.Num D.K) (Λ : Type) [CommRing Λ] [IsCNL Λ] [IsDomain Λ] [Algebra ℤ_[p] Λ] (g : 𝕋 (OO W) D.K n →+* Λ),
    IsLocalHom g → RingHom.ker g = J → 𝔫.MultiplicityLowerBound (MC.eig 𝔣 g) ⊥ → 𝔫.MultiplicitySumUpperBound ⊤ (MC.eig 𝔣 g) ⊥ ∧ 𝔫.MultiplicitySumUpperBound ⊥ (MC.eig 𝔣 g) ⊥

section
variable {n : ℕ} {𝔶 : Ideal (𝒰 (OO W) D.K n)} {𝔭 : Ideal (PlainUniversalRing (OO W) D Empty n)} {X : Set (WildPrime D.K)}
  (y : RankInduction₂.IsBase A 𝔶) (h : IsPBase 0 A 𝔭 X) (hX : DistinguishedWildPrimes D ⊆ X) (l : LocalAtP.Lifts 𝔶 𝔭) (b : ℕ)
include y

theorem nice_blk : ∀ᶠ S in high A, RankInduction₂.Nice ((RankInduction₂.blk D b).all (OO W) n S) ((RankInduction₂.blk D b).locus 𝔶 S) 𝔶 :=
  (y.eventually_isUnobstructed.filter_mono high_le).mono fun _ U => U.nice (U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ => False.elim⟩)

include h hX l

theorem exists_lift : ∀ᶠ S in high A, ∃ 𝔮, RankInduction₂.Nice ((RankInduction₂.blk D b).locus 𝔶 S) 𝔮 𝔶 ∧
    RankInduction₂.hecke 𝔮 = (parallelLocus 0 𝔭 (RankInduction₂.blk D b) S).comap ((uP (OO W) D Empty n).dat.hom (OO W)) := by
  obtain ⟨T, le⟩ := h.level
  filter_upwards [l.locus h y] with S ex
  obtain ⟨𝔮, N, l⟩ := ex (RankInduction₂.blk D b) isPar_blk ((LocalAtP.Lo.le_core (fun _ _ _ e => hX (RankInduction₂.FlaggedLoci.blk_wt.1 e).1.1) fun _ => False.elim).trans le)
  exact ⟨𝔮, N, hecke_lifts l⟩

theorem poor_of_generization_parallel_locus : ∀ᶠ S in high A, ∀ J, rel₀ (OO W) n S ≤ J → J ≤ (parallelLocus 0 𝔭 (RankInduction₂.blk D b) S).comap ((uP (OO W) D Empty n).dat.hom (OO W)) → IsFiniteHeckeLocus S J := by
  filter_upwards [nice_blk y b, exists_lift y h hX l b, (exists_weight h hX b).filter_mono high_le, far_isLevel.filter_mono high_le]
  rintro S N ⟨𝔮, ⟨_, ge, -, -⟩, e⟩ ex ⟨-, dp⟩ J rel le 𝔣 𝔫 Λ _ _ _ _ g _ rfl r
  obtain ⟨R, _, _, _, _, f, _, rfl⟩ := FiniteHeckeLoci.exists_point (I := 𝔮) (S := S) (le_sup_left.trans (N.ge.trans ge))
  let _ := ((algebraMap (OO W) R).comp (padicIntHom p _)).toAlgebra
  have := isNoetherianRing_quotient_ker_of_rich 𝔣 𝔫 g dp rel r
  have : IsLocalHom (f.comp (data (OO W) D.K n)).toRingHom := ⟨(RankInduction₂.Rep.local_comp f _).1⟩
  have mu {𝒜} := mult_le 𝔣 𝔫 g dp (f.comp (data (OO W) D.K n)).toRingHom (le.trans e.ge) (𝒜 := 𝒜)
  obtain ⟨t, c⟩ := FiniteHeckeLoci.multiplicitySumUpperBound_of_full (fun _ => rfl) dp f (N.ge.trans ge) (fun k a c => ex k _ a c e) 𝔣 𝔫 fun 𝒜 h k => (r 𝒜 h k).trans (mu h _ _)
  exact ⟨fun V a s => (Finset.sum_le_sum fun _ _ => mu (.inr rfl) _ _).trans (t V a s),
    fun V a s => (Finset.sum_le_sum fun _ _ => mu (.inl rfl) _ _).trans (c V a s)⟩
end

variable (B : Bases (OO W) A) (a n b : ℕ) {𝔜 : RankInduction₂.Chain (OO W) A} (h : B.Under 𝔜)
include h

theorem eventually_poor_parallel_locus : ∀ᶠ S in high A, IsFiniteHeckeLocus S ((B.P a n b S).comap ((uP (OO W) D Empty n).dat.hom (OO W))) := by
  filter_upwards [nice_blk (𝔜.base a n) b, exists_lift (𝔜.base a n) (B.isBase a n) (fun _ => .inl) (h a n) b,
    poor_of_generization_parallel_locus (𝔜.base a n) (B.isBase a n) (fun _ => .inl) (h a n) b] with S N ⟨𝔮, N', e⟩ po
  exact po _ ((FiniteHeckeLoci.rel_le N'.prime (le_sup_left.trans (N.ge.trans N'.ge))).trans e.le) le_rfl

theorem eventually_poor_hecke_blk_locus : ∀ᶠ S in high A, IsFiniteHeckeLocus S (RankInduction₂.hecke ((RankInduction₂.blk D b).locus (𝔜.pt a n) S)) := by
  filter_upwards [nice_blk (𝔜.base a n) b, exists_lift (𝔜.base a n) (B.isBase a n) (fun _ => .inl) (h a n) b,
    poor_of_generization_parallel_locus (𝔜.base a n) (B.isBase a n) (fun _ => .inl) (h a n) b] with S N ⟨𝔮, N', e⟩ po
  exact po _ (FiniteHeckeLoci.rel_le N.prime (le_sup_left.trans N.ge)) ((Ideal.comap_mono N'.ge).trans e.le)

end ArtinAllFields.EF.ParallelLoci
