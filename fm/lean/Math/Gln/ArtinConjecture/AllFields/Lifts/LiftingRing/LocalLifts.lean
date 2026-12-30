import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.Main
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.WildPlaces.TriangularLifts
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']

theorem isFlagged_of_unramified (f : 𝒴 n b S →+* R) (u : ∀ v ∈ b.ram, (pt f).x (tau v) = 1 ∧ (pt f).x (sigma v) = 1) (l : ∀ v ∈ S.primes, Deep v → v ∈ T.primes) :
    letI := f.toAlgebra; IsFlagged T (𝒴 n b S) (pt f) := LocalLifts.isFlagged_point_of_unramified f u l

theorem isTame_pt (f : 𝒴 n b S →+* R) (hp : IsNilpotent (p : R)) {v} (m : v ∈ b.ram) {φ : F.G} (fr : v.place.IsFrob F.G φ)
    (z : ((pt f).x (sigma v)).map (Ideal.Quotient.mk (nilradical R)) = 1) :
    IsTame b (pt f).t v φ ((pt f).x φ) ((pt f).x (tau v)) ((pt f).x (sigma v)) := LocalLifts.isTame_pt f hp m fr z

theorem commute_of_poly {t : Fin n → R} {Φ X Y : El n R} (x : Ot.of t X.y ∈ Algebra.adjoin R {Ot.of t Φ.y}) (y : Ot.of t Y.y ∈ Algebra.adjoin R {Ot.of t Φ.y}) :
    Commute (TriangularMonoid.of t X) (TriangularMonoid.of t Y) := groupLaw_comm_of_mem_adjoin t Φ.y x y

theorem IsTame.of_commute {t : Fin n → R} {v} (m : v ∈ b.ram) {φ} (d : φ ∈ Dec v) {Φ X : El n R} (c : Commute (TriangularMonoid.of t Φ) (TriangularMonoid.of t X))
    (y : opow t X.y (Δ v) = 1) (e : v ∉ b.null → TriangularMonoid.of t X ^ Δ v = 1) : IsTame b t v φ Φ X 1 := by
  refine ⟨y.symm, fun k => (e k).symm, funext fun i => by cases i using Fin.cases <;> simp [LiftingRing.dets], 0, 0, by simp, ?_, by simpa using c.eq⟩
  rw [pow_zero, mul_one, Nat.cast_zero, mul_zero, sub_zero]
  exact LocalLifts.Δ_dvd (b.shallow v m).2 ⟨φ, d⟩


variable (A) in
structure Thick [Algebra A R] (π : R →+* R') (f : 𝒴 n b S →+* R') (t : Fin n → R) (κ : F.Prime → El n R) : Prop where
  surj : Surjective π
  nil : IsNilpotent (p : R)
  range : f.range ≤ (π.comp (algebraMap A R)).range
  t : π ∘ t = (pt f).t
  κ : ∀ w ∈ b.null, (κ w).y = 1 ∧ (κ w).map π = kappa (pt f).t (pt f).x w

namespace Thick
variable [IsCNL A] [ResFin p A] [Algebra A R] [IsLocalRing R] [IsArtinianRing R] [IsLocalRing R'] {π : R →+* R'} {f : 𝒴 n b S →+* R'} {t : Fin n → R}
  {κ : F.Prime → El n R} {v : F.Prime} (h : Thick A π f t κ) (hb : b.lev ≤ S)
include h hb

theorem exists_wild (w : Wild v) (ne : (pt ((residue R').comp f)).Distinct v) {d} (l : IsLocal b S A t κ v d 0)
    (e : ∀ g ∈ Dec v, (∀ i, π ((d g).y i i) = (pt f).δ v i g) ∧ π ∘ (d g).e = ((pt f).loc v g).e) :
    ∃ c, IsLocal b S A t κ v c 0 ∧ Reduces π (pt f) v c 0 ∧ ∀ g ∈ Dec v, (∀ i, (c g).y i i = (d g).y i i) ∧ (c g).e = (d g).e :=
  WildLocalCohomology.exists_wild h.surj h.nil h.range (fun w m => (h.κ w m).1) w ne l e

theorem exists_local (m : v ∉ b.ram) (w : Wild v → (pt ((residue R').comp f)).Distinct v)
    (r : Deep v → v ∈ b.loose → Regular (pt ((residue R').comp f)) v) : ∃ c η, IsLocal b S A t κ v c η ∧ Reduces π (pt f) v c η := by
  have H : LocalLifts.IsThickeningDatum A π f t κ := ⟨h.range, h.t, h.κ⟩
  by_cases k : Wild v
  · obtain ⟨d, l, e⟩ := H.exists_diag h.surj k
    obtain ⟨c, l, e, -⟩ := h.exists_wild hb k (w k) l e
    exact ⟨c, 0, l, e⟩
  by_cases l : Deep v ∧ v ∈ b.loose
  · exact H.exists_loose h.surj hb l.1 l.2 (r l.1 l.2)
  obtain ⟨Φ, e⟩ := LocalLifts.map_surj h.surj ((pt f).x (frob v))
  obtain ⟨c, η, l, e, -⟩ := H.exists_frob h.surj hb m k (not_and.1 l) e
  exact ⟨c, η, l, e⟩


theorem exists_frob (m : v ∉ b.ram) (w : ¬ Wild v) (l : Deep v → v ∉ b.loose) {Φ : El n R} (red : Φ.map π = (pt f).x (frob v)) :
    ∃ c η, IsLocal b S A t κ v c η ∧ Reduces π (pt f) v c η ∧ c (frob v) = Φ := LocalLifts.IsThickeningDatum.exists_frob ⟨h.range, h.t, h.κ⟩ h.surj hb m w l red


theorem exists_tame (m : v ∈ b.ram) {φ : F.G} (fr : v.place.IsFrob F.G φ) {Φ X Z} (e : IsTame b t v φ Φ X Z)
    (k : v ∈ b.null → TriangularMonoid.of t X ^ Δ v = TriangularMonoid.of t Z * TriangularMonoid.of t (κ v))
    (red : Φ.map π = (pt f).x φ ∧ X.map π = (pt f).x (tau v) ∧ Z.map π = (pt f).x (sigma v)) :
    ∃ c, IsLocal b S A t κ v c 0 ∧ Reduces π (pt f) v c 0 ∧ c φ = Φ ∧ c (tau v) = X ∧ c (sigma v) = Z := by
  obtain ⟨c, C, r, val⟩ := LocalLifts.IsThickeningDatum.lift_tame ⟨h.range, h.t, h.κ⟩ m fr e k red
  obtain ⟨w, d⟩ := b.shallow v m
  exact ⟨c, ⟨C.one, C.mul, C.cont_y, C.cont_e, fun a => (a ⟨S.mem_primes.1 (primes_subset.2 hb (b.ram_le m)), .inr (.inr m)⟩).elim, w.elim, w.elim,
    fun _ => val.2.2 ▸ e.dets, fun a => (d a.1).elim, fun _ => rfl⟩, LocalLifts.reduces_tame w (LocalLifts.η_zero fun a => d a.1.1) r, val⟩


theorem existsUnique_chart (c : b.Chart v) (r : Regular (pt ((residue R').comp f)) v) {Φ X : Mat n R} (e : triangularAlgebraMul t Φ X = triangularAlgebraMul t X Φ)
    (red : Φ.map π = ((pt f).x (frob v)).y ∧ X.map π = ((pt f).x (tau v)).y) : ∃! η, π ∘ η = (pt f).η v ∧ X = 1 + orderPolyShift t η Φ := LocalLifts.IsThickeningDatum.existsUnique_chart ⟨h.range, h.t, h.κ⟩ h.surj c r e red

end Thick

end ArtinAllFields.GaloisLifts.LiftingRing
