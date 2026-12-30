import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.TameInertia.Idempotents
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.TameInertia.FixesSquareRoot
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33 ArtinGaloisProofs.RigidityModEta
open IsLocalRing Filter
noncomputable section
namespace ArtinGaloisProofs.TameGeneratorCongruence₂

theorem map_signMatrix_apply {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (n : ℕ) (u : ℤˣ) (a b : Fin n) :
    g (sg n R u a b) = sg n S u a b := by
  unfold sg
  simp only [Matrix.diagonal_apply]
  split_ifs <;> simp

theorem sg_neg_one_apply {R : Type} [CommRing R] (n : ℕ) (a b : Fin n) :
    sg n R (-1) a b = (1 : Matrix (Fin n) (Fin n) R) a b - (eb n R a b + eb n R a b) := by
  unfold sg eb
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> norm_num

theorem decomp {R S : Type} [CommRing R] [CommRing S] {k : ℕ} (f : R →+* S) (Z e : Matrix (Fin k) (Fin k) R) :
    Z.map f = 1 - (e.map f + e.map f) + (Z - (1 - (e + e))).map f := by
  change f.mapMatrix Z = 1 - (f.mapMatrix e + f.mapMatrix e) + f.mapMatrix (Z - (1 - (e + e)))
  rw [map_sub, map_sub, map_add, map_one]
  abel

theorem im_add {A : Type} [CommRing A] {k : ℕ} {I : Ideal A} {X Z : Matrix (Fin k) (Fin k) A} (h : EntriesMemIdeal₄ I X)
    (h' : EntriesMemIdeal₄ I Z) : EntriesMemIdeal₄ I (X + Z) :=
  fun a b => by rw [Matrix.add_apply]; exact add_mem (h a b) (h' a b)

section
variable {p : ℕ} [Fact p.Prime]

theorem model_small {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A] (hJet : Jet E A)
    {δ s : Qb} {F : Fld} {ι : Type} {Q : ℕ → FrobeniusTameData ι} (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* A)
    (hfo : ∀ o : OE E, f (algebraMap (OE E) A₀.R o) = algebraMap E A ⟨o, o.2.1⟩)
    {ρ₀ : (ℕ → G) → GL (Fin p) A₀.R} (hlim : LimLift p δ s F Q ρ₀) {φ : ℕ → G} (hφ : φ ∈ EventuallyGaloisSequences F)
    (hχ : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), chi s (φ n) = -1) {e₀ : Matrix (Fin p) (Fin p) A₀.R}
    (he : IsProj (ρ₀ φ) e₀) : ∀ a b, HasSmallResidue E ((((ρ₀ φ).val - (1 - (e₀ + e₀))).map f) a b) := by
  obtain ⟨σ, hσ, hag⟩ := hlim.lev 1
  have hφ' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), φ n ∈ Gal F := hφ
  obtain ⟨n, ⟨⟨hl, -⟩, hmk⟩, hc, hφn⟩ := ((hσ.and (hag φ hφ)).and (hχ.and hφ')).exists
  intro a b
  rw [Matrix.map_apply]
  apply small_map_of_mem_maximalIdeal A₀ f hfo hJet.res
  have h1 : (ρ₀ φ).val a b - sg p A₀.R (-1) a b ∈ maximalIdeal A₀.R := by
    apply jac_quot
    have h3 := hl.red (φ n) hφn a b
    rw [hc, ← hmk] at h3
    rw [map_sub, map_signMatrix_apply]
    exact h3
  have h2 : e₀ a b - eb p A₀.R a b ∈ maximalIdeal A₀.R := by
    rw [← jac_loc]; exact he.2.2 a b
  have e : ((ρ₀ φ).val - (1 - (e₀ + e₀))) a b = ((ρ₀ φ).val a b - sg p A₀.R (-1) a b) +
      ((e₀ a b - eb p A₀.R a b) + (e₀ a b - eb p A₀.R a b)) := by
    rw [sg_neg_one_apply]
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [e]
  exact add_mem h1 (add_mem h2 h2)

end
end ArtinGaloisProofs.TameGeneratorCongruence₂
