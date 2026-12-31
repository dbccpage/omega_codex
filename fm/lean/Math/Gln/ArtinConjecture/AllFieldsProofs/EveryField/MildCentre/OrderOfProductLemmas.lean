import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.ScalarsOfSum
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.MildCentre
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open scoped An
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] {m : Emb p K → ℤ} {M : Loc.Model 𝔈 K}

theorem not_X_pow_dvd_mul {R : Type} [CommRing R] [IsDomain R] {a b : R⟦X⟧} {k₁ k₂ : ℕ}
    (ha : ¬ PowerSeries.X ^ (k₁ + 1) ∣ a) (hb : ¬ PowerSeries.X ^ (k₂ + 1) ∣ b) : ¬ PowerSeries.X ^ (k₁ + k₂ + 1) ∣ a * b := by
  have key (φ : R⟦X⟧) (n : ℕ) : PowerSeries.X ^ n ∣ φ ↔ (n : ℕ∞) ≤ φ.order :=
    ⟨fun h => PowerSeries.nat_le_order φ n fun i hi => PowerSeries.X_pow_dvd_iff.1 h i hi,
      fun h => PowerSeries.X_pow_dvd_iff.2 fun i hi => PowerSeries.coeff_of_lt_order i (lt_of_lt_of_le (by exact_mod_cast hi) h)⟩
  rw [key, not_le] at ha hb ⊢
  rw [PowerSeries.order_mul]
  have e₁ : a.order ≠ ⊤ := ne_top_of_lt ha
  have e₂ : b.order ≠ ⊤ := ne_top_of_lt hb
  obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.1 e₁
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 e₂
  rw [← hi, Nat.cast_lt] at ha
  rw [← hj, Nat.cast_lt] at hb
  rw [← hi, ← hj, ← Nat.cast_add, Nat.cast_lt]
  omega

omit [Fact (7 ≤ p)] [HasQuad K] in
theorem exists_bound {N : ℕ} [NeZero N] {w : Fin N → ℤ} {b₁ b₂ : ℤ} (h₁ : ∀ σ ∈ cmType K t, b₁ ≤ m σ) (h₂ : ∀ σ ∈ cmType K t, b₂ ≤ m σ) (hi : High t m w) :
    ∃ b, b₁ ≤ b ∧ b₂ ≤ b ∧ (∀ i, 1 ≤ w i + b) ∧ ∀ σ ∈ cmType K t, b ≤ m σ := by
  refine ⟨b₁ ⊔ b₂ ⊔ Finset.univ.sup' Finset.univ_nonempty fun i => 1 - w i, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, fun i => ?_, fun σ s => ?_⟩
  · have := (Finset.le_sup' (fun i => 1 - w i) (Finset.mem_univ i)).trans
      (le_sup_right : _ ≤ b₁ ⊔ b₂ ⊔ Finset.univ.sup' Finset.univ_nonempty fun i => 1 - w i)
    omega
  · exact sup_le (sup_le (h₁ σ s) (h₂ σ s)) (Finset.sup'_le _ _ fun i _ => by have := hi σ s i; omega)

end ArtinAllFieldsProofs.MildCentre
