import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.LimitStep

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33 ArtinGaloisProofs.RigidityModEta
open ArtinSoluble.Main (Cond ImpLarge)
open Filter
noncomputable section
namespace ArtinGaloisProofs.LimitVanishing

theorem eta_inj {E A : Type} [Field E] [CommRing A] [Algebra E A] {η : A} (hη : η ≠ 0) {x y : E}
    (h : η * algebraMap E A x = η * algebraMap E A y) : x = y := by
  by_contra hne
  apply hη
  have h0 : η * algebraMap E A (x - y) = 0 := by rw [map_sub, mul_sub, h, sub_self]
  calc η = η * algebraMap E A ((x - y) * (x - y)⁻¹) := by
          rw [mul_inv_cancel₀ (sub_ne_zero.2 hne), map_one, mul_one]
    _ = 0 := by rw [map_mul, ← mul_assoc, h0, zero_mul]

theorem small_zero (p : ℕ) [Fact p.Prime] {x : ℝ} (hx : 0 ≤ x) (h : ∀ j : ℕ, x ≤ ((p : ℝ) ^ j)⁻¹) : x = 0 := by
  by_contra hne
  have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt x⁻¹ hp
  have h1 := h j
  have h2 : ((p : ℝ) ^ j)⁻¹ < x := inv_lt_of_inv_lt₀ hpos hj
  linarith

end ArtinGaloisProofs.LimitVanishing

namespace ArtinGaloisProofs.RigidityLimitStep

theorem limitOfPinning_holds : ArtinGaloisProofs.RigidityLimitStep.LimitOfPinning := by
  unfold ArtinGaloisProofs.RigidityLimitStep.LimitOfPinning ArtinGaloisProofs.RigidityLimitStep.ConjugacyInLimit ArtinGaloisProofs.RigidityLimitStep.SoclePartAgreesAtLevel ArtinGaloisProofs.RigidityLimitStep.Data
  intro hP hfin
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hat d11 Q hQP auxDataAdmissible hfull A _ _ _ hjet d hd ρ ρ' hρ hρ' η hη hηm hsoc X hmod Y hY hc hτ
  have hpin := hP hfin p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hat d11 Q hQP auxDataAdmissible hfull A hjet d hd ρ ρ' hρ hρ' η hη hηm hsoc X hmod Y hY hτ
  intro g hg
  have hg' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), g n ∈ Gal d9.F := hg
  have key : ∀ j : ℕ, ∀ a b, ∃ e : S.E, ‖(e : Ql p)‖ ≤ ((p : ℝ) ^ j)⁻¹ ∧
      TwistedConjugationDifference S.δ Y ρ ρ' g a b = η * algebraMap S.E A e := by
    intro j a b
    obtain ⟨n, hn, hn'⟩ := ((hpin g hg j).and hg').exists
    obtain ⟨e, he, heq⟩ := hn a b
    refine ⟨e, he, ?_⟩
    have h0 : TwistedConjugationDifference S.δ Y ρ ρ' (fun _ => g n) a b = 0 := by
      simp only [TwistedConjugationDifference, hc (g n) hn', sub_self, Matrix.zero_apply]
    rw [h0, sub_zero] at heq
    exact heq
  apply Units.ext
  ext a b
  obtain ⟨e, -, he⟩ := key 0 a b
  have hsm : ∀ j : ℕ, ‖(e : Ql p)‖ ≤ ((p : ℝ) ^ j)⁻¹ := by
    intro j
    obtain ⟨e', he', heq'⟩ := key j a b
    rw [ArtinGaloisProofs.LimitVanishing.eta_inj hη (he.symm.trans heq')]
    exact he'
  have he0 : e = 0 := by
    have := ArtinGaloisProofs.LimitVanishing.small_zero p (norm_nonneg _) hsm
    rw [norm_eq_zero] at this
    exact_mod_cast this
  rw [he0, map_zero, mul_zero] at he
  simpa [TwistedConjugationDifference, sub_eq_zero] using he

end ArtinGaloisProofs.RigidityLimitStep
