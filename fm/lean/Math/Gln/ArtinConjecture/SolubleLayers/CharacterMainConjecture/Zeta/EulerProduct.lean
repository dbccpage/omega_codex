import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Main

noncomputable section
namespace ArtinSoluble.C.Zeta
variable {K : Type} [Field K] [NumberField K]

def invGamma (v : Pl K) (r : Kˣ → ℂ) : ℂ :=
  ∑' x : Kˣ ⧸ UnitsAt {v}, vol {v} * mean fun y : UnitsAt {v} => r (x.out / y) * psi {v} (x.out / y.1)

theorem sum_hecke {Cn T : Set (Pl K)} (hT : T.Finite) (hC : Cn ⊆ T) {d k : ℕ} (hk : 3 ≤ k) (Φ : Fin d → K →+* ℂ)
    (hΦ : ∀ x, ‖∏ i, Φ i x‖ ^ 2 = |Algebra.norm ℚ x|) (η : Pl K → ℂˣ)
    (hη : ∀ x : Kˣ, (∏ᶠ v, η v ^ ord v x : ℂˣ) * (∏ i, Φ i x) ^ k = 1)
    {A : Type} [CommGroup A] [Finite A] (χ : Ray T A) (f : A →* ℂ) {R} (hR : IsClasses Cn R) :
    ∃ L, HasProd (fun v : {v // v ∉ T} => (1 - f (χ.frob v) * η v)⁻¹) L ∧
      ∑ a ∈ R, (a.prod fun v n => (η v : ℂ) ^ n) * hecke Cn Φ (χ.test Cn f a) k =
        ((k - 1).factorial : ℂ) ^ d * L * ∏ᶠ v ∈ Cn, invGamma v fun x => f (χ.loc v x) * (η v : ℂ) ^ ord v x := by
  obtain ⟨L, hL, e⟩ := HeckeSeries₂.sum_eq χ f hT hC hk hΦ hη hR
  simp_rw [← fun v => (HeckeSeries₂.smooth_localComponent η χ f v).tsum_eq] at e
  refine ⟨L, hL, .trans ?_ ((congrArg _ e).trans (mul_assoc _ _ _).symm)⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end ArtinSoluble.C.Zeta
