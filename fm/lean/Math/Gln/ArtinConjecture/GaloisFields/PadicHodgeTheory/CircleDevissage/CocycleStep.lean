import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDevissage.Invariants
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.CircleQuotientDevissage
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

def Hyp {d : ℕ} (G'' : Subgroup (Γ p)) (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R)
    (y : Γ p → Fin d → AnnulusBaseChange p R) : Prop :=
  (∀ k, ∀ g₀ ∈ G'', ∀ᶠ g in 𝓝[(G'' : Set (Γ p))] g₀, ∀ j, MemBaseAddPowIdeal k (y g j - y g₀ j)) ∧
    ∀ g ∈ G'', ∀ h ∈ G'', ∀ j, ∃ r, y (g * h) j - (y g j + tensorAnnulusAction p R ρ th g (y h) j) = ιQ p R r

section Step
variable (hQt : ∀ y : AnnulusBaseChange p R, AnnulusBaseChangeX p R * y = 0 → y = 0)
  (hS : ∀ (r : R) (k : ℕ), ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k → r ∈ Ideal.span {PolynomialVariableImage p R} ^ k)
  (hfix : ∀ (g : Γ p) (r : R), annulusBaseChangeAction p R g (ιQ p R r) = ιQ p R r)
  (hmul : ∀ (g h : Γ p) (y : AnnulusBaseChange p R), annulusBaseChangeAction p R (g * h) y = annulusBaseChangeAction p R g (annulusBaseChangeAction p R h y))
  {d : ℕ} {ρ : Γ p → Matrix (Fin d) (Fin d) R} {th : Γ p → R} {G'' : Subgroup (Γ p)} {a : ℕ}
  (hρm : ∀ g ∈ G'', ∀ h ∈ G'', ρ (g * h) = ρ g * ρ h) (hthm : ∀ g h : Γ p, th (g * h) = th g * th h)
  (hwc : ∀ (w : Fin d → AnnulusBaseChange p R) (k : ℕ), ∀ g₀ ∈ G'', ∀ᶠ g in 𝓝[(G'' : Set (Γ p))] g₀,
    tensorAnnulusAction p R ρ th g w - tensorAnnulusAction p R ρ th g₀ w ∈
      (Ideal.span {AnnulusBaseChangeX p R} ^ k) • (⊤ : Submodule (AnnulusBaseChange p R) (Fin d → AnnulusBaseChange p R)))

include hQt hS hfix hmul hρm hthm hwc in
theorem step
    (fin : ∀ y, Hyp G'' ρ th y → ∃ w : Fin d → AnnulusBaseChange p R, ∀ g ∈ G'', ∀ j,
      MemBaseAddPowIdeal (a + 1) (AnnulusBaseChangeX p R ^ a * y g j - (tensorAnnulusAction p R ρ th g w j - w j)))
    (y : Γ p → Fin d → AnnulusBaseChange p R) (hy : Hyp G'' ρ th y) :
    ∃ (w : Fin d → AnnulusBaseChange p R) (y1 : Γ p → Fin d → AnnulusBaseChange p R), Hyp G'' ρ th y1 ∧ ∀ g ∈ G'', ∀ j, ∃ r,
      AnnulusBaseChangeX p R ^ a * y g j - (tensorAnnulusAction p R ρ th g w j - w j) = ιQ p R r + AnnulusBaseChangeX p R ^ (a + 1) * y1 g j := by
  obtain ⟨w, hw⟩ := fin y hy
  have ex : ∀ (g : Γ p) (j : Fin d), ∃ (r : R) (q : AnnulusBaseChange p R), g ∈ G'' →
      AnnulusBaseChangeX p R ^ a * y g j - (tensorAnnulusAction p R ρ th g w j - w j) - ιQ p R r = AnnulusBaseChangeX p R ^ (a + 1) * q := by
    intro g j
    by_cases hg : g ∈ G''
    · obtain ⟨r, hr⟩ := hw g hg j
      obtain ⟨q, hq⟩ := (mem_pow_iff _ _ _).1 hr
      exact ⟨r, q, fun _ => hq⟩
    · exact ⟨0, 0, fun h => absurd h hg⟩
  choose r q hrq using ex
  refine ⟨w, q, ⟨fun k g₀ hg₀ => ?_, fun g hg h hh j => ?_⟩, fun g hg j => ⟨r g j, by linear_combination hrq g j hg⟩⟩
  · filter_upwards [hy.1 (k + 1) g₀ hg₀, hwc w (a + 1 + k) g₀ hg₀, self_mem_nhdsWithin] with g hg1 hg2 hg3
    intro j
    apply memBaseAddPowIdeal_of_X_pow_mul hQt hS (a + 1) k
    have e : AnnulusBaseChangeX p R ^ (a + 1) * (q g j - q g₀ j) = AnnulusBaseChangeX p R ^ a * (y g j - y g₀ j) -
        (tensorAnnulusAction p R ρ th g w j - tensorAnnulusAction p R ρ th g₀ w j) - ιQ p R (r g j - r g₀ j) := by
      rw [map_sub]; linear_combination -(hrq g j hg3) + hrq g₀ j hg₀
    rw [e]
    refine memBaseAddPowIdeal_sub (memBaseAddPowIdeal_sub ?_ (memBaseAddPowIdeal_of_mem_pow ?_)) (memBaseAddPowIdeal_base _ _)
    · have := memBaseAddPowIdeal_X_pow_mul a (hg1 j)
      have e2 : a + 1 + k = k + 1 + a := by ring
      rw [e2]; exact this
    · have := (ArtinGaloisProofs.thm4.mem_smul_top_pi _ _).1 hg2 j
      rwa [Pi.sub_apply] at this
  · have hgh : g * h ∈ G'' := G''.mul_mem hg hh
    have E1 := hrq (g * h) j hgh
    have E2 := hrq g j hg
    have hv : AnnulusBaseChangeX p R ^ (a + 1) • q h =
        AnnulusBaseChangeX p R ^ a • y h - (tensorAnnulusAction p R ρ th h w - w) - toTensorAnnulus p R (r h) := funext fun i => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toTensorAnnulus]
      linear_combination -(hrq h i hh)
    have E3 : AnnulusBaseChangeX p R ^ (a + 1) * tensorAnnulusAction p R ρ th g (q h) j =
        AnnulusBaseChangeX p R ^ a * tensorAnnulusAction p R ρ th g (y h) j - (tensorAnnulusAction p R ρ th (g * h) w j - tensorAnnulusAction p R ρ th g w j) -
          tensorAnnulusAction p R ρ th g (toTensorAnnulus p R (r h)) j := by
      have := congrFun (ArtinGaloisProofs.thm4.tensorAnnulusAction_smulX hfix ρ th g (a + 1) (q h)) j
      rw [hv, tensorAnnulusAction_sub, tensorAnnulusAction_sub, tensorAnnulusAction_sub, ArtinGaloisProofs.thm4.tensorAnnulusAction_smulX hfix,
        ← ArtinGaloisProofs.thm4.tensorAnnulusAction_mul hfix hmul ρ th g h (hρm g hg h hh) (hthm g h)] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linear_combination -this
    obtain ⟨r2, hr2⟩ := tensorAnnulusAction_toTensorAnnulus_mem hfix ρ th g (r h) j
    obtain ⟨s, hs⟩ := hy.2 g hg h hh j
    have e : AnnulusBaseChangeX p R ^ (a + 1) * (q (g * h) j - (q g j + tensorAnnulusAction p R ρ th g (q h) j)) =
        ιQ p R (PolynomialVariableImage p R ^ a * s - r (g * h) j + r g j + r2) := by
      rw [map_add, map_add, map_sub, map_mul, map_pow, ιQ_X]
      rw [hr2] at E3
      linear_combination -E1 + E2 - E3 + AnnulusBaseChangeX p R ^ a * hs
    exact div0 hQt hS (a + 1) _ _ e
end Step

end
end ArtinGaloisProofs.CircleQuotientDevissage
