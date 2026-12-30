import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Cover
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Family
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.GaloisFromTowers

set_option autoImplicit false

open Filter NumberField MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Nearby

variable {𝔉 : MumfordTateTateForms.LG.Families}

theorem exists_presentation_val (hP : ExistsPresentation) (n : ℕ) : ∃ a : ℕ, 0 < a ∧
    ∀ {K₀ K : IntermediateField ℚ ℂ} [NumberField K] {g l p C : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g}
      {io : ℂ →+* ℂ_[p]} {ι : K →+* ℂ_[p]} {z x} (A : Approximation x) {Q : ℕ → ℕ} (D : ℕ),
      Std Φ K l → z ∈ Φ.T → Φ.Good io z → Φ.Near io z x → (∀ y : K, ι y = io y) →
      (∀ᶠ j in A.filter, A.scale j ≤ Q j ^ C) → ∀ᶠ j in A.filter, Q j ^ a ≤ A.scale j →
      ∀ (N : ℕ) (X : Tow Φ K N) (I J : Type) [Finite I] [Finite J] (F : Matrix I J X.S)
        (V : Subring ℂ_[p]) (Γ : Set X.G),
        (∀ γ, γ ∈ Γ ↔ ∃ τ : ℂ_[p] ≃ₐ[Φ.Kx io K z (A.point j)] ℂ_[p], ∀ f : X.S,
          τ (Φ.val io z (A.point j) (MumfordTateTateForms.LG.ext Φ f)) =
            Φ.val io z (A.point j) (MumfordTateTateForms.LG.ext Φ (γ.1 f))) →
        (∀ f : X.S, Φ.val io z x (MumfordTateTateForms.LG.ext Φ f) ∈ V) →
        (∀ f : X.S, Φ.val io z (A.point j) (MumfordTateTateForms.LG.ext Φ f) ∈ V) →
        (∀ u v, X.HasIntegralSize (Q j ^ 8) (F u v)) → ((fun γ : X.G => F.map γ.1) '' Γ).ncard ≤ D → ∀ γ ∈ Γ,
        ∃ H N ρ : ℕ, Q j ^ 4 ≤ H ∧ H ^ 10 * (N + ρ) ≤ A.scale j ^ (A.exponent + a) ∧
          Nonempty (Presentation ι V H N ρ fun i (u : I × J) =>
            Φ.val io z (A.point j) (MumfordTateTateForms.LG.ext Φ (cond i (γ.1 (F u.1 u.2)) (F u.1 u.2)).1)) := by
  obtain ⟨a, ha, hP⟩ := exists_presentation_point hP n
  refine ⟨a, ha, ?_⟩
  intro K₀ K _ g l p C _ Φ io ι z x A Q D h hz hg hx hι hQ
  obtain ⟨E, hE⟩ := exists_encard_conjugates_le_mul h hz hg hι
  filter_upwards [hP K p ι x A Q C (cc Φ ^ 2 + 1) (E * D) hQ]
    with j hP hQs N X I J _ _ F V Γ hΓ hxV hV hF hD γ hγ
  have hj := near_point A hx j
  obtain ⟨φ, hφ⟩ := val_hom h X io hz hg hj
  have hval (f : X.S) := (hφ f).1.symm
  simp only [hval] at hΓ hV ⊢
  obtain ⟨τ, hτ⟩ := (hΓ γ).1 hγ
  let b := discriminant h X ^ Q j ^ 8
  have hb (γ : X.G) : γ.1 b = b := (X.fixed b).2 (pow_mem (pol_le (bd_mem h)) _) γ γ.2
  have hconj : (conjugates ι (A.point j) fun u : I × J => φ b * φ (F u.1 u.2)).encard ≤
      (E * D : ℕ) := by
    rw [← Nat.cast_le (α := ℕ∞), (Set.toFinite _).cast_ncard_eq] at hD
    rw [Nat.cast_mul]
    refine (hE _ hj _ _).trans (mul_le_mul' le_rfl (le_trans (Set.encard_le_encard ?_)
      ((Set.encard_image_le (fun (M : Matrix I J X.S) (u : I × J) => φ b * φ (M u.1 u.2)) _).trans
        hD)))
    rintro _ ⟨τ, rfl⟩
    obtain ⟨-, -, γ, hγ⟩ := exists_tower_aut_eq_galois_action_on_values h hz hg hj X τ
    simp only [hval] at hγ
    exact ⟨_, ⟨γ, (hΓ γ).2 ⟨τ, hγ⟩, rfl⟩, funext fun u => by
      simp only [Function.comp_apply, map_mul, hγ, hb, Matrix.map_apply]⟩
  have hweight (u : I × J) :
      HasWeight (A.point j) ((cc Φ ^ 2 + 1) * Q j ^ 8) (φ b * φ (F u.1 u.2)) := by
    have := (hasWeight_of_sz h (hF u.1 u.2)).map φ
    rwa [comp_coordinates h.fam hz _ fun f => (hφ f).1, map_mul] at this
  have hio (y : 𝓞 K) : ι y ∈ V := by
    rw [hι, ← val_cst h.fam io hz x]
    exact hxV ⟨_, X.le (pol_le (cst_pol (mem_localizedIntegers_one_iff.2 ⟨y.1.2, y.isIntegral_coe.algebraMap⟩)))⟩
  obtain ⟨H, N, ρ, hH, hρ, P⟩ := hP hQs (I × J) (fun u => φ (F u.1 u.2)) V _
    (toRingEquiv_mem_fixing hι τ) (φ b) (hV b)
    (unit_norm φ (fun f => (hφ f).2) ((isUnit_discriminant h X).pow _))
    ((hτ b).trans (congrArg φ (hb γ)))
    (fun i => ⟨norm_le_one_of_near hg hx i, value_extendZero_coordinate h.fam io hz x i ▸ hxV (X.y i)⟩) hio
    (fun u => ⟨hweight u, hV _, Set.mem_of_eq_of_mem (hτ _) (hV _)⟩) hconj
  refine ⟨H, N, ρ, hH, hρ, ?_⟩
  convert P using 4 with i u
  cases i
  exacts [rfl, (hτ _).symm]

end MainClauses.AnabelianReciprocity.ProP.Bound.Nearby
