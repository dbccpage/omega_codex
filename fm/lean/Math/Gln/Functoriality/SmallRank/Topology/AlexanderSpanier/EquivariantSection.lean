import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Defs
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.NearMinimalSection
variable {S D Γ : Type} [Group Γ] [MulAction Γ S] [MulAction Γ D]

theorem near_min (ρ : D → ℝ) (hρ : ∀ y, 0 ≤ ρ y) (T : Set D) (hT : T.Nonempty) :
    ∃ y ∈ T, ∀ y' ∈ T, ρ y ≤ ρ y' + 1 := by
  have hne : (ρ '' T).Nonempty := hT.image ρ
  have hbd : BddBelow (ρ '' T) := ⟨0, by rintro _ ⟨y, -, rfl⟩; exact hρ y⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_one (sInf (ρ '' T)))
  refine ⟨y, hy, fun y' hy' => ?_⟩
  have := csInf_le hbd (Set.mem_image_of_mem ρ hy')
  linarith

variable (Γ S) in
theorem exists_rep : ∃ r : S → S, (∀ (γ : Γ) σ, r (γ • σ) = r σ) ∧ ∀ σ, ∃ g : Γ, g • σ = r σ := by
  refine ⟨fun σ => (Quotient.mk (MulAction.orbitRel Γ S) σ).out, fun γ σ => ?_, fun σ => ?_⟩
  · have h : Quotient.mk (MulAction.orbitRel Γ S) (γ • σ) = Quotient.mk _ σ :=
      Quotient.sound (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩)
    simp only [h]
  · have h : MulAction.orbitRel Γ S (Quotient.mk (MulAction.orbitRel Γ S) σ).out σ :=
      Quotient.mk_out (s := MulAction.orbitRel Γ S) σ
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
    exact ⟨g, hg⟩

theorem smul_inj (free : ∀ (γ : Γ) (σ : S) (x : D), γ • σ = σ → γ • x = x → γ = 1)
    {a b : Γ} {q : S × D} (h : a • q = b • q) : a = b := by
  have h' : (b⁻¹ * a) • q = q := by rw [mul_smul, h, inv_smul_smul]
  have := free (b⁻¹ * a) q.1 q.2 (congrArg Prod.fst h') (congrArg Prod.snd h')
  exact (inv_mul_eq_one.1 this).symm

theorem exists_map (ρ : D → ℝ) (hρ : ∀ y, 0 ≤ ρ y)
    (free : ∀ (γ : Γ) (σ : S) (x : D), γ • σ = σ → γ • x = x → γ = 1) :
    ∃ (r : S → S) (s : S × D → Γ), (∀ σ, ∃ g : Γ, g • σ = r σ) ∧ (∀ (γ : Γ) p, s (γ • p) = γ * s p) ∧
      ∀ σ y, s (σ, y) • r σ = σ ∧ ∀ g : Γ, g • σ = r σ → ρ ((s (σ, y))⁻¹ • y) ≤ ρ (g • y) + 1 := by
  obtain ⟨r, hinv, hr⟩ := exists_rep S Γ
  have hpick : ∀ T : Set D, T.Nonempty → ∃ y ∈ T, ∀ y' ∈ T, ρ y ≤ ρ y' + 1 := near_min ρ hρ
  choose pk hpk hmin using hpick
  have hcong : ∀ (T T' : Set D) (h : T.Nonempty) (h' : T'.Nonempty), T = T' → pk T h = pk T' h' := by
    rintro T _ h h' rfl; rfl
  let T : S × D → Set D := fun p => {z | ∃ γ : Γ, γ • (r p.1, z) = p}
  have hT : ∀ (g : Γ) (p : S × D), g • p.1 = r p.1 → g • p.2 ∈ T p := fun g p hg =>
    ⟨g⁻¹, by ext <;> simp [← hg]⟩
  have hne : ∀ p, (T p).Nonempty := fun p => by
    obtain ⟨g, hg⟩ := hr p.1
    exact ⟨_, hT g p hg⟩
  have hTinv : ∀ (γ : Γ) p, T (γ • p) = T p := by
    intro γ p
    ext z
    simp only [T, Set.mem_ofPred_eq, Prod.smul_fst, hinv]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨γ⁻¹ * a, by rw [mul_smul, ha, inv_smul_smul]⟩
    · rintro ⟨a, ha⟩
      exact ⟨γ * a, by rw [mul_smul, ha]⟩
  have hex : ∀ p, ∃ γ : Γ, γ • (r p.1, pk (T p) (hne p)) = p := fun p => hpk (T p) (hne p)
  choose s hs using hex
  refine ⟨r, s, hr, fun γ p => ?_, fun σ y => ?_⟩
  · have h1 := hs (γ • p)
    have h2 : pk (T (γ • p)) (hne _) = pk (T p) (hne p) := hcong _ _ _ _ (hTinv γ p)
    rw [h2, Prod.smul_fst, hinv] at h1
    refine smul_inj free (q := (r p.1, pk (T p) (hne p))) ?_
    rw [h1, mul_smul, hs p]
  · have h := hs (σ, y)
    constructor
    · exact congrArg Prod.fst h
    · intro g hg
      have hy : (s (σ, y))⁻¹ • y = pk (T (σ, y)) (hne _) := by
        have := congrArg Prod.snd h
        simp only [Prod.smul_snd] at this
        exact inv_smul_eq_iff.2 this.symm
      rw [hy]
      exact hmin _ _ _ (hT g (σ, y) hg)

end ArithmeticGroupCohomology.NearMinimalSection
end
end
section
open Topology Filter
noncomputable section
namespace ArithmeticGroupCohomology.Top

theorem secEx : SecEx := by
  intro S D Γ _ _ _ _ n hN
  obtain ⟨e⟩ := hN.cell
  have hcts := hN.cts
  obtain ⟨r, s, hr, heq, hs⟩ := NearMinimalSection.exists_map (S := S) (Γ := Γ) (fun x : D => ‖e x‖)
    (fun _ => norm_nonneg _) hN.free
  refine ⟨s, heq, fun σ x => ?_⟩
  obtain ⟨g, hg⟩ := hr σ
  let R : ℝ := max (‖e x‖ + 1) (‖e (g • x)‖ + 2)
  let C : Set D := {y | ‖e y‖ ≤ R}
  have hC : IsCompact C := by
    have h : C = e.symm '' Metric.closedBall 0 R := by
      ext y
      simp [C, Set.mem_image, e.symm_apply_eq]
    rw [h]
    exact (isCompact_closedBall 0 R).image e.symm.continuous
  refine ⟨{γ | (∃ z ∈ C, γ • z ∈ C) ∧ γ • r σ = σ}, hN.prop C hC _ _, ?_⟩
  have c1 : Continuous fun y : D => ‖e y‖ := e.continuous.norm
  have c2 : Continuous fun y : D => ‖e (g • y)‖ := c1.comp (continuous_const_smul g)
  have h1 : ∀ᶠ y in 𝓝 x, ‖e y‖ < ‖e x‖ + 1 := (c1.tendsto x).eventually_lt_const (lt_add_one _)
  have h2 : ∀ᶠ y in 𝓝 x, ‖e (g • y)‖ < ‖e (g • x)‖ + 1 :=
    (c2.tendsto x).eventually_lt_const (lt_add_one _)
  filter_upwards [h1, h2] with y hy1 hy2
  obtain ⟨hσ, hmin⟩ := hs σ y
  have hz := hmin g hg
  have hR1 : ‖e x‖ + 1 ≤ R := le_max_left _ _
  have hR2 : ‖e (g • x)‖ + 2 ≤ R := le_max_right _ _
  refine ⟨⟨(s (σ, y))⁻¹ • y, ?_, ?_⟩, hσ⟩
  · show ‖e ((s (σ, y))⁻¹ • y)‖ ≤ R
    linarith
  · show ‖e (s (σ, y) • (s (σ, y))⁻¹ • y)‖ ≤ R
    rw [smul_inv_smul]
    linarith

end ArithmeticGroupCohomology.Top
end
end
