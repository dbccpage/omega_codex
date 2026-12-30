import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.StableChainsExist
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.DetectingSubgroup


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

theorem sc_form_hom {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (c : Fin M.h → ℂ_[p]) :
    isContinuousHomToCp p M.V (fun v : M.V => form c (M.ab v)) := by
  refine ⟨?_, fun u v => ?_⟩
  · simp only [form]
    exact continuous_finsetSum _ fun i _ =>
      ((SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp (isHom_ab_coord₇_atEveryPrime M i).1.domRestrict).mul continuous_const
  · change form c (M.ab ((u : X.F) * v)) = _
    rw [ab_mul_of_mem₄_atEveryPrime M u.2 v.2, sc_form_add]

theorem sc_sym_one {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) : y.φ 1 = 1 := by
  have h := y.mul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  exact left_eq_mul.1 h

theorem sc_sym_inv {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) {v : X.F} (hv : v ∈ M.V) :
    y.φ v⁻¹ = (y.φ v)⁻¹ := by
  have h := y.mul v hv v⁻¹ (inv_mem hv)
  rw [mul_inv_cancel, sc_sym_one] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem sc_twist {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (y : SymAtEveryPrime M M) (c : Fin M.h → ℂ_[p]) (hc : M.ClosedFormHasWeight 1 c) :
    M.ClosedFormHasWeight 1 (sc_tw y.σ y.q.toLinearMap c) ∧
    ∀ v ∈ M.V, form c (M.ab (y.φ v)) = chi p y.σ * y.σ • form (sc_tw y.σ y.q.toLinearMap c) (M.ab v) := by
  set σ := y.σ
  set c' := sc_tw y.σ y.q.toLinearMap c
  have hrel : ∀ v ∈ M.V, form c (M.ab (y.φ v)) = chi p σ * σ • form c' (M.ab v) := fun v hv => by
    rw [y.hq v hv]
    exact sc_tw_form σ y.q.toLinearMap c (M.ab v)
  refine ⟨?_, hrel⟩
  obtain ⟨Hc, hco, hcH0, -, hceq⟩ := hc
  obtain ⟨Ht, hto, htH0, -, htw⟩ := y.tw
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 hco
  let H' : Subgroup (padicInertiaSubgroup p) :=
    { carrier := {τ | τ ∈ Ht ∧ ∃ hτ : σ * (τ : padicAbsGaloisGroup p) * σ⁻¹ ∈ padicInertiaSubgroup p, (⟨_, hτ⟩ : padicInertiaSubgroup p) ∈ Hc}
      mul_mem' := fun {a a'} ha ha' => by
        obtain ⟨h1, h2, h3⟩ := ha
        obtain ⟨h1', h2', h3'⟩ := ha'
        have e : σ * ((a * a' : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * σ⁻¹ =
            (σ * (a : padicAbsGaloisGroup p) * σ⁻¹) * (σ * (a' : padicAbsGaloisGroup p) * σ⁻¹) := by
          simp only [Subgroup.coe_mul]; group
        refine ⟨mul_mem h1 h1', e ▸ mul_mem h2 h2', ?_⟩
        convert mul_mem h3 h3' using 1
        exact Subtype.ext e
      one_mem' := by
        have e : σ * ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * σ⁻¹ = 1 := by simp
        refine ⟨one_mem _, e ▸ one_mem _, ?_⟩
        convert one_mem Hc using 1
        exact Subtype.ext e
      inv_mem' := fun {a} ha => by
        obtain ⟨h1, h2, h3⟩ := ha
        have e : σ * ((a⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * σ⁻¹ = (σ * (a : padicAbsGaloisGroup p) * σ⁻¹)⁻¹ := by
          simp only [Subgroup.coe_inv]; group
        refine ⟨inv_mem h1, e ▸ inv_mem h2, ?_⟩
        convert inv_mem h3 using 1
        exact Subtype.ext e }
  have hH'open : IsOpen (H' : Set (padicInertiaSubgroup p)) := by
    have hs : (H' : Set (padicInertiaSubgroup p)) = (Ht : Set (padicInertiaSubgroup p)) ∩ (fun τ : padicInertiaSubgroup p => σ * (τ : padicAbsGaloisGroup p) * σ⁻¹) ⁻¹' O := by
      ext τ
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_⟩
        have : (⟨_, h2⟩ : padicInertiaSubgroup p) ∈ (Subtype.val ⁻¹' O : Set (padicInertiaSubgroup p)) := by rw [hOc]; exact h3
        exact this
      · rintro ⟨h1, h2⟩
        obtain ⟨-, τ1, hτ1, -⟩ := htw ⟨τ, htH0 h1⟩ h1
        have hmem : σ * (τ : padicAbsGaloisGroup p) * σ⁻¹ ∈ padicInertiaSubgroup p := hτ1 ▸ (τ1 : padicInertiaSubgroup p).2
        refine ⟨h1, hmem, ?_⟩
        have : (⟨_, hmem⟩ : padicInertiaSubgroup p) ∈ (Subtype.val ⁻¹' O : Set (padicInertiaSubgroup p)) := h2
        rwa [hOc] at this
    rw [hs]
    exact hto.inter (hO.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const))
  refine ⟨H', hH'open, fun τ hτ => htH0 hτ.1, sc_form_hom M c', fun τ0 hτ0 u hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hτ0
  obtain ⟨huτ, τ1, hτ1, hφ⟩ := htw τ0 h1
  change ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = σ * _ * σ⁻¹ at hτ1
  have hτ1H : (τ1 : padicInertiaSubgroup p) ∈ Hc := by
    convert h3 using 1
    exact Subtype.ext hτ1
  have hφu : y.φ u ∈ M.V := y.bij.mapsTo u.2
  have hmem : X.ρ τ1 (y.φ u) ∈ M.V := by
    rw [hφ u u.2]
    exact y.bij.mapsTo (mul_mem (mul_mem huτ hu) (inv_mem huτ))
  have hE := hceq τ1 hτ1H ⟨y.φ u, hφu⟩ hmem
  dsimp only at hE
  have hab : M.ab (X.ρ τ1 (y.φ u)) = M.ab (y.φ (X.ρ τ0 u)) := by
    rw [hφ u u.2, y.mul _ (mul_mem huτ hu) _ (inv_mem huτ), y.mul _ huτ _ hu, sc_sym_inv y huτ]
    exact ab_conj_of_mem₂_atEveryPrime M (y.bij.mapsTo huτ) (y.bij.mapsTo hu)
  have hχ : inertiaCyclotomicChar p (τ1 : padicInertiaSubgroup p) = inertiaCyclotomicChar p (τ0 : padicInertiaSubgroup p) := inertiaCyclotomicChar_conj₄ σ _ _ hτ1
  rw [hχ] at hE
  set ι0 := (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι ((inertiaCyclotomicChar p (τ0 : padicInertiaSubgroup p) ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) with hι0
  have hιfix : ∀ g : padicAbsGaloisGroup p, g • ι0 = ι0 := fun g => absGalois_smul_zc₂ g _
  change form c' (M.ab (X.ρ τ0 u)) = ι0 * ((τ0 : padicInertiaSubgroup p) • form c' (M.ab u))
  change form c _ = ι0 * ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • form c _ at hE
  change form c' _ = ι0 * ((τ0 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • form c' _
  rw [hab, hrel _ hu, hrel _ u.2, hτ1] at hE
  have h4 := congrArg (σ⁻¹ • ·) hE
  simp only [padicAbsGalois_smul_mul₂, padicAbsGalois_mul_smul₂, padicAbsGalois_inv_smul_smul, absGalois_smul_chi₂, hιfix] at h4
  apply mul_left_cancel₀ (chi_absGalois_ne_zero σ)
  linear_combination h4

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.ScAtEveryPrime

end
