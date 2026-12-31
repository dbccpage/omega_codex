import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.LinearFormsSpecialization.ClassGroupCocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem point_beta_map_add₂_atEveryPrime (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [PtAtEveryPrime.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem point_beta_map_zero_atEveryPrime : z.β 0 = 0 := by
  simp [PtAtEveryPrime.β, form]

theorem point_beta_map_neg_atEveryPrime (a : M.B) : z.β (-a) = -z.β a := by
  have h := point_beta_map_add₂_atEveryPrime z a (-a)
  rw [add_neg_cancel, point_beta_map_zero_atEveryPrime] at h
  linear_combination -h

theorem point_beta_mem_FF₄_atEveryPrime (a : M.B) : z.β a ∈ z.G.FF := by
  have hs : z.β a ∈ Subfield.closure ((z.G.C' : Set z.G.CC) ∪ Set.range z.G.θ) := by
    refine Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ ?_ ?_
    · exact Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩))
  have : z.β a ∈ (z.G.FF : Set z.G.CC) := by
    rw [z.G.FF_eq]
    exact subset_closure hs
  exact this

theorem automorphism_fixes_point_beta_atEveryPrime (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := σ.2.2 _ (point_beta_mem_FF₄_atEveryPrime z a)

theorem beta_injective_of_norm_lower_bound₂_atEveryPrime (hc : ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖z.β a‖) : Function.Injective z.β := by
  obtain ⟨c, hc0, hc⟩ := hc
  intro a b hab
  have h1 : z.β (a - b) = 0 := by
    rw [sub_eq_add_neg, point_beta_map_add₂_atEveryPrime, point_beta_map_neg_atEveryPrime, hab, add_neg_cancel]
  have h2 := hc (a - b)
  rw [h1, norm_zero] at h2
  have h3 : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h3)

def pointClassStabilizerAtEveryPrime (x : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | Eqv z.β x (σ.1 x)}
  mul_mem' := by
    rintro σ τ ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    show σ.1 (τ.1 x) = _
    rw [hb, map_add, automorphism_fixes_point_beta_atEveryPrime, ha, point_beta_map_add₂_atEveryPrime]
    ring
  one_mem' := ⟨0, by rw [point_beta_map_zero_atEveryPrime, add_zero]; rfl⟩
  inv_mem' := by
    rintro σ ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    have h := congrArg (σ⁻¹).1 ha
    rw [gaussAut_inv_apply_apply, map_add, automorphism_fixes_point_beta_atEveryPrime] at h
    rw [point_beta_map_neg_atEveryPrime]
    linear_combination -h

theorem beta_P_eq_sub_of_mem_classStabilizer₂_atEveryPrime (x : z.G.CC) (σ : z.G.De) (h : σ ∈ pointClassStabilizerAtEveryPrime z x) : z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩

theorem P_mul_of_mem_classStabilizer₂_atEveryPrime (hinj : Function.Injective z.β) (x : z.G.CC) (σ τ : z.G.De) (hσ : σ ∈ pointClassStabilizerAtEveryPrime z x)
    (hτ : τ ∈ pointClassStabilizerAtEveryPrime z x) : z.P x (σ * τ) = z.P x σ + z.P x τ := by
  apply hinj
  rw [beta_P_eq_sub_of_mem_classStabilizer₂_atEveryPrime z x _ ((pointClassStabilizerAtEveryPrime z x).mul_mem hσ hτ), point_beta_map_add₂_atEveryPrime, beta_P_eq_sub_of_mem_classStabilizer₂_atEveryPrime z x _ hσ, beta_P_eq_sub_of_mem_classStabilizer₂_atEveryPrime z x _ hτ]
  have e : τ.1 x = x + z.β (z.P x τ) := by rw [beta_P_eq_sub_of_mem_classStabilizer₂_atEveryPrime z x _ hτ]; ring
  show σ.1 (τ.1 x) - x = _
  rw [e, map_add, automorphism_fixes_point_beta_atEveryPrime, beta_P_eq_sub_of_mem_classStabilizer₂_atEveryPrime z x _ hτ]
  ring

theorem P_inv_of_mem_classStabilizer_atEveryPrime (hinj : Function.Injective z.β) (x : z.G.CC) (σ : z.G.De) (hσ : σ ∈ pointClassStabilizerAtEveryPrime z x) :
    z.P x σ⁻¹ = -z.P x σ := by
  apply hinj
  rw [beta_P_eq_sub_of_mem_classStabilizer₂_atEveryPrime z x _ ((pointClassStabilizerAtEveryPrime z x).inv_mem hσ), point_beta_map_neg_atEveryPrime, beta_P_eq_sub_of_mem_classStabilizer₂_atEveryPrime z x _ hσ]
  have e : σ.1 x = x + z.β (z.P x σ) := by rw [beta_P_eq_sub_of_mem_classStabilizer₂_atEveryPrime z x _ hσ]; ring
  have h := congrArg (σ⁻¹).1 e
  rw [gaussAut_inv_apply_apply, map_add, automorphism_fixes_point_beta_atEveryPrime, beta_P_eq_sub_of_mem_classStabilizer₂_atEveryPrime z x _ hσ] at h
  linear_combination -h

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
