import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.ClassCocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroups

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.Pl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem classPoint_beta_add_atEveryPrime (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [PtAtEveryPrime.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem classPoint_beta_zero_atEveryPrime : z.β 0 = 0 := by
  simp [PtAtEveryPrime.β, form]

theorem classPoint_beta_neg_atEveryPrime (a : M.B) : z.β (-a) = -z.β a := by
  have h := classPoint_beta_add_atEveryPrime z a (-a)
  rw [add_neg_cancel, classPoint_beta_zero_atEveryPrime] at h
  linear_combination -h

theorem classPoint_beta_mem_gaussField_atEveryPrime (a : M.B) : z.β a ∈ z.G.FF := by
  have hs : z.β a ∈ Subfield.closure ((z.G.C' : Set z.G.CC) ∪ Set.range z.G.θ) := by
    refine Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ ?_ ?_
    · exact Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩))
  have : z.β a ∈ (z.G.FF : Set z.G.CC) := by
    rw [z.G.FF_eq]
    exact subset_closure hs
  exact this

theorem aut_apply_beta_atEveryPrime (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := σ.2.2 _ (classPoint_beta_mem_gaussField_atEveryPrime z a)

theorem beta_injective_of_lower_bound_atEveryPrime (hc : ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖z.β a‖) : Function.Injective z.β := by
  obtain ⟨c, hc0, hc⟩ := hc
  intro a b hab
  have h1 : z.β (a - b) = 0 := by
    rw [sub_eq_add_neg, classPoint_beta_add_atEveryPrime, classPoint_beta_neg_atEveryPrime, hab, add_neg_cancel]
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
    rw [hb, map_add, aut_apply_beta_atEveryPrime, ha, classPoint_beta_add_atEveryPrime]
    ring
  one_mem' := ⟨0, by rw [classPoint_beta_zero_atEveryPrime, add_zero]; rfl⟩
  inv_mem' := by
    rintro σ ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    have h := congrArg (σ⁻¹).1 ha
    rw [gaussAut_inv_apply_apply, map_add, aut_apply_beta_atEveryPrime] at h
    rw [classPoint_beta_neg_atEveryPrime]
    linear_combination -h

theorem beta_classCocycle_eq_sub_atEveryPrime (x : z.G.CC) (σ : z.G.De) (h : σ ∈ pointClassStabilizerAtEveryPrime z x) : z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩

theorem classCocycle_mul_atEveryPrime (hinj : Function.Injective z.β) (x : z.G.CC) (σ τ : z.G.De) (hσ : σ ∈ pointClassStabilizerAtEveryPrime z x)
    (hτ : τ ∈ pointClassStabilizerAtEveryPrime z x) : z.P x (σ * τ) = z.P x σ + z.P x τ := by
  apply hinj
  rw [beta_classCocycle_eq_sub_atEveryPrime z x _ ((pointClassStabilizerAtEveryPrime z x).mul_mem hσ hτ), classPoint_beta_add_atEveryPrime, beta_classCocycle_eq_sub_atEveryPrime z x _ hσ, beta_classCocycle_eq_sub_atEveryPrime z x _ hτ]
  have e : τ.1 x = x + z.β (z.P x τ) := by rw [beta_classCocycle_eq_sub_atEveryPrime z x _ hτ]; ring
  show σ.1 (τ.1 x) - x = _
  rw [e, map_add, aut_apply_beta_atEveryPrime, beta_classCocycle_eq_sub_atEveryPrime z x _ hτ]
  ring

theorem classCocycle_inv_atEveryPrime (hinj : Function.Injective z.β) (x : z.G.CC) (σ : z.G.De) (hσ : σ ∈ pointClassStabilizerAtEveryPrime z x) :
    z.P x σ⁻¹ = -z.P x σ := by
  apply hinj
  rw [beta_classCocycle_eq_sub_atEveryPrime z x _ ((pointClassStabilizerAtEveryPrime z x).inv_mem hσ), classPoint_beta_neg_atEveryPrime, beta_classCocycle_eq_sub_atEveryPrime z x _ hσ]
  have e : σ.1 x = x + z.β (z.P x σ) := by rw [beta_classCocycle_eq_sub_atEveryPrime z x _ hσ]; ring
  have h := congrArg (σ⁻¹).1 e
  rw [gaussAut_inv_apply_apply, map_add, aut_apply_beta_atEveryPrime, beta_classCocycle_eq_sub_atEveryPrime z x _ hσ] at h
  linear_combination -h

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.Pl

end
