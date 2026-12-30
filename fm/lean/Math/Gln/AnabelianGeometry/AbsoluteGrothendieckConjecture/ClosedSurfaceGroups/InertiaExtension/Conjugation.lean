import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.InertiaSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem galois_map_mem_maxUnramified (τ : padicAbsGaloisGroup p) {a : PadicAlgCl p} (ha : a ∈ maxUnramified p) : τ a ∈ maxUnramified p := by
  have h : (maxUnramified p).map (τ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) ≤ maxUnramified p := by
    unfold maxUnramified
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, ⟨m, hm, hpm, hb⟩, rfl⟩
    exact ⟨m, hm, hpm, by rw [← map_pow, hb, map_one]⟩
  exact h ⟨a, ha, rfl⟩

theorem conj_mem_padicInertiaSubgroup (τ : padicAbsGaloisGroup p) {σ : padicAbsGaloisGroup p} (hσ : σ ∈ padicInertiaSubgroup p) :
    τ⁻¹ * σ * τ ∈ padicInertiaSubgroup p := by
  rw [padicInertiaSubgroup, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  have h1 := hσ (τ x) (galois_map_mem_maxUnramified p τ hx)
  show τ⁻¹ (σ (τ x)) = x
  rw [h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)}

def inertiaConj (τ : Γ) (σ : InertiaOfOpenSubgroup p Γ) : InertiaOfOpenSubgroup p Γ :=
  ⟨⟨(τ : padicAbsGaloisGroup p)⁻¹ * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * τ, conj_mem_padicInertiaSubgroup p τ (σ : padicInertiaSubgroup p).2⟩,
    Γ.mul_mem (Γ.mul_mem (Γ.inv_mem τ.2) σ.2) τ.2⟩

theorem inertiaConj_coe (τ : Γ) (σ : InertiaOfOpenSubgroup p Γ) : (((inertiaConj p τ σ : InertiaOfOpenSubgroup p Γ) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) =
    (τ : padicAbsGaloisGroup p)⁻¹ * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * τ := rfl

theorem inertiaConj_one (τ : Γ) : inertiaConj p τ 1 = 1 := by
  apply Subtype.ext; apply Subtype.ext
  rw [inertiaConj_coe]; simp

theorem continuous_inertiaConj (τ : Γ) : Continuous (inertiaConj p τ) :=
  Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const) _) _
end

section
variable {F : Type} [Group F] [TopologicalSpace F]
theorem isHom_apply_conj_of_mem₂ {V : Subgroup F} {lam : F → ℤ_[p]} (h : IsHom p V lam) {a b : F} (ha : a ∈ V)
    (hb : b ∈ V) : lam (a * b * a⁻¹) = lam b := by
  have h1 := h.2 (a * b * a⁻¹) (V.mul_mem (V.mul_mem ha hb) (V.inv_mem ha)) a ha
  have h2 := h.2 a ha b hb
  rw [show a * b * a⁻¹ * a = a * b by group, h2] at h1
  linear_combination -h1
end

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem continuous_conjNormal_ker (π : E →* Γ) (γ : E) : Continuous (MulAut.conjNormal γ : MulAut π.ker) := by
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ (MulAut.conjNormal γ : MulAut π.ker)) =
      fun v : π.ker => γ * (v : E) * γ⁻¹ := by
    funext v; exact MulAut.conjNormal_apply _ _
  rw [this]
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

def sectionConjDefect (π : E →* Γ) (s : InertiaOfOpenSubgroup p Γ →* E)
    (hs : ∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) (γ : E)
    (σ : InertiaOfOpenSubgroup p Γ) : π.ker :=
  ⟨γ⁻¹ * s σ * γ * (s (inertiaConj p (π γ) σ))⁻¹, by
    apply Subtype.ext
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hs, inertiaConj_coe,
      Subgroup.coe_one]
    group⟩

theorem df_val (π : E →* Γ) (s : InertiaOfOpenSubgroup p Γ →* E)
    (hs : ∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) (γ : E)
    (σ : InertiaOfOpenSubgroup p Γ) : ((sectionConjDefect p π s hs γ σ : π.ker) : E) =
      γ⁻¹ * s σ * γ * (s (inertiaConj p (π γ) σ))⁻¹ := rfl

theorem sectionConjDefect_one (π : E →* Γ) (s : InertiaOfOpenSubgroup p Γ →* E)
    (hs : ∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) (γ : E) :
    sectionConjDefect p π s hs γ 1 = 1 := by
  apply Subtype.ext
  rw [df_val, inertiaConj_one]; simp

theorem continuous_sectionConjDefect (π : E →* Γ) (s : InertiaOfOpenSubgroup p Γ →* E) (hsc : Continuous s)
    (hs : ∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) (γ : E) :
    Continuous (sectionConjDefect p π s hs γ) :=
  Continuous.subtype_mk (((continuous_const.mul hsc).mul continuous_const).mul
    (hsc.comp (continuous_inertiaConj p (π γ))).inv) _

theorem df_key (π : E →* Γ) (s : InertiaOfOpenSubgroup p Γ →* E)
    (hs : ∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker)
    (hρ : ∀ σ (f : π.ker), ((ρ σ f : π.ker) : E) = s σ * f * (s σ)⁻¹) (γ : E) (σ : InertiaOfOpenSubgroup p Γ)
    (v : π.ker) : ρ σ (MulAut.conjNormal γ v) = MulAut.conjNormal γ
      (sectionConjDefect p π s hs γ σ * ρ (inertiaConj p (π γ) σ) v * (sectionConjDefect p π s hs γ σ)⁻¹) := by
  apply Subtype.ext
  rw [hρ, MulAut.conjNormal_apply, MulAut.conjNormal_apply]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, hρ, df_val]
  group
end

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension
