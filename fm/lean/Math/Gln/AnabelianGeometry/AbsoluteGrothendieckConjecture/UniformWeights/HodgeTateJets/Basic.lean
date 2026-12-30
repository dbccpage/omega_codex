import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.StableSubspaceEigenvectorsKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.TwistRestriction

namespace AbsoluteGrothendieck.UniformWeights.Jet
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem dif_map_addMonoidHom {F A B : Type} [Group F] [AddCommGroup A] [AddCommGroup B] (T : A →+ B) (l : List F)
    (h : F → A) : dif l (fun z => T (h z)) = T (dif l h) := by
  induction l generalizing h with
  | nil => rfl
  | cons v l ih =>
    simp only [dif]
    rw [← ih]
    simp only [map_sub]

theorem dif_fun_add₂ {F A : Type} [Group F] [AddCommGroup A] (l : List F) (h h' : F → A) :
    dif l (fun z => h z + h' z) = dif l h + dif l h' := by
  induction l generalizing h h' with
  | nil => rfl
  | cons v l ih =>
    simp only [dif]
    rw [← ih]
    congr 1
    funext y
    abel

theorem dif_comp_monoidHom₂ {F E A : Type} [Group F] [Group E] [AddCommGroup A] (φ : F →* E) (l : List F) (h : E → A) :
    dif l (fun z => h (φ z)) = dif (l.map φ) h := by
  induction l generalizing h with
  | nil => simp [dif]
  | cons v l ih =>
    simp only [dif, List.map_cons, map_mul]
    exact ih fun y => h (φ v * y) - h y

theorem dif_congr_of_mem_subgroup {F A : Type} [Group F] [AddCommGroup A] (N : Subgroup F) (l : List F) (hl : ∀ v ∈ l, v ∈ N)
    (h h' : F → A) (e : ∀ z ∈ N, h z = h' z) : dif l h = dif l h' := by
  induction l generalizing h h' with
  | nil => exact e 1 N.one_mem
  | cons v l ih =>
    simp only [dif]
    refine ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) _ _ fun z hz => ?_
    rw [e z hz, e _ (N.mul_mem (hl v List.mem_cons_self) hz)]

theorem dif_fun_zero₂ {F A : Type} [Group F] [AddCommGroup A] (l : List F) : dif l (fun _ : F => (0 : A)) = 0 := by
  simpa using dif_map_addMonoidHom (0 : A →+ A) l fun _ => 0

def funsKilledByDiffs {F : Type} [Group F] [TopologicalSpace F] (N : Subgroup F) (j : ℕ) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := {f | Continuous f ∧ ∀ l : List F, (∀ v ∈ l, v ∈ N) → l.length = j → ∀ y,
    dif l (fun z => f (z * y)) = 0}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.add hg, fun l h1 h2 y => ?_⟩
    have := dif_fun_add₂ l (fun z => f (z * y)) fun z => g (z * y)
    rw [hf' l h1 h2 y, hg' l h1 h2 y, add_zero] at this
    exact this
  zero_mem' := ⟨continuous_const, fun l _ _ _ => dif_fun_zero₂ l⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨continuous_const.mul hf, fun l h1 h2 y => ?_⟩
    have := dif_map_addMonoidHom (AddMonoidHom.mulLeft c) l fun z => f (z * y)
    rw [hf' l h1 h2 y, map_zero] at this
    exact this

variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

def inertiaRingHom (τ : padicInertiaSubgroup p) : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (τ : padicAbsGaloisGroup p)

theorem smul_eq_inertiaRingHom (τ : padicInertiaSubgroup p) (x : ℂ_[p]) : τ • x = inertiaRingHom p τ x := rfl

theorem inertiaRingHom_inv_apply (τ : padicInertiaSubgroup p) (x : ℂ_[p]) : inertiaRingHom p τ⁻¹ (inertiaRingHom p τ x) = x :=
  inv_smul_smul (τ : padicAbsGaloisGroup p) x

theorem T_inv2 (τ : padicInertiaSubgroup p) (x : ℂ_[p]) : inertiaRingHom p τ (inertiaRingHom p τ⁻¹ x) = x :=
  smul_inv_smul (τ : padicAbsGaloisGroup p) x

theorem continuous_inertiaRingHom (τ : padicInertiaSubgroup p) : Continuous (inertiaRingHom p τ) := 
  (continuous_const (y := (τ : padicAbsGaloisGroup p))).smul (continuous_id (X := ℂ_[p]))

def semilinearPullback (ρ : H0 →* MulAut F) (σ : H0) : (F → ℂ_[p]) →+ (F → ℂ_[p]) where
  toFun f := fun y => inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (f (ρ σ y))
  map_zero' := by funext y; simp
  map_add' f g := by funext y; simp

theorem wt_iff_semilinearPullback_eq_smul (ρ : H0 →* MulAut F) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (f : F → ℂ_[p]) :
    HasCyclotomicWeightOn p ρ H k f ↔ ∀ σ : {σ : H0 // (σ : padicInertiaSubgroup p) ∈ H},
      semilinearPullback p ρ σ.1 f = inertiaRingHom p ((σ.1 : H0) : padicInertiaSubgroup p)⁻¹ (cyclotomicCharPow p σ.1 k) • f := by
  constructor
  · intro h σ
    funext y
    change inertiaRingHom p _ (f (ρ σ.1 y)) = inertiaRingHom p _ (cyclotomicCharPow p σ.1 k) * f y
    rw [h σ.1 σ.2 y, map_mul, smul_eq_inertiaRingHom, inertiaRingHom_inv_apply]
  · intro h σ hσ y
    have := congrFun (h ⟨σ, hσ⟩) y
    change inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (f (ρ σ y)) = inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (cyclotomicCharPow p σ k) * f y at this
    have h2 := congrArg (inertiaRingHom p σ) this
    rw [map_mul, T_inv2, T_inv2] at h2
    exact h2

theorem mem_span_weightVectors_of_stable (ρ : H0 →* MulAut F) (H : Subgroup (padicInertiaSubgroup p)) (S : Submodule ℂ_[p] (F → ℂ_[p]))
    (hS : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ f ∈ S, semilinearPullback p ρ σ f ∈ S) (f : F → ℂ_[p]) (hf : f ∈ S)
    (hE : f ∈ Submodule.span ℂ_[p] {f' | ∃ k, HasCyclotomicWeightOn p ρ H k f'}) :
    f ∈ Submodule.span ℂ_[p] {f' | f' ∈ S ∧ ∃ k, HasCyclotomicWeightOn p ρ H k f'} := by
  simp only [wt_iff_semilinearPullback_eq_smul] at hE ⊢
  exact hodgeTateJets_key (fun σ : {σ : H0 // (σ : padicInertiaSubgroup p) ∈ H} => semilinearPullback p ρ σ.1)
    (fun σ => inertiaRingHom p ((σ.1 : H0) : padicInertiaSubgroup p)⁻¹)
    (fun σ c v => by funext y; exact map_mul (inertiaRingHom p _) _ _) _ S (fun σ => hS σ.1 σ.2) f hf hE

theorem semilinearPullback_mem_funsKilledByDiffs (ρ : H0 →* MulAut F) (σ : H0) (hc : Continuous (ρ σ)) (N : Subgroup F)
    (hN : ∀ u ∈ N, ρ σ u ∈ N) (j : ℕ) : ∀ f ∈ funsKilledByDiffs p N j, semilinearPullback p ρ σ f ∈ funsKilledByDiffs p N j := by
  rintro f ⟨hf, hf'⟩
  refine ⟨(continuous_inertiaRingHom p _).comp (hf.comp hc), fun l h1 h2 y => ?_⟩
  have e1 := dif_map_addMonoidHom (inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹).toAddMonoidHom l fun z => f (ρ σ (z * y))
  have e2 := dif_comp_monoidHom₂ (ρ σ).toMonoidHom l fun z => f (z * ρ σ y)
  rw [hf' _ (by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    exact hN w (h1 w hw)) (by simpa using h2)] at e2
  have e3 : (fun z => f (ρ σ (z * y))) = fun z => f ((ρ σ).toMonoidHom z * ρ σ y) := by
    funext z; rw [map_mul]; rfl
  rw [e3, e2, map_zero] at e1
  exact e1

end
end AbsoluteGrothendieck.UniformWeights.Jet
