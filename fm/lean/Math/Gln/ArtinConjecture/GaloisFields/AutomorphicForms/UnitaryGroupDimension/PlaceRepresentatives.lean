import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.DivisionAlgebraUnits
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical Matrix
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent

section abs
variable {G : Type} [Group G] {R : Rp G} {J : Subgroup G}

def castSubspace {X Y : LocalComponentDatum R J} (e : X = Y) (D : Submodule ℂ Y.σ.Y) : Submodule ℂ X.σ.Y :=
  cast (congrArg (fun Z : LocalComponentDatum R J => Submodule ℂ Z.σ.Y) e.symm) D

theorem cast_D {X Y : LocalComponentDatum R J} (e : X = Y) (D : Submodule ℂ Y.σ.Y) :
    Module.finrank ℂ (castSubspace e D) = Module.finrank ℂ D ∧
      (D ≤ UnitaryBaseChange.fx Y.σ Y.Jv → castSubspace e D ≤ UnitaryBaseChange.fx X.σ X.Jv) ∧ up R X.i (castSubspace e D) = up R Y.i D := by
  subst e
  exact ⟨rfl, id, rfl⟩

theorem iso_up {Γ : Type} [Group Γ] {σ : Rp Γ} {i : Γ →* G} {Λ : Module.End ℂ σ.Y →ₗ[ℂ] Module.End ℂ R.Y}
    (Lf : Lift σ R i Λ) (K : Set Γ) (θ : Γ → ℂ) {y : R.Y} (hy : y ∈ up R i (⊤ : Submodule ℂ σ.Y))
    (h : ∀ g ∈ K, R.π (i g) y = θ g • y) :
    y ∈ up R i (Submodule.span ℂ {x | ∀ g ∈ K, σ.π g x = θ g • x}) := by
  obtain ⟨U, hyU, hann⟩ := Lf.ann y hy
  refine up_mono (fun u hu => Submodule.subset_span fun g hg => ?_) hyU
  have := hann (σ.π g - θ g • 1) (by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Lf.act g y hy, Lf.one y hy, h g hg,
      sub_self]) u hu
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
  exact this

theorem fr_hom {Y : Type} [AddCommGroup Y] [Module ℂ Y] (d : ℕ) (V : Submodule ℂ Y) [FiniteDimensional ℂ V]
    (T : Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] Y)) (hT : ∀ φ ∈ T, ∀ v, φ v ∈ V) :
    FiniteDimensional ℂ T ∧ Module.finrank ℂ T ≤ d * Module.finrank ℂ V := by
  let f : T →ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] V) :=
    { toFun := fun φ => φ.1.codRestrict V (hT φ.1 φ.2)
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  have inj : Function.Injective f := fun a b e => Subtype.ext (LinearMap.ext fun v => by
    have := congrArg Subtype.val (LinearMap.congr_fun e v)
    exact this)
  have : FiniteDimensional ℂ T := Module.Finite.of_injective f inj
  refine ⟨this, ?_⟩
  calc Module.finrank ℂ T ≤ Module.finrank ℂ ((Fin d → ℂ) →ₗ[ℂ] V) := LinearMap.finrank_le_finrank_of_injective inj
    _ = d * Module.finrank ℂ V := by rw [Module.finrank_linearMap]; simp

end abs

section pick
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k]

def pick (u : AutomorphyLiftingStatement.Pl k) : AutomorphyLiftingStatement.Pl k := if WellOrderingRel (AutomorphyLiftingStatement.conjPlace k u) u then AutomorphyLiftingStatement.conjPlace k u else u

theorem pick_c (u : AutomorphyLiftingStatement.Pl k) : pick (AutomorphyLiftingStatement.conjPlace k u) = pick u := by
  unfold pick
  rw [AutomorphyLiftingStatement.cPl_cPl]
  rcases trichotomous_of WellOrderingRel (AutomorphyLiftingStatement.conjPlace k u) u with h | h | h
  · rw [if_neg (asymm h), if_pos h]
  · rw [h]
  · rw [if_pos h, if_neg (asymm h)]

theorem pick_mem (u : AutomorphyLiftingStatement.Pl k) : pick u = u ∨ pick u = AutomorphyLiftingStatement.conjPlace k u := by
  unfold pick; split_ifs <;> simp

variable (w₁ : AutomorphyLiftingStatement.Pl k)

def rep (u : AutomorphyLiftingStatement.Pl k) : AutomorphyLiftingStatement.Pl k := if u = w₁ ∨ u = AutomorphyLiftingStatement.conjPlace k w₁ then w₁ else pick u

theorem rep_c (u : AutomorphyLiftingStatement.Pl k) : rep w₁ (AutomorphyLiftingStatement.conjPlace k u) = rep w₁ u := by
  unfold rep
  by_cases h : u = w₁ ∨ u = AutomorphyLiftingStatement.conjPlace k w₁
  · rw [if_pos h, if_pos]
    rcases h with rfl | rfl
    · exact .inr rfl
    · exact .inl (AutomorphyLiftingStatement.cPl_cPl _)
  · rw [if_neg h, if_neg, pick_c]
    rintro (e | e)
    · exact h (.inr (by rw [← e, AutomorphyLiftingStatement.cPl_cPl]))
    · exact h (.inl (by rw [← AutomorphyLiftingStatement.cPl_cPl u, e, AutomorphyLiftingStatement.cPl_cPl]))

theorem rep_cov (u : AutomorphyLiftingStatement.Pl k) : Cov (rep w₁ u) u := by
  unfold rep Cov
  split_ifs with h
  · rcases h with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rcases pick_mem u with e | e
    · exact .inl e.symm
    · exact .inr (by rw [e, AutomorphyLiftingStatement.cPl_cPl])

theorem rep_rep (u : AutomorphyLiftingStatement.Pl k) : rep w₁ (rep w₁ u) = rep w₁ u := by
  rcases rep_cov w₁ u with e | e
  · rw [← e]; exact e.symm
  · have h2 : AutomorphyLiftingStatement.conjPlace k u = rep w₁ u := (congrArg (AutomorphyLiftingStatement.conjPlace k) e).trans (AutomorphyLiftingStatement.cPl_cPl _)
    rw [← h2, rep_c]; exact h2.symm

theorem rep_eq {p u : AutomorphyLiftingStatement.Pl k} (ap : rep w₁ p = p) (h : Cov p u) : p = rep w₁ u := by
  rcases h with rfl | rfl
  · exact ap.symm
  · rw [rep_c, ap]

theorem rep_w₁ : rep w₁ w₁ = w₁ := by simp [rep]

theorem rep_split {p : AutomorphyLiftingStatement.Pl k} (ap : rep w₁ p = p) (hc : AutomorphyLiftingStatement.conjPlace k p ≠ p) :
    rep w₁ (AutomorphyLiftingStatement.conjPlace k p) ≠ AutomorphyLiftingStatement.conjPlace k p := by
  rw [rep_c, ap]; exact hc.symm

end pick
end ArtinGaloisProofs.UnitaryFormDimension
