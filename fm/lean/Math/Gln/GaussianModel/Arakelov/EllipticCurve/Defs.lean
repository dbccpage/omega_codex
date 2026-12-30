import Gln.GaussianModel.Varieties.BlockProducts
import Gln.GaussianModel.Cohomology.Motive.Main
import Gln.GaussianModel.Cohomology.Weil.Examples

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Arakelov.Curve
open MvPolynomial GaussianCohomology RamanujanBound Variety GaussianVarieties

def weierstrass : WeierstrassCurve Qbar := ⟨0, 0, 0, -1, 0⟩

open WeierstrassCurve in
instance : weierstrass.IsElliptic := ⟨by norm_num [weierstrass, Δ, b₂, b₄, b₆, b₈]⟩

abbrev curve : Factor where
  d := 1
  c := 1
  eqs := {(X 1 ^ 2 * X 2 - (X 0 ^ 3 - X 0 * X 2 ^ 2) : MvPolynomial (Fin 3) ℤ)}
  finite := Set.finite_singleton _
  smooth := by
    have x := isHomogeneous_X (σ := Fin 3) ℤ
    rw [Set.image_singleton]
    refine GaussianCohomology.Weil.smoothEquations_hypersurface (.map ((((x 1).pow 2).mul (x 2)).sub (((x 0).pow 3).sub ((x 0).mul ((x 2).pow 2)))) _) fun x _ h => ?_
    have a := h 0; have b := h 1; have c := h 2
    simp at a b c
    have : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by grind
    funext i; fin_cases i <;> simp [this]
  regular j f h := by
    rw [Set.image_singleton, Ideal.mem_span_singleton] at h ⊢
    refine (X_prime.left_dvd_or_dvd_right_of_dvd_mul h).resolve_left fun d => ?_
    have := map_dvd (eval (Function.update ![2, 1, (1 : ℚ)] j 0)) d
    fin_cases j <;> simp at this; norm_num at this

abbrev E : Variety Qbar := cubic weierstrass

instance embedded : Embedded E (curve.blocks false) :=
  let e := renameEquiv Qbar (Equiv.uniqueSigma fun _ : Unit => Fin 3)
  { degree := .funUnique Unit ℤ
    reduce := (Cubic.res _).comp e.toAlgHom
    reduce_eq_zero {f} := (Cubic.res_eq_zero _).trans <| by
      rw [Blocks.ideal, Set.iUnion_eq_const (s := {e.symm weierstrass.toProjective.polynomial}), Ideal.mem_span_singleton, ← map_dvd_iff e, e.apply_symm_apply]
      · rfl
      · simp [e, weierstrass, WeierstrassCurve.Projective.polynomial, ← sub_eq_add_neg]
    deg_eq g := by
      refine le_antisymm ?_ ?_ <;> rintro _ ⟨f, m, rfl⟩
      · refine ⟨e.symm f, ?_, congrArg (Cubic.res _) (e.apply_symm_apply f)⟩
        rw [renameEquiv_symm, renameEquiv_apply, rename_eq_aeval]
        exact ((curve.blocks false).space Qbar).aeval_mem (AddEquiv.funUnique Unit ℤ).symm.toAddMonoidHom (fun _ => isWeightedHomogeneous_X ..) m
      · refine ⟨e f, ?_, rfl⟩
        rw [renameEquiv_apply, rename_eq_aeval]
        exact (space Qbar (Fin 3)).aeval_mem (AddEquiv.funUnique Unit ℤ).toAddMonoidHom (fun _ => isWeightedHomogeneous_X ..) m
    irr_eq := by
      change Ideal.map (Cubic.res _) (∏ _ : Unit, Ideal.span (X '' .univ)) = _
      simp [Ideal.map_span, ← Set.range_comp, e, Function.comp_def, renameEquiv]; rfl }

def origin (R : Type) [GaussianFoundations.Laurent.OpField R] [Algebra Qbar R] : ClassSpace E R := ClassSpace.ord R (Cubic.origin weierstrass).sheaf

theorem isOrigin (R : Type) [GaussianFoundations.Laurent.OpField R] [Algebra Qbar R] : IsOrigin (origin R) := Cubic.isOrigin R _

theorem polynomial_eq : weierstrass.toProjective.polynomial = X 1 ^ 2 * X 2 - (X 0 ^ 3 - X 0 * X 2 ^ 2) := by
  simp [weierstrass, WeierstrassCurve.Projective.polynomial, ← sub_eq_add_neg]

irreducible_def i : Qbar := (IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos).choose

theorem i_sq : i ^ 2 = -1 := i_def ▸ (IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos).choose_spec

abbrev var (j : Fin 3) : E.A := Cubic.res weierstrass (X j)

def turnAlg : E.A →ₐ[Qbar] E.A := Ideal.Quotient.liftₐ (.span {weierstrass.toProjective.polynomial})
  ((Cubic.res _).comp (aeval fun j => ![-1, i, 1] j • X j)) <| (Ideal.span_singleton_le_iff_mem (RingHom.ker _)).2 <| (Cubic.res_eq_zero _).2
    ⟨-1, by simp [polynomial_eq, smul_pow, i_sq]; ring⟩

@[simp] theorem turnAlg_var (j) : turnAlg (var j) = ![-1, i, 1] j • var j := (congrArg (Cubic.res _) (aeval_X ..)).trans (map_smul ..)

def turn : Map E E where
  ring := turnAlg
  deg := .id _
  map_mem := by
    rintro g _ ⟨f, m, rfl⟩
    exact ⟨_, (space Qbar (Fin 3)).aeval_mem (.id _) (fun j => Submodule.smul_mem _ (![-1, i, 1] j) (isWeightedHomogeneous_X _ _ j)) m, rfl⟩
  irr_le := le_trans (Ideal.map_le_iff_le_comap.2 <| Cubic.irr_le.2 fun j => by
    have : turnAlg (var j) ∈ E.irr.map (turnAlg : E.A →+* E.A) := Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Cubic.irr_le.1 le_rfl j))
    have n : i ≠ 0 := fun h => by simpa [h] using i_sq
    rw [turnAlg_var] at this
    exact (Submodule.smul_mem_iff (Submodule.restrictScalars Qbar (E.irr.map (turnAlg : E.A →+* E.A))) (by fin_cases j <;> simp [n])).1 this) Ideal.le_radical

instance : turn.Linear := ⟨turnAlg.commutes⟩

@[simp] theorem turn_deg (g) : turn.deg g = g := rfl
@[simp] theorem turn_var (j) : turn.ring (var j) = ![-1, i, 1] j • var j := turnAlg_var j

end Arakelov.Curve
