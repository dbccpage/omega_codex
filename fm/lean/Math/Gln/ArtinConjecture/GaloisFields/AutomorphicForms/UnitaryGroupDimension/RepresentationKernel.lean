import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.RightTranslation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical Matrix
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent
open UnitaryBaseChange.InertHeckeOperators (IsLocalProductDecomposition)

section abs
variable {G : Type} [Group G]

theorem schur_of_finiteDimensional (σ : Rp G) [FiniteDimensional ℂ σ.Y] (hi : SymplecticTransfer.Irred σ.π) : IsSchurIrreducible σ := by
  refine ⟨hi, fun T hT => ?_⟩
  have := hi.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  let W : Submodule ℂ σ.Y := LinearMap.ker (T - c • 1)
  have hW : W = ⊤ := by
    refine (hi.2 W fun g x hx => ?_).resolve_left fun e => hy.2 ?_
    · show (T - c • 1) (σ.π g x) = 0
      have : (T - c • 1) x = 0 := hx
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at this ⊢
      rw [hT, sub_eq_zero.1 this, map_smul, sub_self]
    · have : y ∈ W := by
        show (T - c • 1) y = 0
        simp [hy.apply_eq_smul]
      rw [e] at this
      exact (Submodule.mem_bot ℂ).1 this
  refine ⟨c, fun x => ?_⟩
  have : x ∈ W := hW ▸ trivial
  have e : (T - c • 1) x = 0 := this
  simpa [sub_eq_zero] using e

theorem irred_matrixRepOnFin {d : ℕ} (r : G →* WeilDeligneTheory.Mat d ℂ) (hi : WeilDeligneTheory.Irred r) : SymplecticTransfer.Irred (UnitaryBaseChange.matrixRepOnFin r).π := by
  have : Nonempty (Fin d) := ⟨⟨0, hi.1⟩⟩
  have : Nontrivial (UnitaryBaseChange.matrixRepOnFin r).Y := by unfold UnitaryBaseChange.matrixRepOnFin; infer_instance
  exact ⟨inferInstance, fun W hW => hi.2 W hW⟩

instance fd_matrixRepOnFin {d : ℕ} (r : G →* WeilDeligneTheory.Mat d ℂ) : FiniteDimensional ℂ (UnitaryBaseChange.matrixRepOnFin r).Y := by
  unfold UnitaryBaseChange.matrixRepOnFin; infer_instance

def kerS {d : ℕ} (r : G →* WeilDeligneTheory.Mat d ℂ) : Subgroup G where
  carrier := {g | r g = 1}
  one_mem' := map_one r
  mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, map_mul] at *; rw [ha, hb, one_mul]
  inv_mem' := fun {a} ha => by
    have : r a⁻¹ * r a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rwa [ha, mul_one] at this

def vectorStabilizer₃ (σ : Rp G) (y : σ.Y) : Subgroup G where
  carrier := {g | σ.π g y = y}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *; rw [hb, ha]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end abs

section glob
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (AutomorphyLiftingStatement.Pl k)} {F : Frame N B C S}

variable (F) in
def MaximalOrderUnits₂ (w : AutomorphyLiftingStatement.Pl k) : Subgroup (LocalAlgebraAt B w)ˣ where
  carrier := {x | (x : LocalAlgebraAt B w) ∈ F.O w ∧ ((x⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w}
  one_mem' := ⟨by simpa using (F.O w).one_mem, by simpa using (F.O w).one_mem⟩
  mul_mem' := fun {a b} ha hb => ⟨by simpa using (F.O w).mul_mem ha.1 hb.1, by
    simpa [mul_inv_rev] using (F.O w).mul_mem hb.2 ha.2⟩
  inv_mem' := fun {a} ha => ⟨ha.2, by simpa using ha.1⟩

theorem mem_level_iff_of_split {w : AutomorphyLiftingStatement.Pl k} (hw : w ∉ S) (T₁ : Finset (AutomorphyLiftingStatement.Pl k)) (Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ)
    (hT : w ∉ T₁) (s : AutomorphicComparison.GLv (Fin N) w) : s ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ↔
      (((eψ F hw s : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w ∧ (((eψ F hw s)⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w) ∧
        (w ∈ T₁ → eψ F hw s ∈ Q w) :=
  (mem_integralGL_iff_mem_order hw s).trans ⟨fun h => ⟨h, fun h' => (hT h').elim⟩, fun h => h.1⟩

theorem mem_level_iff_integral_at_place {w : AutomorphyLiftingStatement.Pl k} (hw : w ∉ S) (T₁ : Finset (AutomorphyLiftingStatement.Pl k)) (Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ)
    (Jv : Subgroup (AutomorphicComparison.GLv (Fin N) w)) (hJ : Jv ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (hT : w ∈ T₁)
    (hQ : Q w = Jv.comap (eψ F hw).symm.toMonoidHom) (s : AutomorphicComparison.GLv (Fin N) w) : s ∈ Jv ↔
      (((eψ F hw s : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w ∧ (((eψ F hw s)⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w) ∧
        (w ∈ T₁ → eψ F hw s ∈ Q w) := by
  refine ⟨fun h => ⟨(mem_integralGL_iff_mem_order hw s).1 (hJ h), fun _ => ?_⟩, fun h => ?_⟩
  · rw [hQ]; simpa using h
  · have := h.2 hT
    rw [hQ] at this
    simpa using this

def Ldv (H : FrameFacts F) {w : AutomorphyLiftingStatement.Pl k} (hc : AutomorphyLiftingStatement.conjPlace k w ≠ w) (T₁ : Finset (AutomorphyLiftingStatement.Pl k))
    (Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ) (hcT : AutomorphyLiftingStatement.conjPlace k w ∉ T₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)) (hinv : ∀ g, ∀ f ∈ π, act UnitaryBaseChange.t1 g f ∈ π) {d : ℕ}
    (r : (LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ) (ri : WeilDeligneTheory.Irred r) (j : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)) (j0 : j ≠ 0)
    (jπ : ∀ y, j y ∈ π) (jh : ∀ g ∈ LocalUnitarySubgroup₂ B C w, ∀ y, j (r (prG C w g) *ᵥ y) = act UnitaryBaseChange.t1 g (j y))
    (hT : w ∈ T₁) (hQ : Q w = MaximalOrderUnits₂ F w ⊓ kerS r) : LocalComponentDatum (RightTranslationRepresentation₃ π hinv) (Jof F T₁ Q) where
  Γ := (LocalAlgebraAt B w)ˣ
  σ := UnitaryBaseChange.matrixRepOnFin r
  i := (io H w hc).comp (MulEquiv.refl (LocalAlgebraAt B w)ˣ).toMonoidHom
  p := (MulEquiv.refl (LocalAlgebraAt B w)ˣ).symm.toMonoidHom.comp (prG C w)
  Jv := MaximalOrderUnits₂ F w ⊓ kerS r
  placeCondition₂ := plc_of_split_place H hc (MulEquiv.refl _) T₁ Q hcT _ fun s => by
    refine ⟨fun h => ⟨h.1, fun _ => hQ ▸ h⟩, fun h => ?_⟩
    have := h.2 hT
    rw [hQ] at this
    exact this
  sch := schur_of_finiteDimensional _ (irred_matrixRepOnFin r ri)
  fd := inferInstance
  j := j.codRestrict π jπ
  hj := fun a y => Subtype.ext (by
    have mem : io H w hc a ∈ LocalUnitarySubgroup₂ B C w := (placeInclusion_spec H w hc).1 ▸ ⟨_, rfl⟩
    have := jh _ mem y
    rw [(placeInclusion_spec H w hc).2.1] at this
    exact this)
  j0 := fun e => j0 (LinearMap.ext fun y => by
    have := congrArg Subtype.val (LinearMap.congr_fun e y)
    exact this)

theorem finrank_fixed_maximalOrderUnits_inf_ker {w : AutomorphyLiftingStatement.Pl k} {d : ℕ} (r : (LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ) :
    Module.finrank ℂ (UnitaryBaseChange.fx (UnitaryBaseChange.matrixRepOnFin r) (MaximalOrderUnits₂ F w ⊓ kerS r)) = d := by
  have : UnitaryBaseChange.fx (UnitaryBaseChange.matrixRepOnFin r) (MaximalOrderUnits₂ F w ⊓ kerS r) = ⊤ := eq_top_iff.2 fun y _ => mem_fx_iff₂.2 fun g hg => by
    have : r g = 1 := hg.2
    have e : ∀ z : Fin d → ℂ, r g *ᵥ z = z := fun z => by rw [this, Matrix.one_mulVec]
    exact e y
  rw [this, finrank_top]
  unfold UnitaryBaseChange.matrixRepOnFin
  simp

end glob
end ArtinGaloisProofs.UnitaryFormDimension
