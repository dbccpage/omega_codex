import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.CommutatorSquare
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingRightComposition

open Module Polynomial

variable {l : ℕ} [Fact l.Prime] {E V : Type} [AddCommGroup E] [AddCommGroup V]
  [Module ℚ_[l] E] [Module ℚ_[l] V]

noncomputable def RightComp₂ (g : Module.End ℚ_[l] V) : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E) where
  toFun j := j ∘ₗ g
  map_add' _ _ := LinearMap.add_comp _ _ _
  map_smul' _ _ := LinearMap.smul_comp _ _ _

theorem Rc_apply (g : Module.End ℚ_[l] V) (j : V →ₗ[ℚ_[l]] E) : RightComp₂ g j = j ∘ₗ g := rfl

variable {K0 : Type} [Field K0] [Algebra K0 ℚ_[l]]

noncomputable def ρ (a : Module.End ℚ_[l] V) : K0[X] →+* Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E) where
  toFun r := RightComp₂ (aeval a (r.map (algebraMap K0 ℚ_[l])))
  map_one' := by
    refine LinearMap.ext fun j => ?_
    simp [Rc_apply, Module.End.one_eq_id]
  map_mul' r s := by
    refine LinearMap.ext fun j => LinearMap.ext fun x => ?_
    show j ((aeval a ((r * s).map (algebraMap K0 ℚ_[l]))) x) =
      j ((aeval a (s.map (algebraMap K0 ℚ_[l]))) ((aeval a (r.map (algebraMap K0 ℚ_[l]))) x))
    rw [Polynomial.map_mul, mul_comm, map_mul, Module.End.mul_apply]
  map_zero' := by
    refine LinearMap.ext fun j => ?_
    simp [Rc_apply]
  map_add' r s := by
    refine LinearMap.ext fun j => ?_
    simp [Rc_apply, LinearMap.comp_add]

theorem ρ_apply (a : Module.End ℚ_[l] V) (r : K0[X]) (j : V →ₗ[ℚ_[l]] E) :
    ρ a r j = j ∘ₗ aeval a (r.map (algebraMap K0 ℚ_[l])) := rfl

theorem map_map_int (p : ℤ[X]) :
    (p.map (Int.castRingHom K0)).map (algebraMap K0 ℚ_[l]) = p.map (algebraMap ℤ ℚ_[l]) := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

noncomputable def κ (p : ℤ[X]) (a : Module.End ℚ_[l] V) (hp : aeval a p = 0) :
    AdjoinRoot (p.map (Int.castRingHom K0)) →+* Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E) :=
  Ideal.Quotient.lift _ (ρ a) (fun r hr => by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    have h0 : ρ (E := E) a (p.map (Int.castRingHom K0)) = 0 := by
      refine LinearMap.ext fun j => ?_
      rw [ρ_apply, map_map_int, aeval_map_algebraMap, hp]
      simp
    rw [map_mul, h0, mul_zero])

theorem κ_mk (p : ℤ[X]) (a : Module.End ℚ_[l] V) (hp : aeval a p = 0) (r : K0[X])
    (j : V →ₗ[ℚ_[l]] E) :
    κ p a hp (AdjoinRoot.mk _ r) j = j ∘ₗ aeval a (r.map (algebraMap K0 ℚ_[l])) := rfl

theorem κ_alg (p : ℤ[X]) (a : Module.End ℚ_[l] V) (hp : aeval a p = 0) (c : K0)
    (j : V →ₗ[ℚ_[l]] E) :
    κ p a hp (algebraMap K0 (AdjoinRoot (p.map (Int.castRingHom K0))) c) j = algebraMap K0 ℚ_[l] c • j := by
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, κ_mk]
  refine LinearMap.ext fun x => ?_
  simp [Algebra.algebraMap_eq_smul_one]

theorem comp_aeval_mem (a : Module.End ℚ_[l] V) (S : AddSubgroup (V →ₗ[ℚ_[l]] E))
    (hSa : ∀ x ∈ S, x ∘ₗ a ∈ S) (hSc : ∀ (c : K0) x, x ∈ S → algebraMap K0 ℚ_[l] c • x ∈ S)
    (r : K0[X]) : ∀ x ∈ S, x ∘ₗ aeval a (r.map (algebraMap K0 ℚ_[l])) ∈ S := by
  induction r using Polynomial.induction_on with
  | C c =>
    intro x hx
    have e : x ∘ₗ aeval a ((C c).map (algebraMap K0 ℚ_[l])) = algebraMap K0 ℚ_[l] c • x := by
      rw [Polynomial.map_C, aeval_C]
      refine LinearMap.ext fun v => ?_
      simp [Algebra.algebraMap_eq_smul_one]
    rw [e]; exact hSc c x hx
  | add f g hf hg =>
    intro x hx
    rw [Polynomial.map_add, map_add, LinearMap.comp_add]
    exact S.add_mem (hf x hx) (hg x hx)
  | monomial k c ih =>
    intro x hx
    have e : aeval a ((C c * X ^ (k + 1)).map (algebraMap K0 ℚ_[l])) =
        aeval a ((C c * X ^ k).map (algebraMap K0 ℚ_[l])) * a := by
      simp [pow_succ, mul_assoc]
    rw [e, Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
    exact hSa _ (ih x hx)

theorem sa_span {L : AddSubgroup (V →ₗ[ℚ_[l]] E)} {x : V →ₗ[ℚ_[l]] E} (h : IsInSaturation L x) :
    x ∈ Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E)) := by
  obtain ⟨N, hN, hx⟩ := h
  have hN' : (N : ℚ_[l]) ≠ 0 := by exact_mod_cast hN
  have e : x = ((N : ℚ_[l])⁻¹) • (N • x) := by
    rw [← Int.cast_smul_eq_zsmul ℚ_[l], smul_smul, inv_mul_cancel₀ hN', one_smul]
  rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

theorem κ_comp (p : ℤ[X]) (a : Module.End ℚ_[l] V) (hp : aeval a p = 0) (η : Module.End ℚ_[l] V)
    (hη : η * a = a * η) (c : AdjoinRoot (p.map (Int.castRingHom K0))) (x : V →ₗ[ℚ_[l]] E) :
    (κ p a hp c x) ∘ₗ η = κ p a hp c (x ∘ₗ η) := by
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective c
  rw [κ_mk, κ_mk]
  have h := AnticommutingCommutant.comm_aeval a η hη (r.map (algebraMap K0 ℚ_[l]))
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply]
  rw [show (aeval a (r.map (algebraMap K0 ℚ_[l]))) (η v) = η ((aeval a (r.map (algebraMap K0 ℚ_[l]))) v)
    from (congrArg (fun φ : Module.End ℚ_[l] V => φ v) h).symm]

theorem κ_left (p : ℤ[X]) (a : Module.End ℚ_[l] V) (hp : aeval a p = 0) (g : Module.End ℚ_[l] E)
    (c : AdjoinRoot (p.map (Int.castRingHom K0))) (x : V →ₗ[ℚ_[l]] E) :
    g ∘ₗ (κ p a hp c x) = κ p a hp c (g ∘ₗ x) := by
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective c
  rw [κ_mk, κ_mk]
  rfl

end AnticommutingRightComposition
end PadicSections.G.LocalCurveModels
