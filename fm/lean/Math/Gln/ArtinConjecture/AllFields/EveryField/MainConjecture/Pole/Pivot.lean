import Mathlib
namespace ArtinAllFields.EF.MC.CohomologyPosition
open Matrix Submodule
variable {X Y σ R S A : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [CommRing S] [CommRing A]

structure IsPivotMinor (Q : Matrix X Y A) (a : σ → X) (m : σ → Y) : Prop where
  unit : IsUnit (Q.submatrix a m).det
  rows : ∃ B : Matrix X σ A, B * Q.submatrix a id = Q

theorem IsPivotMinor.transfer {Q : Matrix X Y R} {a : σ → X} {m : σ → Y} {g : R →+* A} (h : IsPivotMinor (Q.map g) a m) (i : Function.Injective g) (φ : R →+* S)
    (u : IsUnit (φ (Q.submatrix a m).det)) : IsPivotMinor (Q.map φ) a m := by
  obtain ⟨B, e⟩ := h.rows
  have e' : B * (Q.submatrix a m).map g = (Q.submatrix id m).map g := congrArg (·.submatrix id m) e
  have k : Q.submatrix id m * (Q.submatrix a m).adjugate * Q.submatrix a id = (Q.submatrix a m).det • Q := Matrix.map_injective i <| by
    simp only [Matrix.map_mul]
    rw [← e', Matrix.mul_assoc B, ← Matrix.map_mul, mul_adjugate, Matrix.mul_assoc, ← Matrix.map_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.map_smulₛₗ _ g _ (_root_.map_mul g _), Matrix.map_smulₛₗ _ g _ (_root_.map_mul g _), Matrix.mul_smul]
    exact congrArg _ e
  obtain ⟨v, hv⟩ := u.exists_left_inv
  refine ⟨by rwa [φ.map_det] at u, v • (Q.submatrix id m * (Q.submatrix a m).adjugate).map φ, ?_⟩
  rw [Matrix.smul_mul, submatrix_map, ← Matrix.map_mul, k]; ext; simp [← mul_assoc, hv]

theorem span_of_det {w : X → σ → A} {m : σ → X} (h : IsUnit (of fun i k => w (m k) i).det) : span A (.range w) = ⊤ := eq_top_iff'.2 fun v => by
  obtain ⟨s, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h) v
  rw [← vecMul_transpose, vecMul_eq_sum]
  exact sum_mem fun k _ => smul_mem _ _ (subset_span ⟨m k, rfl⟩)

variable [IsLocalRing A]

theorem exists_minor {w : X → σ → A} (h : span A (.range w) = ⊤) : ∃ m : σ → X, IsUnit (of fun i k => w (m k) i).det := by
  obtain ⟨κ, a, b, e⟩ := Module.exists_basis_of_span_of_flat w h
  have q := b.indexEquiv (Pi.basisFun A σ)
  refine ⟨a ∘ q.symm, ?_⟩
  convert (Pi.basisFun A σ).isUnit_det (b.reindex q) using 1
  rw [Module.Basis.det_apply]; congr 1; ext; simp [Module.Basis.toMatrix_apply, e]

theorem exists_piv_of_mem_span_rows [Fintype Y] [DecidableEq Y] (Q : Matrix X Y A) (E : Matrix Y Y A) (h : ∀ x, Q x ᵥ* E = Q x) (k : ∀ y, E y ∈ span A (.range Q.row)) :
    ∃ n, ∀ (σ : Type) [Fintype σ] [DecidableEq σ], Fintype.card σ = n → ∃ (a : σ → X) (m : _), IsPivotMinor Q a m := by
  let W := span A (.range Q.row)
  let ρ : (Y → A) →ₗ[A] W := E.vecMulLinear.codRestrict W fun v => by
    rw [vecMulLinear_apply]; simp only [vecMul_eq_sum]; exact sum_mem fun y _ => smul_mem _ _ (k y)
  have r (w : W) : ρ w = w := Subtype.ext (LinearMap.eqOn_span (f := E.vecMulLinear) (g := .id) (Set.forall_mem_range.2 h) w.2)
  have := Module.Projective.of_split W.subtype ρ (LinearMap.ext r)
  have := Module.Finite.of_surjective ρ fun w => ⟨w, r w⟩
  have := Module.finitePresentation_of_projective A W
  obtain ⟨κ, a, b, e⟩ := Module.exists_basis_of_span_of_flat (R := A) (fun x => (⟨Q x, subset_span ⟨x, rfl⟩⟩ : W))
    ((span_range_subtype_eq_top_iff _ _).2 rfl)
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite κ
  refine ⟨Fintype.card κ, fun σ _ _ c => ?_⟩
  obtain ⟨a, b, e⟩ : ∃ (a : σ → X) (b : Module.Basis σ A W), ∀ i, (b i).1 = Q (a i) :=
    ⟨a ∘ Fintype.equivOfCardEq c, b.reindex (Fintype.equivOfCardEq c).symm, by simp [e]⟩
  have s : Function.Surjective (Q.submatrix a id).mulVec := mulVec_surjective_iff_exists_right_inverse.2
    ⟨(b.equivFun.toLinearMap ∘ₗ ρ).toMatrix'ᵀ, Matrix.ext fun i k => show (Q (a i) ᵥ* _) k = _ by
      rw [vecMul_transpose, LinearMap.toMatrix'_mulVec, ← e]; simp [r, Finsupp.single_apply, Matrix.one_apply]⟩
  obtain ⟨m, u⟩ := exists_minor ((range_mulVecLin _).symm.trans (LinearMap.range_eq_top.2 s))
  refine ⟨a, m, u, of fun x => b.repr ⟨Q x, subset_span ⟨x, rfl⟩⟩, Matrix.ext fun x y => ?_⟩
  simpa [-Module.Basis.sum_repr, e, Matrix.mul_apply] using congrArg (·.1 y) (b.sum_repr ⟨Q x, subset_span ⟨x, rfl⟩⟩)

end ArtinAllFields.EF.MC.CohomologyPosition
