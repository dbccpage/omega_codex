import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.Monomials
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

theorem pow_indep {α : Type} (X : α → ℂ) (hX : (Set.range X).Infinite) :
    LinearIndependent ℂ (fun k : ℕ => fun a => X a ^ k) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  let p : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (g j) * Polynomial.X ^ j
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hX.mono ?_
    rintro _ ⟨a, rfl⟩
    have h1 := congrFun hg a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    show p.IsRoot (X a)
    simp only [p, Polynomial.IsRoot, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact h1
  have h2 := congrArg (fun q => Polynomial.coeff q i) hp
  simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h2
  rw [Finset.sum_ite_eq s i g, if_pos hi] at h2
  exact h2

section gs
variable {n : ℕ} {sp : Prop} (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] (ζ : ℂ)

def TT : C(grp n sp, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ

def LL (e : ℕ) : Submodule ℂ (Lp ℂ 2 μ) := (Submodule.span ℂ (BoundedDegreeMonomials n sp ζ e)).map (TT μ).toLinearMap

theorem degreeSubspace_eq_span_monomials (e : ℕ) : LL μ ζ e = Submodule.span ℂ (TT μ '' BoundedDegreeMonomials n sp ζ e) := by
  rw [LL, Submodule.map_span]; rfl

instance LocalPolynomials_finiteDimensional (e : ℕ) : FiniteDimensional ℂ (LL μ ζ e) := by
  rw [degreeSubspace_eq_span_monomials]; exact FiniteDimensional.span_of_finite ℂ ((finite_Smon n sp ζ e).image _)

instance instHasOrthogonalProjectionLL (e : ℕ) : (LL μ ζ e).HasOrthogonalProjection := by
  haveI : CompleteSpace (LL μ ζ e) := FiniteDimensional.complete ℂ _
  infer_instance

theorem LL_le_of_le {e e' : ℕ} (h : e ≤ e') : LL μ ζ e ≤ LL μ ζ e' :=
  Submodule.map_mono (Submodule.span_mono (Smon_subset_of_le n sp ζ h))

def WW (e : ℕ) : Submodule ℂ (Lp ℂ 2 μ) := (LL μ ζ e)ᗮ ⊓ LL μ ζ (e + 1)

instance WW_fd (e : ℕ) : FiniteDimensional ℂ (WW μ ζ e) :=
  Submodule.finiteDimensional_of_le (inf_le_right : WW μ ζ e ≤ LL μ ζ (e + 1))

def kk (e : ℕ) : ℕ := Module.finrank ℂ (WW μ ζ e)

def bb (e : ℕ) : OrthonormalBasis (Fin (kk μ ζ e)) ℂ (WW μ ζ e) := stdOrthonormalBasis ℂ (WW μ ζ e)

abbrev GradedBasisIndex : Type := Σ e : ℕ, Fin (kk μ ζ e)

def vec (x : GradedBasisIndex μ ζ) : Lp ℂ 2 μ := (bb μ ζ x.1 x.2 : Lp ℂ 2 μ)

theorem vec_mem (x : GradedBasisIndex μ ζ) : vec μ ζ x ∈ LL μ ζ (x.1 + 1) ∧ vec μ ζ x ∈ (LL μ ζ x.1)ᗮ :=
  ⟨(bb μ ζ x.1 x.2).2.2, (bb μ ζ x.1 x.2).2.1⟩

theorem rep_ex (x : GradedBasisIndex μ ζ) : ∃ f ∈ Submodule.span ℂ (BoundedDegreeMonomials n sp ζ (x.1 + 1)), TT μ f = vec μ ζ x := by
  have := (vec_mem μ ζ x).1
  rw [LL, Submodule.mem_map] at this
  obtain ⟨f, hf, h⟩ := this
  exact ⟨f, hf, h⟩

def rep (x : GradedBasisIndex μ ζ) : C(grp n sp, ℂ) := (rep_ex μ ζ x).choose

theorem rep_spec (x : GradedBasisIndex μ ζ) : rep μ ζ x ∈ Submodule.span ℂ (BoundedDegreeMonomials n sp ζ (x.1 + 1)) ∧ TT μ (rep μ ζ x) = vec μ ζ x :=
  (rep_ex μ ζ x).choose_spec

theorem inner_TT (f g : C(grp n sp, ℂ)) : inner ℂ (TT μ f) (TT μ g) = ∫ x, g x * conj (f x) ∂μ :=
  ContinuousMap.inner_toLp μ f g

theorem inner_one : inner ℂ (TT μ 1) (TT μ 1) = (1 : ℂ) := by
  rw [inner_TT]; simp

theorem one_mem_degreeSubspace (e : ℕ) : TT μ 1 ∈ LL μ ζ e := by
  rw [degreeSubspace_eq_span_monomials]
  exact Submodule.subset_span ⟨1, Smon_subset_of_le n sp ζ (Nat.zero_le e) (one_mem n sp ζ), rfl⟩

theorem inner_one_vec (x : GradedBasisIndex μ ζ) : inner ℂ (TT μ 1) (vec μ ζ x) = 0 :=
  Submodule.inner_right_of_mem_orthogonal (one_mem_degreeSubspace μ ζ x.1) (vec_mem μ ζ x).2

theorem inner_vec_one (x : GradedBasisIndex μ ζ) : inner ℂ (vec μ ζ x) (TT μ 1) = 0 :=
  Submodule.inner_left_of_mem_orthogonal (one_mem_degreeSubspace μ ζ x.1) (vec_mem μ ζ x).2

theorem inner_vec (x y : GradedBasisIndex μ ζ) : inner ℂ (vec μ ζ x) (vec μ ζ y) = if x = y then 1 else 0 := by
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · rw [if_neg (fun hxy => by rw [hxy] at h; exact lt_irrefl _ h)]
    exact Submodule.inner_right_of_mem_orthogonal (LL_le_of_le μ ζ (by omega : x.1 + 1 ≤ y.1) (vec_mem μ ζ x).1)
      (vec_mem μ ζ y).2
  · obtain ⟨e, i⟩ := x
    obtain ⟨e', i'⟩ := y
    simp only at h
    subst h
    have := orthonormal_iff_ite.1 (bb μ ζ e).orthonormal i i'
    rw [Submodule.coe_inner] at this
    simp only [vec]
    rw [this]
    congr 1
    apply propext
    constructor
    · rintro rfl; rfl
    · intro hh; exact eq_of_heq (Sigma.mk.inj_iff.1 hh).2
  · rw [if_neg (fun hxy => by rw [hxy] at h; exact lt_irrefl _ h)]
    exact Submodule.inner_left_of_mem_orthogonal (LL_le_of_le μ ζ (by omega : y.1 + 1 ≤ x.1) (vec_mem μ ζ y).1)
      (vec_mem μ ζ x).2

theorem orthogonalDegreePiece_le_span (e : ℕ) : WW μ ζ e ≤ Submodule.span ℂ (vec μ ζ '' {x | x.1 = e}) := by
  intro w hw
  have hrep := (bb μ ζ e).sum_repr (⟨w, hw⟩ : WW μ ζ e)
  have : w = ∑ i, (bb μ ζ e).repr ⟨w, hw⟩ i • vec μ ζ ⟨e, i⟩ := by
    have h2 := congrArg (fun v : WW μ ζ e => (v : Lp ℂ 2 μ)) hrep
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, i⟩, rfl, rfl⟩)

theorem cover (e : ℕ) : LL μ ζ e ≤ Submodule.span ℂ ({TT μ 1} ∪ vec μ ζ '' {x | x.1 + 1 ≤ e}) := by
  induction e with
  | zero =>
    rw [degreeSubspace_eq_span_monomials]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, hf, rfl⟩
    left; rw [Smon_zero_subset_singleton_one n sp ζ hf]; rfl
  | succ e ih =>
    rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (LL_le_of_le μ ζ (Nat.le_succ e))]
    refine sup_le (le_trans ih (Submodule.span_mono ?_)) (le_trans (orthogonalDegreePiece_le_span μ ζ e) (Submodule.span_mono ?_))
    · rintro v (hv | ⟨x, hx, rfl⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨x, le_trans hx (Nat.le_succ _), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x.1 = e := hx
      exact Or.inr ⟨x, by show x.1 + 1 ≤ e + 1; omega, rfl⟩

end gs
end ArtinGaloisProofs.a12_l7n_triv7
