import Mathlib
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.ExteriorTwistOverAlgebra
variable {E A : Type} [Field E] [CommRing A] [Algebra E A] {m : ℕ} (b : Module.Basis (Fin m) E A)

def RestrictScalarsMatrix₂ {κ : Type} (X : Matrix κ κ A) : Matrix (κ × Fin m) (κ × Fin m) E :=
  fun x y => Algebra.leftMulMatrix b (X x.1 y.1) x.2 y.2

def β {n : ℕ} (t : Fin n × Fin m) : Fin n → A := Pi.single t.1 (b t.2)

abbrev SubsetsOfCard₂ (n i : ℕ) := Set.powersetCard (Fin n) i

def eb (n i : ℕ) : Module.Basis (SubsetsOfCard₂ n i) A (⋀[A]^i (Fin n → A)) := (Pi.basisFun A (Fin n)).exteriorPower i

def co {n i : ℕ} (y : ⋀[A]^i (Fin n → A)) : SubsetsOfCard₂ n i × Fin m → E := fun x => b.repr ((eb n i).repr y x.1) x.2

def exteriorQuotientMatrix (n i : ℕ) : Matrix (SubsetsOfCard₂ n i × Fin m) (Fin i → Fin n × Fin m) E :=
  fun x t => co b (exteriorPower.ιMulti A i fun k => β b (t k)) x

def KroneckerPower₂ {ι : Type} (i : ℕ) (X : Matrix ι ι E) : Matrix (Fin i → ι) (Fin i → ι) E := fun t u => ∏ k, X (t k) (u k)

def exM {n : ℕ} (i : ℕ) (M : Matrix (Fin n) (Fin n) A) : Matrix (SubsetsOfCard₂ n i) (SubsetsOfCard₂ n i) A :=
  fun I J => (M.submatrix (Set.powersetCard.ofFinEmbEquiv.symm I) (Set.powersetCard.ofFinEmbEquiv.symm J)).det

theorem sum_repr_mul (x : A) (c : Fin m) :
    ∑ a, Algebra.leftMulMatrix b x a c • b a = x * b c := by
  simp only [Algebra.leftMulMatrix_eq_repr_mul]
  exact b.sum_repr (x * b c)

theorem sumβ {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (u : Fin n × Fin m) :
    ∑ s, algebraMap E A (RestrictScalarsMatrix₂ b M s u) • β b s = M *ᵥ β b u := by
  funext j
  simp [β, RestrictScalarsMatrix₂, Pi.single_apply, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, sum_repr_mul]

theorem sum_repr_smul_eq {n : ℕ} (v : Fin n → A) :
    ∑ s, algebraMap E A (b.repr (v s.1) s.2) • β b s = v := by
  funext j
  simp [β, Pi.single_apply, Fintype.sum_prod_type, Finset.sum_apply]

theorem co_sum {n i : ℕ} {ι : Type} [Fintype ι] (P : ι → E) (z : ι → ⋀[A]^i (Fin n → A)) (x : SubsetsOfCard₂ n i × Fin m) :
    co b (∑ r, algebraMap E A (P r) • z r) x = ∑ r, P r * co b (z r) x := by
  simp only [co, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    ← Algebra.smul_def]

theorem mat_ext {n : ℕ} (i : ℕ) (M : Matrix (Fin n) (Fin n) A) (I J : SubsetsOfCard₂ n i) :
    (eb n i).repr (exteriorPower.map i (Matrix.mulVecLin M) (eb n i J)) I = exM i M I J := by
  simp only [eb, exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, exM]
  rw [← det_transpose]
  congr 1
  ext k j
  simp

theorem co_map {n : ℕ} (i : ℕ) (M : Matrix (Fin n) (Fin n) A) (y : ⋀[A]^i (Fin n → A)) (x : SubsetsOfCard₂ n i × Fin m) :
    co b (exteriorPower.map i (Matrix.mulVecLin M) y) x = ∑ z, RestrictScalarsMatrix₂ b (exM i M) x z * co b y z := by
  simp only [co]
  rw [← LinearMap.toMatrix_mulVec_repr (eb n i) (eb n i)]
  simp only [mulVec, dotProduct, LinearMap.toMatrix_apply, mat_ext, map_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply, Fintype.sum_prod_type, RestrictScalarsMatrix₂]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Algebra.leftMulMatrix_mulVec_repr]
  rfl

theorem expand {n : ℕ} (i : ℕ) (C : Fin i → Fin n × Fin m → E) :
    exteriorPower.ιMulti A i (fun k => ∑ s, algebraMap E A (C k s) • β b s) =
      ∑ r : Fin i → Fin n × Fin m, algebraMap E A (∏ k, C k (r k)) •
        exteriorPower.ιMulti A i (fun k => β b (r k)) := by
  have := (exteriorPower.ιMulti A i).toMultilinearMap.map_sum (fun k s => algebraMap E A (C k s) • β b s)
  simp only [AlternatingMap.coe_multilinearMap] at this
  rw [this]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_prod]
  exact (exteriorPower.ιMulti A i).toMultilinearMap.map_smul_univ _ _

theorem core {n : ℕ} (i : ℕ) (M : Matrix (Fin n) (Fin n) A) :
    exteriorQuotientMatrix b n i * KroneckerPower₂ i (RestrictScalarsMatrix₂ b M) = RestrictScalarsMatrix₂ b (exM i M) * exteriorQuotientMatrix b n i := by
  refine Matrix.ext fun x u => ?_
  rw [mul_apply, mul_apply]
  simp only [exteriorQuotientMatrix, KroneckerPower₂]
  rw [← co_map, exteriorPower.map_apply_ιMulti]
  change _ = co b (exteriorPower.ιMulti A i fun k => M *ᵥ β b (u k)) x
  simp only [← sumβ b M]
  rw [expand, co_sum]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

theorem co_single {n i : ℕ} (I : SubsetsOfCard₂ n i) (c : Fin m) : co b (b c • eb n i I) = Pi.single (I, c) 1 := by
  funext x
  obtain ⟨J, d⟩ := x
  simp only [co, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases h : I = J
  · subst h
    by_cases h' : c = d
    · subst h'; simp
    · simp [Prod.ext_iff, Ne.symm h']
  · simp [h, Prod.ext_iff, Ne.symm h]

theorem surj {n : ℕ} (i : ℕ) (hi : 0 < i) :
    ∃ s : Matrix (Fin i → Fin n × Fin m) (SubsetsOfCard₂ n i × Fin m) E, exteriorQuotientMatrix b n i * s = 1 := by
  classical
  let R := LinearMap.range (Matrix.toLin' (exteriorQuotientMatrix b n i))
  have col : ∀ t, (fun x => exteriorQuotientMatrix b n i x t) ∈ R := fun t =>
    ⟨Pi.single t 1, by funext x; simp [Matrix.toLin'_apply]⟩
  have all : ∀ v : Fin i → Fin n → A, co b (exteriorPower.ιMulti A i v) ∈ R := by
    intro v
    have hv : v = fun k => ∑ s, algebraMap E A (b.repr (v k s.1) s.2) • β b s := funext fun k => (sum_repr_smul_eq b (v k)).symm
    rw [hv, expand b i]
    have : co b (∑ r : Fin i → Fin n × Fin m, algebraMap E A (∏ k, b.repr (v k (r k).1) (r k).2) •
        exteriorPower.ιMulti A i (fun k => β b (r k))) =
        ∑ r : Fin i → Fin n × Fin m, (∏ k, b.repr (v k (r k).1) (r k).2) • fun x => exteriorQuotientMatrix b n i x r := by
      funext x
      rw [co_sum]
      simp [exteriorQuotientMatrix]
    rw [this]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (col r)
  have sing : ∀ x, (Pi.single x 1 : SubsetsOfCard₂ n i × Fin m → E) ∈ R := by
    rintro ⟨I, c⟩
    rw [← co_single b I c]
    let k0 : Fin i := ⟨0, hi⟩
    let w : Fin i → Fin n → A := fun k => Pi.basisFun A (Fin n) (Set.powersetCard.ofFinEmbEquiv.symm I k)
    have : b c • eb n i I = exteriorPower.ιMulti A i (Function.update w k0 (b c • w k0)) := by
      rw [AlternatingMap.map_update_smul, Function.update_eq_self]
      simp only [eb, exteriorPower.basis_apply, exteriorPower.ιMulti_family, w]
      rfl
    rw [this]
    exact all _
  have hs : Function.Surjective (Matrix.toLin' (exteriorQuotientMatrix b n i)) := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro f -
    rw [pi_eq_sum_univ f]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (by
      convert sing x using 1; funext j; simp [Pi.single_apply, eq_comm])
  obtain ⟨g, hg⟩ := (Matrix.toLin' (exteriorQuotientMatrix b n i)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this

end ArtinGaloisProofs.ExteriorTwistOverAlgebra
