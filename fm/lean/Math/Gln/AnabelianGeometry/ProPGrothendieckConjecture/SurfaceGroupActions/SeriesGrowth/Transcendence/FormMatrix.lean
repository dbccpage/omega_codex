import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open Matrix
theorem exists_generalized_inverse {K m n : Type} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n K) :
    ∃ G : Matrix n m K, A * G * A = A := by
  set f := Matrix.toLin' A
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' g', Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun hg' ⟨f x, x, rfl⟩
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hg ⟨f x, x, rfl⟩)
  change f (g' (f x)) = f x
  change g' (f x) = _ at h1
  rw [h1]
  exact h2
def twoFormsMatrix {R : Type} [CommRing R] {h : ℕ} (y y' : Ix h → R) : Matrix (Fin 2) (Ix h) R :=
  Matrix.of fun r => Sum.elim (fun i => -(![y, y'] r (.inr i))) fun i => ![y, y'] r (.inl i)
theorem twoFormsMatrix_zero {R : Type} [CommRing R] {h : ℕ} (y y' w : Ix h → R) : twoFormsMatrix y y' *ᵥ w = 0 ↔ sy y w = 0 ∧ sy y' w = 0 := by
  have : ∀ r, (twoFormsMatrix y y' *ᵥ w) r = sy (![y, y'] r) w := fun r => by
    simp only [twoFormsMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sy, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [funext_iff, Fin.forall_fin_two, this, this]
  simp
theorem twoFormsMatrix_map {R S : Type} [CommRing R] [CommRing S] {h : ℕ} (φ : R →+* S) (y y' : Ix h → R) : twoFormsMatrix (φ ∘ y) (φ ∘ y') = (twoFormsMatrix y y').map φ := by
  ext r i
  fin_cases r <;> rcases i with i | i <;> simp [twoFormsMatrix]
theorem twoFormsKernelSpanned_holds : TwoFormsKernelSpanned := by
  intro K _ h y y'
  classical
  obtain ⟨G, hG⟩ := exists_generalized_inverse (twoFormsMatrix y y')
  set A := twoFormsMatrix y y' with hA
  let e := Fintype.equivFin (Ix h)
  refine ⟨_, fun l i => (1 - G * A : Matrix (Ix h) (Ix h) K) i (e.symm l), fun D _ φ w => ?_⟩
  rw [← twoFormsMatrix_zero, twoFormsMatrix_map, ← hA]
  have hP : (1 - G * A).map φ = 1 - G.map φ * A.map φ := by
    rw [← Matrix.map_mul]
    exact (map_sub φ.mapMatrix 1 (G * A)).trans (by rw [map_one]; rfl)
  have key : ∀ (a : Ix h → D) i, ∑ l, a (e.symm l) * φ ((1 - G * A : Matrix (Ix h) (Ix h) K) i (e.symm l)) = ((1 - G.map φ * A.map φ) *ᵥ a) i := fun a i => by
    rw [← hP, Equiv.sum_comp e.symm fun j => a j * φ ((1 - G * A : Matrix (Ix h) (Ix h) K) i j)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_comm]
  constructor
  · intro hw
    refine ⟨fun l => w (e.symm l), fun i => ?_⟩
    rw [key, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hw]
    simp
  · rintro ⟨a, ha⟩
    have : w = (1 - G.map φ * A.map φ) *ᵥ fun j => a (e j) := funext fun i => by
      rw [ha, ← key]
      simp
    rw [this, Matrix.mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, hG]
    simp
end ProPGrothendieck.SeriesGrowthTranscendence
