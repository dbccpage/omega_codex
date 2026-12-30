import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.SpectralDefs
noncomputable section
namespace ArtinSoluble.L.Fam.Eigen
open ArtinGalois.Z Matrix TensorProduct

section
variable {k F n m : Type} [Field k] [Field F] [Algebra k F] [Fintype n] [Fintype m]

def lam (l : F →ₗ[k] k) (x : n → F) (a : n) : F := algebraMap k F (l (x a))

theorem lam_zero (l : F →ₗ[k] k) : lam l (0 : n → F) = 0 := by ext; simp [lam]

theorem lam_mulVec (l : F →ₗ[k] k) {M : Matrix m n F} (h : ∀ a b, M a b ∈ (algebraMap k F).fieldRange) (x) : M *ᵥ lam l x = lam l (M *ᵥ x) := by
  choose M₀ e using h
  ext a
  simp only [lam, mulVec, dotProduct, map_sum, ← e]
  exact Finset.sum_congr rfl fun b _ => by rw [← Algebra.smul_def _ (x b), map_smul, smul_eq_mul, map_mul]

variable (k) in
theorem dot_zero {w x : n → F} (h : ∀ l : F →ₗ[k] k, w ⬝ᵥ lam l x = 0) : w ⬝ᵥ x = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k F
  have : x = ∑ i ∈ Finset.univ.biUnion fun a => (b.repr (x a)).support, b i • lam (b.coord i) x := by
    ext a
    rw [← b.linearCombination_repr (x a), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun a => (b.repr (x a)).support) (Finset.mem_univ a)) _ (by simp)]
    simp [lam, Algebra.smul_def, mul_comm]
  rw [this, dotProduct_sum]
  simp [h]

theorem test {X : Set (n → F)} {Y : Submodule F (n → F)} (hX : ∀ l : F →ₗ[k] k, ∀ x ∈ X, lam l x ∈ X) (hY : ∀ l : F →ₗ[k] k, ∀ x ∈ Y, lam l x ∈ Y)
    (M : Matrix n n F) (h : ∀ w, ∀ x ∈ X, (∀ a, w a ∈ (algebraMap k F).fieldRange) → (∀ a, x a ∈ (algebraMap k F).fieldRange) →
      (∀ y ∈ Y, w ⬝ᵥ y = 0) → w ⬝ᵥ M *ᵥ x = 0) {x} (hx : x ∈ X) : M *ᵥ x ∈ Y := by
  classical
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff Y _).1 fun φ hφ => ?_
  obtain ⟨w, rfl⟩ := (dotProductEquiv F n).surjective φ
  have hw : ∀ y ∈ Y, w ⬝ᵥ y = 0 := (Submodule.mem_dualAnnihilator _).1 hφ
  refine (dotProduct_comm w _).trans (dot_zero k fun l => ?_)
  rw [dotProduct_comm, dotProduct_mulVec]
  refine dot_zero k fun l' => ?_
  rw [← dotProduct_mulVec]
  refine h _ _ (hX l' x hx) (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) fun y hy => dot_zero k fun l' => ?_
  refine (dotProduct_comm ..).trans ((congrFun (lam_mulVec l (M := fun _ : Unit => lam l' y) (fun _ _ => ⟨_, rfl⟩) w) ()).trans ?_)
  show algebraMap k F (l (lam l' y ⬝ᵥ w)) = 0
  rw [dotProduct_comm, hw _ (hY l' y hy), map_zero, map_zero]

theorem lam_bd {R : Type} [CommRing R] {rk} (C : MatrixComplex₂ R rk) {y : R →+* F} (h : ∀ r, y r ∈ (algebraMap k F).fieldRange) (l : F →ₗ[k] k) :
    ∀ {q}, ∀ x ∈ C.Bd y q, lam l x ∈ C.Bd y q
  | 0, x, (e : x = 0) => e ▸ lam_zero l
  | _ + 1, _, ⟨x, e⟩ => e ▸ ⟨lam l x, lam_mulVec l (fun _ _ => h _) x⟩
end

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {G : Geo B false ∅} (D : Lev G)

theorem lam_eig {k : Type} [Field k] [Algebra k ℂ_[p]] {y : D.R →+* ℂ_[p]} (h : ∀ r, y r ∈ (algebraMap k ℂ_[p]).fieldRange)
    (hι : ∀ z, B.ι z ∈ (algebraMap k ℂ_[p]).fieldRange) (π) (l : ℂ_[p] →ₗ[k] k) (x) (hx : x ∈ D.E (.id _) y π) : lam l x ∈ D.E (.id _) y π := by
  refine ⟨by rw [lam_mulVec l (M := (D.C.d _).map y) fun _ _ => h _, hx.1, lam_zero], fun v a w b j c => (hx.2 v a w b j c).imp fun n m => ?_⟩
  rw [lam_mulVec]
  · exact lam_bd _ h l _ m
  have k (M : Matrix (Fin (G.rk G.q)) (Fin (G.rk G.q)) ℂ_[p]) (F : Subfield ℂ_[p]) (h : ∀ a b, M a b ∈ F) : ∀ a b, (M ^ n) a b ∈ F :=
    Nat.rec (fun a b => by rw [pow_zero, one_apply]; split_ifs <;> simp)
      (fun n k a b => by rw [pow_succ, mul_apply]; exact sum_mem fun c _ => mul_mem (k a c) (h c b)) n
  refine k _ _ fun a b => ?_
  refine Subfield.sub_mem _ (h _) (Subfield.mul_mem _ ?_ ?_)
  · rw [RingHom.id_apply, Z.Form.H, Polynomial.coeff_map]
    exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem (natCast_mem _ _) _)) (hι _)
  · rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem pt_mem {k O R F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CommRing O] [CommRing R] [Algebra O R] [Module.Finite O R]
    (y : R →+* F) (h : ∀ o, y (algebraMap O R o) ∈ (algebraMap k F).fieldRange) (r) : y r ∈ (algebraMap k F).fieldRange := by
  have : IsIntegral k (y r) := (Algebra.IsIntegral.isIntegral (R := O) r).map_of_comp_eq
    ((algebraMap k F).rangeRestrictFieldEquiv.symm.toRingHom.comp ((y.comp (algebraMap O R)).codRestrict _ h)) y (by ext; simp)
  exact minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible this))

theorem exists_free {O R n : Type} (F : Type) [Field F] [CommRing O] [CommRing R] [Algebra O R] [Algebra O F] (b : Module.Basis n O R) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra F A) (y : R →+* A), (∀ o, y (algebraMap O R o) = algebraMap F A (algebraMap O F o)) ∧
      LinearIndependent F fun i => y (b i) :=
  ⟨F ⊗[O] R, inferInstance, inferInstance, Algebra.TensorProduct.includeRight.toRingHom, AlgHom.commutes _, by
    have := (b.baseChange F).linearIndependent
    rwa [funext (b.baseChange_apply F)] at this⟩

theorem chain_iff (e : D.GradedEndomorphismCoordinates ℂ_[p]) : D.Chain (.id _) e ↔ ∀ i a a' γ,
    ∑ c, ∑ β, e i c a' β * (D.b.repr (D.C.d i a c * D.b β) γ).1 = ∑ c, ∑ β, e (i + 1) a c β * (D.b.repr (D.C.d i c a' * D.b β) γ).1 := by
  have key {A : Type} [CommRing A] [Algebra ℂ_[p] A] {y : D.R →+* A} (h : D.IsCoefficientAlgebraMap (.id _) y) {n} (d : Fin n → D.R) (e : Fin n → Fin D.nb → ℂ_[p]) :
      ∑ c, y (d c) * ∑ β, e c β • y (D.b β) = ∑ γ, (∑ c, ∑ β, e c β * (D.b.repr (d c * D.b β) γ).1) • y (D.b γ) := by
    simp only [Finset.sum_smul, Finset.mul_sum]
    rw [eq_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun β _ => ?_)
    conv_rhs => rw [mul_smul_comm, ← map_mul, ← D.b.sum_repr (d c * _), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [mul_smul, Algebra.smul_def _ (D.b γ), map_mul y, h, ← Algebra.smul_def]; rfl
  have k {A : Type} [CommRing A] [Algebra ℂ_[p] A] (y : D.R →+* A) : D.C.Chain y (D.push e y) ↔ ∀ i a a',
      ∑ c, y (D.C.d i a c) * ∑ β, e i c a' β • y (D.b β) = ∑ c, y (D.C.d i c a') * ∑ β, e (i + 1) a c β • y (D.b β) := by
    simp only [MatrixComplex₂.Chain, ← Matrix.ext_iff, mul_apply, Lev.push, of_apply, map_apply, mul_comm]
  refine ⟨fun h i a a' => ?_, fun h A _ _ y hy => (k y).2 fun i a a' => by simp only [key hy, h]⟩
  obtain ⟨A, _, _, y, hy, li⟩ := exists_free ℂ_[p] D.b
  have := (k y).1 (h A y hy) i a a'
  rw [key hy, key hy] at this
  exact Fintype.linearIndependent_iffₛ.1 li _ _ this

end ArtinSoluble.L.Fam.Eigen
