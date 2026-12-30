import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.OperatorExistence

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module
open ProPGrothendieck.SurfaceGroupOuterActions (matrixRepTensor continuous_matrixRepTensor)
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {E D : Type} [Group E] [CommRing D] [Algebra ℚ_[p] D] (ζ : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (E →* Matrix ι ι ℚ_[p]) → Matrix ι ι D)
  {V V' V'' W W' W'' : Type} [AddCommGroup V] [Module ℚ_[p] V] [Module.Finite ℚ_[p] V] [AddCommGroup V'] [Module ℚ_[p] V'] [Module.Finite ℚ_[p] V'] [AddCommGroup V''] [Module ℚ_[p] V''] [Module.Finite ℚ_[p] V'']
  [AddCommGroup W] [Module ℚ_[p] W] [Module D W] [IsScalarTower ℚ_[p] D W] [AddCommGroup W'] [Module ℚ_[p] W'] [Module D W'] [IsScalarTower ℚ_[p] D W']
def dualRepMatrixHom (ρ : E →* End ℚ_[p] V) : E →* Matrix (Fin (finrank ℚ_[p] V)) (Fin (finrank ℚ_[p] V)) ℚ_[p] where
  toFun e := (LinearMap.toMatrix (finBasis ℚ_[p] V) (finBasis ℚ_[p] V) (ρ e⁻¹))ᵀ
  map_one' := by simp
  map_mul' a b := by simp [LinearMap.toMatrix_mul]
def familyActionOnLinearMaps (ρ : E →* End ℚ_[p] V) (g : V →ₗ[ℚ_[p]] W) : V →ₗ[ℚ_[p]] W := (finBasis ℚ_[p] V).constr ℚ_[p] fun j => ∑ i, ζ _ (dualRepMatrixHom ρ) j i • g (finBasis ℚ_[p] V i)
def J2F [TopologicalSpace E] : Prop := ζ Unit 1 = 1 ∧ ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (ρ : E →* Matrix ι ι ℚ_[p]) (ρ' : E →* Matrix κ κ ℚ_[p]), Continuous ρ → Continuous ρ' →
  (∀ A : Matrix κ ι ℚ_[p], (∀ e, A * ρ e = ρ' e * A) → A.map (algebraMap _ D) * ζ ι ρ = ζ κ ρ' * A.map (algebraMap _ D)) ∧ ζ _ (matrixRepTensor ρ ρ') = ζ ι ρ ⊗ₖ ζ κ ρ'
variable {ζ} {ρ : E →* End ℚ_[p] V} {ρ' : E →* End ℚ_[p] V'} {ρ'' : E →* End ℚ_[p] V''}
theorem j2_b (e : E) (j) : ρ e⁻¹ (finBasis ℚ_[p] V j) = ∑ i, dualRepMatrixHom ρ e j i • finBasis ℚ_[p] V i := by
  simp [dualRepMatrixHom, LinearMap.toMatrix_apply]
theorem j2_mat {ι : Type} [Fintype ι] (v : ι → V) (Z : Matrix ι ι D) (h : (of fun j l => (finBasis ℚ_[p] V).repr (v j) l).map (algebraMap _ D) * ζ _ (dualRepMatrixHom ρ) = Z * (of fun j l => (finBasis ℚ_[p] V).repr (v j) l).map (algebraMap _ D))
    (g : V →ₗ[ℚ_[p]] W) (j) : familyActionOnLinearMaps ζ ρ g (v j) = ∑ i, Z j i • g (v i) := by
  have : ∀ i, g (v i) = ∑ m, algebraMap _ D ((finBasis ℚ_[p] V).repr (v i) m) • g (finBasis ℚ_[p] V m) := fun i => by
    simp only [algebraMap_smul, ← map_smul, ← map_sum, Basis.sum_repr]
  have h := fun m => congrFun (congrFun h j) m
  simp only [mul_apply, map_apply, of_apply] at h
  simp only [this, familyActionOnLinearMaps, Basis.constr_apply_fintype, Basis.equivFun_apply, Finset.smul_sum, ← algebraMap_smul D (_ : ℚ_[p]) (_ : W), smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := ι))]
  simp only [← Finset.sum_smul, h]
theorem j2_cm {e : E} (h : Commute ((dualRepMatrixHom ρ e).map (algebraMap _ D)) (ζ _ (dualRepMatrixHom ρ))) (g : V →ₗ[ℚ_[p]] W) (v) : familyActionOnLinearMaps ζ ρ g (ρ e⁻¹ v) = familyActionOnLinearMaps ζ ρ (g ∘ₗ ρ e⁻¹) v := by
  refine LinearMap.congr_fun ((finBasis ℚ_[p] V).ext (f₁ := familyActionOnLinearMaps ζ ρ g ∘ₗ ρ e⁻¹) fun j => (j2_mat (fun j => ρ e⁻¹ (finBasis ℚ_[p] V j)) (ζ _ (dualRepMatrixHom ρ)) ?_ g j).trans (by simp [familyActionOnLinearMaps])) v
  rw [show (of fun j l => _) = dualRepMatrixHom ρ e by ext; simp [dualRepMatrixHom, LinearMap.toMatrix_apply]]
  exact h.eq
theorem j2_post (g : V →ₗ[ℚ_[p]] W) (g' : V →ₗ[ℚ_[p]] W') (h : W →ₗ[D] W') (e : ∀ v, g' v = h (g v)) (v) : familyActionOnLinearMaps ζ ρ g' v = h (familyActionOnLinearMaps ζ ρ g v) := by
  simp [familyActionOnLinearMaps, Basis.constr_apply_fintype, e]
variable [TopologicalSpace E] (h : J2F ζ) (c : Continuous (dualRepMatrixHom ρ))
include h c
theorem j2_nat {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → V) {r : E →* Matrix ι ι ℚ_[p]} (c' : Continuous r) (a : ∀ e j, ρ e⁻¹ (v j) = ∑ i, r e j i • v i) (g : V →ₗ[ℚ_[p]] W) (j) :
    familyActionOnLinearMaps ζ ρ g (v j) = ∑ i, ζ ι r j i • g (v i) := by
  refine j2_mat v _ ((h.2 _ _ _ _ c c').1 _ fun e => Matrix.ext fun j m => ?_) g j
  have := congrArg ((finBasis ℚ_[p] V).repr · m) (a e j)
  rw [← (finBasis ℚ_[p] V).sum_repr (v j), map_sum] at this
  simp only [map_smul, map_sum] at this
  simpa [mul_apply, dualRepMatrixHom, LinearMap.toMatrix_apply] using this
theorem j2_fix {v : V} (a : ∀ e, ρ e v = v) (g : V →ₗ[ℚ_[p]] W) : familyActionOnLinearMaps ζ ρ g v = g v := by
  simpa [h.1] using j2_nat h c (fun _ : Unit => v) (r := 1) continuous_const (by simp [a]) g ()
theorem j2_lin (c' : Continuous (dualRepMatrixHom ρ')) (μ : V' →ₗ[ℚ_[p]] V) (a : ∀ e v, ρ e (μ v) = μ (ρ' e v)) (g : V →ₗ[ℚ_[p]] W) (v) : familyActionOnLinearMaps ζ ρ g (μ v) = familyActionOnLinearMaps ζ ρ' (g ∘ₗ μ) v :=
  LinearMap.congr_fun ((finBasis ℚ_[p] V').ext (f₁ := familyActionOnLinearMaps ζ ρ g ∘ₗ μ) fun j => (j2_nat h c (fun j => μ (finBasis ℚ_[p] V' j)) c' (fun e j => by simp [a, j2_b]) g j).trans (by simp [familyActionOnLinearMaps])) v
omit c in
theorem j2_mul {V W : Type} [Ring V] [Algebra ℚ_[p] V] [Module.Finite ℚ_[p] V] [Ring W] [Algebra ℚ_[p] W] [Algebra D W] [IsScalarTower ℚ_[p] D W] {ρ ρ' ρ'' : E →* End ℚ_[p] V}
    (c : Continuous (dualRepMatrixHom ρ)) (c' : Continuous (dualRepMatrixHom ρ')) (c'' : Continuous (dualRepMatrixHom ρ'')) (a : ∀ e v w, ρ e (v * w) = ρ' e v * ρ'' e w) (g : V →ₐ[ℚ_[p]] W) (v w) :
    familyActionOnLinearMaps ζ ρ g.toLinearMap (v * w) = familyActionOnLinearMaps ζ ρ' g.toLinearMap v * familyActionOnLinearMaps ζ ρ'' g.toLinearMap w := by
  refine LinearMap.congr_fun₂ (LinearMap.ext_basis (finBasis ℚ_[p] V) (finBasis ℚ_[p] V) (B := (LinearMap.mul ℚ_[p] V).compr₂ (familyActionOnLinearMaps ζ ρ g.toLinearMap))
    (B' := (LinearMap.mul ℚ_[p] W).compl₁₂ (familyActionOnLinearMaps ζ ρ' g.toLinearMap) (familyActionOnLinearMaps ζ ρ'' g.toLinearMap)) fun i j => ?_) v w
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mul_apply']
  refine (j2_nat h c (fun t : _ × _ => finBasis ℚ_[p] V t.1 * finBasis ℚ_[p] V t.2) (continuous_matrixRepTensor c' c'') (fun e t => by
    simp [a, j2_b, matrixRepTensor, Finset.sum_mul_sum, Fintype.sum_prod_type, smul_smul, mul_comm]) g.toLinearMap (i, j)).trans ?_
  simp [familyActionOnLinearMaps, (h.2 _ _ _ _ c' c'').2, Finset.sum_mul_sum, Fintype.sum_prod_type, smul_smul, mul_comm]
omit h c in
theorem j2_con [IsTopologicalGroup E] [TopologicalSpace V] [IsModuleTopology ℚ_[p] V] (a : ∀ v, Continuous (ρ · v)) : Continuous (dualRepMatrixHom ρ) := continuous_matrix fun i j => by
  simp only [dualRepMatrixHom, MonoidHom.coe_mk, OneHom.coe_mk, transpose_apply, LinearMap.toMatrix_apply]
  exact (IsModuleTopology.continuous_of_linearMap ((finBasis ℚ_[p] V).coord j)).comp ((a _).comp continuous_inv)
omit c
variable {R n : Type} [CommRing R] [Algebra ℚ_[p] R] [Module.Finite ℚ_[p] R] [Fintype n] [DecidableEq n] (σ : E →* (R ≃ₐ[ℚ_[p]] R))
def j2S : E →* End ℚ_[p] R := ⟨⟨fun e => (σ e).toLinearMap, by ext; simp⟩, fun a b => by ext; simp⟩
def j2R (L L' : E → Matrix n n R) (a : L 1 = 1 ∧ ∀ e f, L (e * f) = L e * (σ e).mapMatrix (L f)) (b : L' 1 = 1 ∧ ∀ e f, L' (e * f) = (σ e).mapMatrix (L' f) * L' e) : E →* End ℚ_[p] (Matrix n n R) where
  toFun e := LinearMap.mulRight _ (L' e) ∘ₗ LinearMap.mulLeft _ (L e) ∘ₗ (σ e).mapMatrix.toLinearMap
  map_one' := LinearMap.ext fun v => show L 1 * (σ 1).mapMatrix v * L' 1 = v by rw [a.1, b.1, map_one, one_mul, mul_one]; rfl
  map_mul' e f := LinearMap.ext fun v => show L _ * (σ _).mapMatrix v * L' _ = L e * (σ e).mapMatrix (L f * (σ f).mapMatrix v * L' f) * L' e by
    rw [a.2, b.2, map_mul, map_mul, map_mul]; simp only [mul_assoc]; rfl
theorem j2_tr [IsTopologicalGroup E] [TopologicalSpace R] [IsModuleTopology ℚ_[p] R] (cs : ∀ a, Continuous (σ · a)) (L : E → Matrix n n R) (a1 : L 1 = 1) (a2 : ∀ e f, L (e * f) = L e * (L f).map (σ e))
    (c1 : Continuous L) (c2 : Continuous fun e => (L e⁻¹).map (σ e)) (u : E) (su : σ u⁻¹ = 1) (hc : ∀ (d : ℕ) (r : E →* Matrix (Fin d) (Fin d) ℚ_[p]), Continuous r → (∀ e, σ e⁻¹ = 1 → L e⁻¹ = 1 → r e = 1) →
      Commute ((r u).map (algebraMap _ D)) (ζ _ r)) (f : R →ₐ[ℚ_[p]] D) : familyActionOnLinearMaps ζ (j2S σ) f.toLinearMap (L u⁻¹).trace = f (L u⁻¹).trace := by
  have := IsModuleTopology.isTopologicalRing ℚ_[p] R
  have : IsModuleTopology ℚ_[p] (Matrix n n R) := inferInstanceAs (IsModuleTopology ℚ_[p] (n → n → R))
  have ct (L L' : E → Matrix n n R) a b (c : Continuous L) (c' : Continuous L') : Continuous (dualRepMatrixHom (j2R σ L L' a b)) := j2_con fun v =>
    (c.matrix_mul (continuous_matrix fun i j => cs (v i j))).matrix_mul c'
  have i1 (e) : (σ e).mapMatrix (L e⁻¹) * L e = 1 := mul_eq_one_comm.1 ((a2 e _).symm.trans (by rw [mul_inv_cancel, a1]))
  obtain ⟨ρ0, k0, e0⟩ : ∃ ρ : E →* End ℚ_[p] (Matrix n n R), Continuous (dualRepMatrixHom ρ) ∧ ∀ e v, ρ e v = (σ e).mapMatrix v :=
    ⟨_, ct (fun _ => 1) (fun _ => 1) (by simp) (by simp) continuous_const continuous_const, fun e v => (mul_one _).trans (one_mul _)⟩
  obtain ⟨ρ1, k1, e1⟩ : ∃ ρ : E →* End ℚ_[p] (Matrix n n R), Continuous (dualRepMatrixHom ρ) ∧ ∀ e v, ρ e v = L e * (σ e).mapMatrix v :=
    ⟨_, ct L (fun _ => 1) ⟨a1, a2⟩ (by simp) c1 continuous_const, fun e v => mul_one _⟩
  obtain ⟨ρ2, k2, e2⟩ : ∃ ρ : E →* End ℚ_[p] (Matrix n n R), Continuous (dualRepMatrixHom ρ) ∧ ∀ e v, ρ e v = (σ e).mapMatrix v * (σ e).mapMatrix (L e⁻¹) :=
    ⟨_, ct (fun _ => 1) (fun e => (σ e).mapMatrix (L e⁻¹)) (by simp) ⟨by rw [inv_one, a1, map_one (AlgEquiv.mapMatrix _)], fun e f => by
      rw [_root_.mul_inv_rev, a2, map_mul (AlgEquiv.mapMatrix _)]
      congr 1 <;> ext <;> simp⟩ continuous_const c2, fun e v => congrArg (· * (σ e).mapMatrix (L e⁻¹)) (one_mul ((σ e).mapMatrix v))⟩
  let F : Matrix n n R →ₐ[ℚ_[p]] Matrix n n D := f.mapMatrix
  have m1 := j2_mul h k1 k1 k0 (fun e v w => by simp only [e0, e1, map_mul, mul_assoc]) F 1 (L u⁻¹)
  have m2 := j2_mul h k0 k2 k1 (fun e v w => by rw [e0, e1, e2, map_mul, mul_assoc, ← mul_assoc _ (L e), i1, one_mul]) F 1 1
  rw [one_mul, j2_fix h k0 (by simp [e0]), AlgHom.toLinearMap_apply, map_one] at m2
  have e3 (v) : ρ1 u⁻¹ v = L u⁻¹ * v := by rw [e1, su]; rfl
  have m3 := j2_cm (hc _ _ k1 fun e s t => by
    rw [← map_one (dualRepMatrixHom ρ1)]
    exact congrArg (fun x => (LinearMap.toMatrix _ _ x)ᵀ) (LinearMap.ext fun v => by rw [e1, e1, s, t, inv_one, a1, map_one])) F.toLinearMap 1
  rw [e3, mul_one, j2_post F.toLinearMap (_ ∘ₗ _) (LinearMap.mulLeft D (F (L u⁻¹))) (fun v => by simp [e3]), ← one_mul (L u⁻¹), m1, one_mul, LinearMap.mulLeft_apply] at m3
  refine (j2_lin h (j2_con cs) k0 (traceLinearMap n ℚ_[p] R) (fun e v => by simp [e0, j2S, trace]) _ _).trans
    ((j2_post F.toLinearMap _ (traceLinearMap n D D) (fun v => by simp [F, trace]) _).trans ?_)
  rw [traceLinearMap_apply, ← one_mul (familyActionOnLinearMaps _ _ _ _), m2, mul_assoc, m3, trace_mul_comm, mul_assoc, mul_eq_one_comm.1 m2.symm, mul_one]
  simp [F, trace]
end ProPGrothendieck.IR
