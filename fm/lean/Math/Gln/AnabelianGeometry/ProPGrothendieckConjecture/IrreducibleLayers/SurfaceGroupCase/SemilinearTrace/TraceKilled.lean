import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.InvariantForm

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions (Fam bc IsNaturalTensorDerivation)
open ProPGrothendieck.SurfaceGroupOuterActions.C (kroneckerRep continuous_kroneckerRep nu_unit_one_eq_zero)
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ]
section
variable {V V' W ι ι' κ : Type} [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup V'] [Module ℚ_[p] V'] [AddCommGroup W] [Module ℚ_[p] W]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ]
def j1M (b : Basis ι ℚ_[p] V) (τ : Γ →* End ℚ_[p] V) : Γ →* Matrix ι ι ℚ_[p] := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp τ
theorem j1_M (b : Basis ι ℚ_[p] V) (τ : Γ →* End ℚ_[p] V) (e i j) : j1M b τ e i j = b.repr (τ e (b j)) i := LinearMap.toMatrix_apply b b _ _ _
omit [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [Fintype κ] in
theorem j1_lam (l : Dual ℚ_[p] ℂ_[p]) : (∀ (A : Matrix κ ι ℚ_[p]) (Z : Matrix ι ι' ℂ_[p]), (bc A * Z).map l = A * Z.map l) ∧ ∀ (Z : Matrix κ ι ℂ_[p]) (A : Matrix ι ι' ℚ_[p]), (Z * bc A).map l = Z.map l * A := by
  constructor <;> intro A Z <;> ext i j
  · simp [mul_apply, ← Algebra.smul_def]
  · simp [mul_apply, mul_comm (A _ _), ← Algebra.smul_def, mul_comm (l _)]
variable [TopologicalSpace Γ] {χ : Γ → ℤ_[p]ˣ} {w : ℂ_[p]} {ν : Fam p Γ}
theorem j1_bil (nt : IsNaturalTensorDerivation χ w ν) (l : Dual ℚ_[p] ℂ_[p]) (b : Basis ι ℚ_[p] V) (b' : Basis ι' ℚ_[p] V') (c : Basis κ ℚ_[p] W) {τ τ' θ} (h : Continuous (j1M b τ)) (h' : Continuous (j1M b' τ'))
    (k : Continuous (j1M c θ)) (B : V →ₗ[ℚ_[p]] V' →ₗ[ℚ_[p]] W) (e : ∀ g u v, θ g (B u v) = B (τ g u) (τ' g v)) (u v) : toLin c c ((ν _ (j1M c θ)).map l) (B u v) =
      B (toLin b b ((ν _ (j1M b τ)).map l) u) v + B u (toLin b' b' ((ν _ (j1M b' τ')).map l) v) := by
  have := (nt.2 _ _ _ _ (continuous_kroneckerRep h h') k).1 (of fun m i => c.repr (B (b i.1) (b' i.2)) m) (.of_forall fun g => by
    ext m ⟨i, j⟩
    refine Eq.trans ?_ (congrFun (LinearMap.toMatrix_mulVec_repr c c (θ g) (B (b i) (b' j))) m).symm
    rw [e, ← b.sum_repr (τ g _), ← b'.sum_repr (τ' g _)]
    simp only [mul_apply, Fintype.sum_prod_type, kroneckerRep, MonoidHom.coe_mk, OneHom.coe_mk, kroneckerMap_apply, j1_M, of_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
  rw [(nt.2 _ _ _ _ h h').2 _ fun _ => rfl] at this
  replace this := congrArg (Matrix.map · l) this
  simp only [(j1_lam l).1, (j1_lam l).2] at this
  refine LinearMap.congr_fun₂ (f := B.compr₂ (toLin c c _)) (g := B ∘ₗ toLin b b _ + B.compl₂ (toLin b' b' _)) (LinearMap.ext_basis b b' fun i j => c.repr.injective (Finsupp.ext fun m => ?_)) u v
  have q := congrFun₂ this m (i, j)
  rw [LinearMap.compr₂_apply, repr_toLin]
  refine Eq.trans q.symm ?_
  simp [mul_apply, Fintype.sum_prod_type, toLin_self, one_apply, apply_ite l, mul_add, Finset.sum_add_distrib, mul_comm]
def dualMatrixRep₂ (ρ : Γ →* Matrix ι ι ℚ_[p]) : Γ →* Matrix ι ι ℚ_[p] := ⟨⟨fun e => (ρ e⁻¹)ᵀ, by simp⟩, fun a b => by simp⟩
theorem continuous_dualMatrixRep_and_neg_transpose [IsTopologicalGroup Γ] (nt : IsNaturalTensorDerivation χ w ν) {ρ : Γ →* Matrix ι ι ℚ_[p]} (c : Continuous ρ) : Continuous (dualMatrixRep₂ ρ) ∧ ∀ i j, ν _ (dualMatrixRep₂ ρ) i j = -ν _ ρ j i := by
  have d : Continuous (dualMatrixRep₂ ρ) := (c.comp continuous_inv).matrix_transpose
  refine ⟨d, fun i j => ?_⟩
  have := (nt.2 _ Unit _ 1 (continuous_kroneckerRep d c) continuous_const).1 (of fun _ a => if a.1 = a.2 then 1 else 0) (.of_forall fun e => by
    ext _ ⟨a, b⟩
    have : ∑ l, ρ e⁻¹ a l * ρ e l b = if a = b then 1 else 0 := by rw [← mul_apply, ← map_mul, inv_mul_cancel, map_one, one_apply]
    simp [mul_apply, Fintype.sum_prod_type, kroneckerRep, dualMatrixRep₂, this])
  rw [(nt.2 _ _ _ _ d c).2 _ fun _ => rfl, nu_unit_one_eq_zero nt] at this
  have := congrFun₂ this () (j, i)
  simp [mul_apply, Fintype.sum_prod_type, apply_ite (algebraMap ℚ_[p] ℂ_[p]), one_apply, Finset.sum_add_distrib] at this
  exact eq_neg_of_add_eq_zero_left this
end
variable {R n ι : Type} [CommRing R] [Algebra ℚ_[p] R] [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] (σ : Γ →* (R ≃ₐ[ℚ_[p]] R))
def ringActionEnd : Γ →* End ℚ_[p] R := ⟨⟨fun e => (σ e).toLinearMap, by ext; simp⟩, fun a b => by ext; simp⟩
variable [TopologicalSpace R] [IsModuleTopology ℚ_[p] R] [TopologicalSpace Γ] {χ : Γ → ℤ_[p]ˣ} {w : ℂ_[p]} {ν : Fam p Γ} (b : Basis ι ℚ_[p] R) (hs : ∀ a, Continuous (σ · a))
include hs
theorem j1_cs : Continuous (j1M b (ringActionEnd σ)) := continuous_matrix fun i j => by
  simp only [j1_M]
  exact (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp (hs _)
include b in
omit [DecidableEq ι] in
theorem continuous_action_comp {T : Type} [TopologicalSpace T] {g : T → Γ} {a : T → R} (hg : Continuous g) (ha : Continuous a) : Continuous fun t => σ (g t) (a t) := by
  have := IsModuleTopology.toContinuousAdd ℚ_[p] R
  refine (continuous_finsetSum Finset.univ fun i _ => ((IsModuleTopology.continuous_of_linearMap (b.coord i)).comp ha).smul ((hs (b i)).comp hg)).congr fun t => ?_
  conv_rhs => rw [← b.sum_repr (a t), map_sum]
  simp
theorem j1_tr (nt : IsNaturalTensorDerivation χ w ν) (D : Γ → Matrix n n R) (d1 : D 1 = 1) (dm : ∀ e f, D (e * f) = D e * (D f).map (σ e)) (dc : Continuous D) (u : Γ) (su : σ u = 1)
    (hc : ∀ ρ : Γ →* Matrix (Σ _ : n, ι) (Σ _ : n, ι) ℚ_[p], Continuous ρ → (∀ e, σ e = 1 → D e = 1 → ρ e = 1) → Commute (bc (ρ u)) (ν _ ρ)) (i) :
    ∑ j, b.repr (D u).trace j • ν _ (j1M b (ringActionEnd σ)) i j = 0 := by
  have := Module.Finite.of_basis b
  have := IsModuleTopology.isTopologicalRing ℚ_[p] R
  have mv (e) (A : Matrix n n R) (v : n → R) : σ e ∘ (A *ᵥ v) = A.map (σ e) *ᵥ (σ e ∘ v) := funext fun i => (σ e : R →+* R).map_mulVec A v i
  let τ : Γ →* End ℚ_[p] (n → R) := ⟨⟨fun e => ((D e).mulVecLin.restrictScalars ℚ_[p]).comp ((σ e).toLinearMap.compLeft n), LinearMap.ext fun v => show D 1 *ᵥ (σ 1 ∘ v) = v by rw [d1, map_one, one_mulVec]; rfl⟩,
    fun e f => LinearMap.ext fun v => show D _ *ᵥ (σ _ ∘ v) = D e *ᵥ (σ e ∘ (D f *ᵥ (σ f ∘ v))) by rw [mv, mulVec_mulVec, dm, map_mul]; rfl⟩
  have te (e v) : τ e v = D e *ᵥ (σ e ∘ v) := rfl
  let c := Pi.basis fun _ : n => b
  have ct : Continuous (j1M c τ) := continuous_matrix fun i j => by
    simp only [j1_M, te]
    exact (IsModuleTopology.continuous_of_linearMap (b.coord i.2)).comp ((continuous_apply i.1).comp (dc.matrix_mulVec (continuous_pi fun k => hs _)))
  refine (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun l => ?_
  have k := j1_bil nt l b c c (j1_cs σ b hs) ct ct (Algebra.lsmul ℚ_[p] ℚ_[p] (n → R) (A := R)).toLinearMap fun g a v => by
    change D g *ᵥ (σ g ∘ (a • v)) = σ g a • (D g *ᵥ (σ g ∘ v))
    rw [← mulVec_smul]; congr 1; ext; simp
  have q := congrArg (fun A => toLin c c (A.map l)) (hc _ ct fun e h1 h2 => by
    rw [← map_one (j1M c τ)]; exact congrArg (LinearMap.toMatrixAlgEquiv c) (LinearMap.ext fun v => by rw [te, te, h1, h2, d1, map_one])).eq
  simp only [(j1_lam l).1, (j1_lam l).2, toLin_mul c c c, show toLin c c (j1M c τ u) = τ u from toLin_toMatrix c c _] at q
  generalize toLin c c _ = N at k q
  have r := repr_toLin b b ((ν _ (j1M b (ringActionEnd σ))).map l) (D u).trace
  generalize toLin b b _ = M at k r
  replace k (a : R) (v : n → R) : N (a • v) = M a • v + a • N v := k a v
  have t (j) : M (D u j j) + ∑ i, D u i j * N (Pi.single i 1) j = ∑ i, D u j i * N (Pi.single j 1) i := by
    have := LinearMap.congr_fun q (Pi.single j 1)
    simp only [LinearMap.comp_apply, te, su] at this
    rw [show D u *ᵥ ((1 : R ≃ₐ[ℚ_[p]] R) ∘ Pi.single j 1) = ∑ i, D u i j • (Pi.single i 1 : n → R) by ext; simp [Pi.single_apply, mulVec, dotProduct], map_sum] at this
    simpa [k, mulVec, dotProduct, Finset.sum_add_distrib, Pi.single_apply] using (congrFun this j).symm
  have z : M (D u).trace = 0 := by
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => t j
    rwa [Finset.sum_add_distrib, Finset.sum_comm, add_eq_right, ← map_sum] at this
  simpa [z, mulVec, dotProduct, mul_comm] using (congrFun r i).symm
end ProPGrothendieck.IR
