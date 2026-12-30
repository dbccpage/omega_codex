import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamCutoff.MatrixCutoff
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamCutoff.ArithmeticGroupFiniteness
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField Matrix Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.DeRhamCutoffFunction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

theorem exp_ent_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {m : ℕ}
    (L : X →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ) (a b : Fin m) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : X => (NormedSpace.exp (L x) : Matrix (Fin m) (Fin m) ℂ) a b) := by
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedAlgebra
  have hL : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : X => L x) :=
    (LinearMap.toContinuousLinearMap L).contDiff
  have hE : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (NormedSpace.exp : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ) :=
    contDiff_iff_contDiffAt.2 fun M => (NormedSpace.exp_analytic (𝕂 := ℝ) M).contDiffAt
  let ℓ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] ℂ := ⟨⟨fun M => M a b, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun M : Matrix (Fin m) (Fin m) ℂ => M a b) :=
    (LinearMap.toContinuousLinearMap ℓ).contDiff
  exact hP.comp (hE.comp hL)

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem twistedCoord_map_mul (ι : D.K →+* ℂ) (x y : RamanujanSelberg.G D.K D.N) : twistedInfiniteCoordinate D j ι (x * y) = twistedInfiniteCoordinate D j ι x * twistedInfiniteCoordinate D j ι y := by
  unfold twistedInfiniteCoordinate; split_ifs <;> simp [map_mul]

theorem extensionEmbedding_algebraMap_eq (w : InfinitePlace D.K) (k : D.K) :
    InfinitePlace.Completion.extensionEmbedding w (algebraMap D.K w.Completion k) = w.embedding k := by
  rw [InfinitePlace.Completion.algebraMap_apply]
  exact InfinitePlace.Completion.extensionEmbedding_coe w ((WithAbs.equiv w.1).symm k)

theorem E'_alg (ι : D.K →+* ℂ) (k : D.K) :
    E' D (InfinitePlace.mk ι) ι (algebraMap D.K (InfinitePlace.mk ι).Completion k) = ι k := by
  unfold E'
  split_ifs with h
  · rw [extensionEmbedding_algebraMap_eq, h]
  · rcases InfinitePlace.embedding_mk_eq ι with e | e
    · exact absurd e h
    · rw [RingHom.comp_apply, extensionEmbedding_algebraMap_eq, e, ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj]

theorem twistedCoord_rationalPointsToAdelic (ι : D.K →+* ℂ) (hι : Phi D j ι) (γ : GL (Fin D.N) D.K) :
    twistedInfiniteCoordinate D j ι (rationalPointsToAdelic D γ) = Matrix.GeneralLinearGroup.map ι γ := by
  rw [twistedCoord_eq_ite_placeCoord, if_pos hι]
  ext a b
  exact E'_alg D ι _

def identityMatrixTuple : MatrixTuple₃ (EmbeddingsInPhi D j) D.N := fun _ => (1 : Matrix (Fin D.N) (Fin D.N) ℂ)

theorem acc_oneE : Acc (identityMatrixTuple D j) := by
  refine ⟨1, one_pos, fun t v => ?_⟩
  have e : Matrix.of (identityMatrixTuple D j t) = 1 := rfl
  rw [e, one_mulVec, one_mul]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

def HermitianInvariantCoordinates (x : RamanujanSelberg.G D.K D.N) : MatrixTuple₃ (EmbeddingsInPhi D j) D.N := fun t =>
  (((twistedInfiniteCoordinate D j t.1 x : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) * Matrix.of (identityMatrixTuple D j t) *
    ((twistedInfiniteCoordinate D j t.1 x : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ)ᴴ : Matrix (Fin D.N) (Fin D.N) ℂ)

theorem hermitianInvariantCoordinates_spec (x : RamanujanSelberg.G D.K D.N) : Acc (HermitianInvariantCoordinates D j x) := by
  have := acc_conjT (fun t : EmbeddingsInPhi D j => twistedInfiniteCoordinate D j t.1 x) (identityMatrixTuple D j) (acc_oneE D j)
  unfold HermitianInvariantCoordinates
  exact this

theorem Pm_iKA_mul_eq_act (γ : GL (Fin D.N) D.K) (x : RamanujanSelberg.G D.K D.N) :
    HermitianInvariantCoordinates D j (rationalPointsToAdelic D γ * x) = act (ArchimedeanCoordinateHom₂ D j) γ (HermitianInvariantCoordinates D j x) := by
  funext t
  have e : twistedInfiniteCoordinate D j t.1 (rationalPointsToAdelic D γ * x) = ArchimedeanCoordinateHom₂ D j γ t * twistedInfiniteCoordinate D j t.1 x := by
    rw [twistedCoord_map_mul, twistedCoord_rationalPointsToAdelic D j t.1 t.2]; rfl
  simp only [HermitianInvariantCoordinates, act, e, Units.val_mul, conjTranspose_mul, of_mat, Matrix.mul_assoc]
  rfl

theorem twistedCoord_eq_one_of_isFinPartA (u : FiniteAdelicGL₁₁ D) (h : RamanujanSelberg.G D.K D.N) (hh : IsFinPartA D u h) (ι : D.K →+* ℂ) :
    twistedInfiniteCoordinate D j ι h = 1 := by
  have hc : co D (InfinitePlace.mk ι) ι h = 1 := by
    ext a b
    show E' D _ ι ((h.val a b).1 (InfinitePlace.mk ι)) = (1 : Matrix (Fin D.N) (Fin D.N) ℂ) a b
    rw [(hh a b).1, Matrix.one_apply]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos hab]; exact map_one (E' D _ ι)
    · rw [if_neg hab, if_neg hab]; exact map_zero (E' D _ ι)
  rw [twistedCoord_eq_ite_placeCoord]; split_ifs <;> simp [hc]

theorem Pm_mul_eq_of_isFinPartA (u : FiniteAdelicGL₁₁ D) (h : RamanujanSelberg.G D.K D.N) (hh : IsFinPartA D u h) (x : RamanujanSelberg.G D.K D.N) :
    HermitianInvariantCoordinates D j (x * h) = HermitianInvariantCoordinates D j x := by
  funext t
  simp only [HermitianInvariantCoordinates]
  rw [twistedCoord_map_mul, twistedCoord_eq_one_of_isFinPartA D j u h hh, mul_one]

theorem Pm_mul_eq_of_unitary_compact (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D κ) (h : RamanujanSelberg.G D.K D.N) (hh : IsInfK D j κ h)
    (x : RamanujanSelberg.G D.K D.N) : HermitianInvariantCoordinates D j (x * h) = HermitianInvariantCoordinates D j x := by
  funext t
  have hu := Matrix.mem_unitaryGroup_iff.1 (hk t.1).2
  simp only [HermitianInvariantCoordinates, twistedCoord_map_mul, hh.2 t.1, Units.val_mul, conjTranspose_mul, identityMatrixTuple, of_mat, Matrix.mul_one]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((κ t.1 : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ),
    ← Matrix.star_eq_conjTranspose, hu, Matrix.one_mul]

theorem finitePart_rationalPointsToAdelic_eq (γ : GL (Fin D.N) D.K) : adelicFinitePart D (rationalPointsToAdelic D γ) = iK D γ :=
  Units.ext (Matrix.ext fun a b => rfl)

theorem finitePart_eq_of_isFinPartA (u : FiniteAdelicGL₁₁ D) (h : RamanujanSelberg.G D.K D.N) (hh : IsFinPartA D u h) : adelicFinitePart D h = u :=
  Units.ext (Matrix.ext fun a b => (hh a b).2)

theorem finitePart_eq_one_of_isInfK (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (h : RamanujanSelberg.G D.K D.N) (hh : IsInfK D j κ h) : adelicFinitePart D h = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show (h.val a b).2 = _
  rw [hh.1 a b, Units.val_one, Matrix.one_apply]

theorem finitePart_archExp_eq_one (Y : RealLieAlgebraCoordinates D j) : adelicFinitePart D (ex D j Y) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show ((ex D j Y).val a b).2 = _
  rw [(ex_spec D j Y).1 a b, Units.val_one, Matrix.one_apply]

theorem ent_mul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {F G : X → Matrix (Fin m) (Fin m) ℂ}
    (hF : ∀ a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => F x a b)
    (hG : ∀ a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => G x a b) (a b : Fin m) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => (F x * G x) a b := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hF a k).mul (hG k b)

theorem contDiff_conjTranspose_entry {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {F : X → Matrix (Fin m) (Fin m) ℂ}
    (hF : ∀ a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => F x a b) (a b : Fin m) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => (F x)ᴴ a b := by
  simp only [conjTranspose_apply, RCLike.star_def]
  exact Complex.conjCLE.contDiff.comp (hF b a)

set_option maxHeartbeats 800000 in
theorem contDiff_Pm_mul_ex (x : RamanujanSelberg.G D.K D.N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : RealLieAlgebraCoordinates D j => HermitianInvariantCoordinates D j (x * ex D j Y)) := by
  have hE : ∀ (t : EmbeddingsInPhi D j) a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun Y : RealLieAlgebraCoordinates D j => ((twistedInfiniteCoordinate D j t.1 (ex D j Y) : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) a b := by
    intro t a b
    have e : ∀ Y : RealLieAlgebraCoordinates D j, ((twistedInfiniteCoordinate D j t.1 (ex D j Y) : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) =
        NormedSpace.exp (Matrix.of (Y t)) := by
      intro Y; rw [(ex_spec D j Y).2 t.1]; simp only [rl, dif_pos t.2]
    simp_rw [e]
    exact exp_ent_smooth (⟨⟨fun Y : RealLieAlgebraCoordinates D j => Matrix.of (Y t), fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
      RealLieAlgebraCoordinates D j →ₗ[ℝ] Matrix (Fin D.N) (Fin D.N) ℂ) a b
  have hC : ∀ (t : EmbeddingsInPhi D j) a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun Y : RealLieAlgebraCoordinates D j => ((twistedInfiniteCoordinate D j t.1 (x * ex D j Y) : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) a b := by
    intro t a b
    simp only [twistedCoord_map_mul, Units.val_mul]
    exact ent_mul (F := fun _ => ((twistedInfiniteCoordinate D j t.1 x : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ))
      (fun _ _ => contDiff_const) (hE t) a b
  refine contDiff_pi.2 fun t => contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  have h1 := ent_mul (F := fun Y : RealLieAlgebraCoordinates D j => ((twistedInfiniteCoordinate D j t.1 (x * ex D j Y) : GL (Fin D.N) ℂ) :
      Matrix (Fin D.N) (Fin D.N) ℂ) * Matrix.of (identityMatrixTuple D j t))
    (G := fun Y : RealLieAlgebraCoordinates D j => (((twistedInfiniteCoordinate D j t.1 (x * ex D j Y) : GL (Fin D.N) ℂ) :
      Matrix (Fin D.N) (Fin D.N) ℂ))ᴴ)
    (ent_mul (F := fun Y : RealLieAlgebraCoordinates D j => ((twistedInfiniteCoordinate D j t.1 (x * ex D j Y) : GL (Fin D.N) ℂ) :
      Matrix (Fin D.N) (Fin D.N) ℂ)) (G := fun _ => Matrix.of (identityMatrixTuple D j t)) (hC t) (fun _ _ => contDiff_const))
    (contDiff_conjTranspose_entry (hC t)) a b
  exact h1

end ArtinGaloisProofs.DeRhamCutoffFunction
