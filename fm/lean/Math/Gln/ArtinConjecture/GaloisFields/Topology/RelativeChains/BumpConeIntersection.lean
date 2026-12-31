import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.WithoutConnectedness
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.RelativeCycle
import Gln.ArtinConjecture.GaloisFields.Assembly.FundamentalChain.FineChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.ShortLatticeVectorsNearPoint
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.v6_bump
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem hermitianMatrix_add (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b
  apply Complex.ext <;> simp [hm] <;> ring

theorem hermitianCoords_add (A B : Matrix (Fin N) (Fin N) ℂ) : un (A + B) = un A + un B := by
  funext a b
  simp [un]
  ring

theorem hermitianCoords_smul (r : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) : un ((r : ℂ) • A) = r • un A := by
  funext a b
  simp [un]
  ring

def actionLinearMap (X : Setup K N) (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H where
  toFun := X.act g
  map_add' x y := by
    funext σ
    simp only [Setup.act, Pi.add_apply, hermitianMatrix_add, Matrix.mul_add, Matrix.add_mul, hermitianCoords_add]
  map_smul' r x := by
    funext σ
    simp only [Setup.act, Pi.smul_apply, ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅, Matrix.mul_smul, Matrix.smul_mul, hermitianCoords_smul,
      RingHom.id_apply]

theorem act_sum (X : Setup K N) (g : GL (Fin N) K) {d : ℕ} (t : Fin d → ℝ) (x : Fin d → X.H) :
    X.act g (∑ i, t i • x i) = ∑ i, t i • X.act g (x i) := by
  show actionLinearMap X g _ = _
  rw [map_sum]
  simp only [map_smul]
  rfl

def Lin (X : Setup K N) {d : ℕ} (σ : Fin d → X.Z) (t : Fin d → ℝ) : X.H := ∑ i, t i • (σ i).1

def ev (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (y : X.H) : Fin (Fintype.card X.ι) → ℝ :=
  fun i => y (o i).1 (o i).2.1 (o i).2.2

def Mat (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (σ : Fin (Fintype.card X.ι) → X.Z) :
    Matrix (Fin (Fintype.card X.ι)) (Fin (Fintype.card X.ι)) ℝ :=
  Matrix.of fun i j => (σ j).1 (o i).1 (o i).2.1 (o i).2.2

def co (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (σ : Fin (Fintype.card X.ι) → X.Z) (y : X.H) :
    Fin (Fintype.card X.ι) → ℝ := (Mat X o σ)⁻¹ *ᵥ ev X o y

section lin
variable (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (σ : Fin (Fintype.card X.ι) → X.Z)

theorem ev_Lin (t : Fin (Fintype.card X.ι) → ℝ) : ev X o (Lin X σ t) = Mat X o σ *ᵥ t := by
  funext i
  simp [ev, Lin, Mat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem det_ne (h : X.orient o σ ≠ 0) : (Mat X o σ).det ≠ 0 := by
  intro h0
  apply h
  unfold Setup.orient
  have e : Matrix.det (Matrix.of fun i j : Fin (Fintype.card X.ι) => (σ j).1 (o i).1 (o i).2.1 (o i).2.2) = 0 := h0
  rw [e]
  simp

theorem ev_inj {y y' : X.H} (h : ev X o y = ev X o y') : y = y' := by
  funext φ a b
  have := congrFun h (o.symm (φ, a, b))
  simpa [ev] using this

theorem co_Lin (h : X.orient o σ ≠ 0) (t : Fin (Fintype.card X.ι) → ℝ) : co X o σ (Lin X σ t) = t := by
  rw [co, ev_Lin, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_ne X o σ h)),
    Matrix.one_mulVec]

theorem Lin_co (h : X.orient o σ ≠ 0) (y : X.H) : Lin X σ (co X o σ y) = y := by
  apply ev_inj X o
  rw [ev_Lin, co, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne X o σ h)),
    Matrix.one_mulVec]

theorem ev_cont : Continuous (ev X o) := by
  unfold ev
  fun_prop

theorem co_cont : Continuous (co X o σ) :=
  Continuous.matrix_mulVec continuous_const (ev_cont X o)

theorem Lin_cont {d : ℕ} (τ : Fin d → X.Z) : Continuous (Lin X τ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

end lin

theorem mk_mul' (X : Setup K N) (g : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    (((iK K N g * q.out : FiniteAdelicGeneralLinear₂ K N)) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = iK K N g • q := by
  conv_rhs => rw [← QuotientGroup.out_eq' q, MulAction.Quotient.smul_mk, smul_eq_mul]

theorem short_vertexAction (X : Setup K N) (hS : X.Std) {c : ℝ} (g : GL (Fin N) K) {z : X.Z} (h : X.Short c z) :
    X.Short c (X.vertexAction₂ g z) := by
  obtain ⟨v, hv0, hl, hn⟩ := h
  refine ⟨g.val *ᵥ v, fun h0 => hv0 ?_, ?_, ?_⟩
  · have : (g⁻¹).val *ᵥ (g.val *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← this, h0, Matrix.mulVec_zero]
  · have := ArtinGaloisProofs.ShortLatticeVectorLengths.inLat_act X hS g z.2.out (v := v) (by rwa [QuotientGroup.out_eq'])
    rwa [mk_mul'] at this
  · have := ArtinGaloisProofs.ShortLatticeVectorLengths.scaleFreeLength_act X g z.1 z.2.out v
    rw [mk_mul', QuotientGroup.out_eq'] at this
    show X.scaleFreeLength (X.act g z.1, iK K N g • z.2) (g.val *ᵥ v) < c
    rw [this]; exact hn

section tf
variable {X : Setup K N} {o : Fin (Fintype.card X.ι) ≃ X.ι} {ε : ℝ} {T : Set (Fin (Fintype.card X.ι) → X.Z)}

theorem snd_eq (hT : ArtinGalois.SmallRelativeCycleSubdivision.InvariantTypedFan X o ε T) (hpos : 0 < Fintype.card X.ι) {τ : Fin (Fintype.card X.ι) → X.Z}
    (hτ : τ ∈ T) (i : Fin (Fintype.card X.ι)) : (τ i).2 = X.tag τ := by
  rw [Setup.tag, dif_pos hpos]
  exact (hT.fine τ hτ).2.1 i _

theorem lift_eq (hT : ArtinGalois.SmallRelativeCycleSubdivision.InvariantTypedFan X o ε T) (hpos : 0 < Fintype.card X.ι) {τ : Fin (Fintype.card X.ι) → X.Z}
    (hτ : τ ∈ T) : ArtinGalois.FineOrderedFan.lift X (fun i => (τ i).1) (X.tag τ) = τ :=
  funext fun i => Prod.ext rfl (snd_eq hT hpos hτ i).symm

theorem faceToFace_unique (hT : ArtinGalois.SmallRelativeCycleSubdivision.InvariantTypedFan X o ε T) (hpos : 0 < Fintype.card X.ι) {τ τ' : Fin (Fintype.card X.ι) → X.Z}
    (hτ : τ ∈ T) (hτ' : τ' ∈ T) (htag : X.tag τ = X.tag τ') {t t' : Fin (Fintype.card X.ι) → ℝ}
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, 0 < t' i) (h : Lin X τ t = Lin X τ' t') : t = t' ∧ τ = τ' := by
  have m1 : (fun i => (τ i).1) ∈ {s : Fin (Fintype.card X.ι) → X.H | ArtinGalois.FineOrderedFan.lift X s (X.tag τ) ∈ T} := by
    show ArtinGalois.FineOrderedFan.lift X (fun i => (τ i).1) (X.tag τ) ∈ T
    rw [lift_eq hT hpos hτ]; exact hτ
  have m2 : (fun i => (τ' i).1) ∈ {s : Fin (Fintype.card X.ι) → X.H | ArtinGalois.FineOrderedFan.lift X s (X.tag τ) ∈ T} := by
    show ArtinGalois.FineOrderedFan.lift X (fun i => (τ' i).1) (X.tag τ) ∈ T
    rw [htag, lift_eq hT hpos hτ']; exact hτ'
  have hF := hT.f2f (X.tag τ) _ m1 _ m2 t t' ht (fun i => (ht' i).le) h
  refine ⟨funext fun i => (hF i).1, funext fun i => Prod.ext ?_ ?_⟩
  · exact (hF i).2 (by rw [(hF i).1]; exact (ht' i).ne')
  · rw [snd_eq hT hpos hτ, snd_eq hT hpos hτ', htag]

end tf
end ArtinGaloisProofs.v6_bump
