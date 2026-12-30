import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.ComponentFan
import Gln.ArtinConjecture.GaloisFields.Topology.ComponentFans.LocallyFiniteFan
import Gln.ArtinConjecture.GaloisFields.Topology.TruncationTriangulation.OrientationInvariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OrderedFanOfComponentFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan ArtinGalois.FineOrderedFan
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem near_act (X : Setup K N) (ε : ℝ) (g : GL (Fin N) K) {x y : X.H} (h : Near X ε x y) :
    Near X ε (X.act g x) (X.act g y) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, fun σ => ?_⟩
  rw [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_act_eq₂, ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_act_eq₂]
  obtain ⟨h1, h2⟩ := h σ
  constructor
  · have := h1.mul_mul_conjTranspose_same (g.val.map σ.1)
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at this
  · have := h2.mul_mul_conjTranspose_same (g.val.map σ.1)
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at this

theorem tr_lift (X : Setup K N) {d : ℕ} (g : GL (Fin N) K) (s : Fin d → X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    tr X g (lift X s q) = lift X (fun i => X.act g (s i)) (iK K N g • q) := rfl

theorem tag_lift (X : Setup K N) {d : ℕ} (hd : 0 < d) (s : Fin d → X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    X.tag (lift X s q) = q := by
  simp [Setup.tag, hd, lift]

theorem tr_injective (X : Setup K N) {d : ℕ} (g : GL (Fin N) K) {a b : Fin d → X.Z} (h : tr X g a = tr X g b) :
    a = b := by
  have := congrArg (tr X g⁻¹) h
  rwa [ArtinGaloisProofs.z4comb.tr_inv_tr, ArtinGaloisProofs.z4comb.tr_inv_tr] at this

theorem lift_injective (X : Setup K N) {d : ℕ} {s s' : Fin d → X.H} {q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U}
    (h : lift X s q = lift X s' q) : s = s' :=
  funext fun i => congrArg Prod.fst (congrFun h i)

theorem face_tr (X : Setup K N) (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (g : GL (Fin N) K)
    (σ : Fin (Fintype.card X.ι) → X.Z) (k : Fin (Fintype.card X.ι - 1 + 1)) :
    face X e (tr X g σ) k = tr X g (face X e σ k) := rfl

theorem act_act_inv (X : Setup K N) (g : GL (Fin N) K) (y : X.H) : X.act g (X.act g⁻¹ y) = y := by
  rw [← ArtinGaloisProofs.StabilizerFiniteness.act_mul, mul_inv_cancel, ArtinGaloisProofs.StabilizerFiniteness.act_one]

theorem closure_openSimplexCone_tr (X : Setup K N) {d : ℕ} (g : GL (Fin N) K) {σ : Fin d → X.Z} {y : X.H}
    (h : y ∈ closure (X.openSimplexCone σ)) : X.act g y ∈ closure (X.openSimplexCone (tr X g σ)) :=
  map_mem_closure (ArtinGaloisProofs.StabilizerFiniteness.act_cont X g) h fun _ hw => ArtinGaloisProofs.z4comb.mem_openSimplexCone_tr X g hw

theorem closure_openSimplexCone_tr_inv (X : Setup K N) {d : ℕ} (g : GL (Fin N) K) {σ : Fin d → X.Z} {y : X.H}
    (h : y ∈ closure (X.openSimplexCone (tr X g σ))) : X.act g⁻¹ y ∈ closure (X.openSimplexCone σ) := by
  have := closure_openSimplexCone_tr X g⁻¹ h
  rwa [ArtinGaloisProofs.z4comb.tr_inv_tr] at this

theorem openSimplexCone_tr_inv (X : Setup K N) {d : ℕ} (g : GL (Fin N) K) {σ : Fin d → X.Z} {y : X.H}
    (h : y ∈ X.openSimplexCone (tr X g σ)) : X.act g⁻¹ y ∈ X.openSimplexCone σ := by
  have := ArtinGaloisProofs.z4comb.mem_openSimplexCone_tr X g⁻¹ h
  rwa [ArtinGaloisProofs.z4comb.tr_inv_tr] at this

end ArtinGaloisProofs.OrderedFanOfComponentFan
