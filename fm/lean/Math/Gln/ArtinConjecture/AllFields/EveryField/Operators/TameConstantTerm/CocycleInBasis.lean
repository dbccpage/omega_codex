import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Operator.KernelCochain
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]

namespace Tm
open ArtinSoluble.C.Rec (M)
open ArtinSoluble.L.Op (subs Frame)
open ArtinSoluble.L.Op.ZetaOperatorConstruction (ex wt coe_wt ex_eq exists_rep)
variable {J J' : Type}

def val (t : M p J) : (Pole p J → Witt p) →ₗ[Witt p] ℂ_[p] where
  toFun D := M.pair (fun α => D α) t
  map_add' D D' := (tsum_congr fun _ => add_mul _ _ _).trans
    ((ArtinSoluble.L.Op.Ker.hasSum_pair (fun α => (D α).2) t).add (ArtinSoluble.L.Op.Ker.hasSum_pair (fun α => (D' α).2) t)).tsum_eq
  map_smul' c _ := (tsum_congr fun _ => mul_assoc c.1 _ _).trans tsum_mul_left

theorem exists_val (D : Pole p J → Witt p) : ∃ L : M p J →L[ℂ_[p]] ℂ_[p], ∀ t, val t D = L t :=
  (ArtinSoluble.L.Op.Ker.exists_pair fun α => (D α).2).imp fun _ => congrFun

theorem val_single (D : Pole p J → Witt p) (α) : val (.single α) D = D α := by simp [val, M.pair, ArtinSoluble.C.Rec.Symb.single_apply]

theorem val_ext {D D' : Pole p J → Witt p} (h : ∀ t, val t D = val t D') : D = D' :=
  funext fun α => Subtype.ext (by simpa only [val_single] using h (.single α))

variable [Fintype J] [DecidableEq J]

theorem val_wt {B : Matrix J J (ArtinSoluble.L.Loc.Q2 p)} {μ} (h : ∀ α, μ α ∈ Witt p) (hB : IsUnit B) (t) : val t (wt 𝔈 B μ) = M.pair μ (𝔈.pull B t) := by
  obtain ⟨L, e⟩ := ArtinSoluble.L.Op.Ker.exists_pair h
  rw [e]
  refine (tsum_congr fun α => ?_).trans ((ArtinSoluble.C.Rec.Symb.hasSum_single t).mapL (L ∘L 𝔈.pull B)).tsum_eq
  simp only [coe_wt h hB, e, map_smul]; exact mul_comm _ _

variable (X : Frame Q K 𝒦) (F)

abbrev lo (v : P) : K →+* 𝒦 v := (X.π v).comp (algebraMap K _)

def cv : SquareMatrix₁₃ N K →ₛₗ[Q.e] Idx F N → ArtinSoluble.L.Loc.Q2 p where
  toFun l i := (F i.1).vec (l.map (lo X i.1)) i.2
  map_add' _ _ := funext fun _ => by simp only [Model.vec, map_apply, Matrix.add_apply, map_add, Pi.add_apply]
  map_smul' x l := funext fun i => by
    have e : lo X i.1 (algebraMap k K x) = IntermediateField.inclusion (F i.1).le (Q.e x) := Subtype.ext ((X.base _ x).trans (Q.coe_e x).symm)
    rw [Model.vec, map_apply, Matrix.smul_apply, Algebra.smul_def, RingHom.map_mul, e, Model.repr_inclusion_mul]; rfl

def mx {V R : Type} (f : V → J' → R) (B : J → V) : Matrix J' J R := .of fun i j => f (B j) i

section
variable {V R : Type} [AddCommGroup V] [Module k V] [CommRing R] {σ : k →+* R} (f : V →ₛₗ[σ] J' → R) (B : Module.Basis J k V)

theorem matrixInBasis_mulVec (c) : mx f B *ᵥ σ ∘ c = f (B.equivFun.symm c) := by ext i; simp [mx, mulVec, dotProduct, mul_comm]

theorem matrixInBasis_mul_toMatrix {J'' : Type} (B' : J'' → V) : mx f B * (B.toMatrix B').map σ = mx f B' := by
  ext i j; exact (congrFun (matrixInBasis_mulVec f B (B.equivFun (B' j))) i).trans (by rw [LinearEquiv.symm_apply_apply]; rfl)

theorem ext_rat (σ : k →+* R) {A A' : Matrix J' J R} (h : ∀ c : J → k, A *ᵥ σ ∘ c = A' *ᵥ σ ∘ c) : A = A' := by
  ext i j; simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (h (Pi.single j 1)) i

theorem map_mulVec' (σ : k →+* R) (A : Matrix J' J k) (c) : A.map σ *ᵥ σ ∘ c = σ ∘ (A *ᵥ c) := funext fun i => (σ.map_mulVec A c i).symm
end

theorem isUnit_matrixInBasis_coordVector (B : Module.Basis (Idx F N) k (SquareMatrix₁₃ N K)) : IsUnit (mx (cv F X) B) := by
  refine (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun d => ?_)
  obtain ⟨y, y0, e⟩ := exists_vecMul_eq_zero_iff.2 d
  refine y0 (funext fun ⟨v, i, r, c⟩ => ?_)
  have := ArtinSoluble.L.Op.ZetaOperatorExistence.forms_eq_zero (L := fun v => 𝒦 v) (lo X) Q.j X.emb X.j_emb
    (fun v => ∑ i, (y ⟨v, i, r, c⟩).1 • (ArtinSoluble.L.Loc.Q2 p).val.toLinearMap ∘ₗ LinearMap.proj i ∘ₗ (F v).repr.toLinearMap) (fun x => by
      have h : y ⬝ᵥ mx (cv F X) B *ᵥ Q.e ∘ B.equivFun (single r c x) = 0 := by rw [dotProduct_mulVec, e, zero_dotProduct]
      have k (v i) : ∑ s, y ⟨v, i, s⟩ * cv F X (single r c x) ⟨v, i, s⟩ = y ⟨v, i, r, c⟩ * (F v).repr (lo X v x) i := by
        rw [Fintype.sum_eq_single (r, c) fun s n => ?_] <;> simp only [cv, LinearMap.coe_mk, AddHom.coe_mk, Model.vec, map_apply, single_apply_same]
        rw [single_apply_of_ne _ _ _ _ _ fun h => n (Prod.ext h.1 h.2 : (r, c) = s).symm, RingHom.map_zero, LinearEquiv.map_zero]; exact mul_zero _
      rw [matrixInBasis_mulVec, LinearEquiv.symm_apply_apply] at h
      simp only [dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type (α₂ := Fin N × Fin N), k] at h
      simpa using congrArg (ArtinSoluble.L.Loc.Q2 p).val h) v
  simpa [Model.repr_b, apply_ite Subtype.val] using LinearMap.congr_fun this ((F v).b i)

theorem mulMat_mulVec_coordVector (g h : GeneralLinearOver K N) (l) : X.mulMat F (rat g) (rat h) *ᵥ cv F X l = cv F X (g.val * l * h.val) := funext fun ⟨v, i⟩ => by
  rw [mulVec, dotProduct, Fintype.sum_sigma, Frame.mulMat, Fintype.sum_eq_single v fun w n =>
    Finset.sum_eq_zero fun _ _ => by rw [blockDiagonal'_apply_ne _ _ _ n.symm, zero_mul]]
  simp only [blockDiagonal'_apply_eq]
  change _ = (F v).vec (Matrix.map _ (lo X v)) i
  rw [Matrix.map_mul, Matrix.map_mul, ← Model.mulMat_vec]; rfl

include X in
variable (N) in
theorem nonempty_idx : Nonempty (Idx F N) := ⟨⟨(X.emb.symm (Classical.arbitrary _)).1, 0, 0, 0⟩⟩

include X in
theorem finrank_k : Module.finrank k K = ∑ v, (F v).a := by
  have {K : Type} [Field K] [NumberField K] [Algebra k K] := Module.finrank_mul_finrank ℚ k K
  have := (this (K := K)).trans (X.finrank_eq F)
  rw [Q.rank] at this; omega

variable {F} (𝔰 : Stage Q K F) {t : List (MatrixSiteVertex k K N)}

theorem val_act (γ) (D : Dual F N) (t) : val t (𝔰.act γ D) = val (𝔈.pull (𝔰.X.mulMat F (rat γ.2) (rat γ.1⁻¹)) t) D :=
  val_wt (fun α => (D α).2) (𝔰.X.isUnit_mulMat ..) t

def vx (B : Module.Basis J k (SquareMatrix₁₃ N K)) (g : GeneralLinearOver K N × GeneralLinearOver K N → GL J k) (v : MatrixSiteVertex k K N) : ArtinSoluble.L.Op.FramedVertex k J := ⟨g v.1, v.2.map B.equivFun.toLinearMap⟩

theorem good_map_vertex_basis {A : Type} [AddCommGroup A] {𝔠 : ArtinSoluble.L.Op.Cut p} {φ : SquareMatrix₁₃ N K → A} (h : Good 𝔠 (subs Prod.snd t) φ) (B : Module.Basis J k (SquareMatrix₁₃ N K)) (g) :
    Good 𝔠 (subs ArtinSoluble.L.Op.FramedVertex.U (t.map (vx B g))) (φ ∘ B.equivFun.symm) := by
  rw [ArtinSoluble.L.Op.Ker.subs_map_eq_subs_comp]
  simpa only [subs, Set.image_image, vx, Submodule.map_equiv_eq_comap_symm] using h.comp B.equivFun.symm

variable (N) in
theorem isK : Q.IsKernel 𝔰.cut 𝔰.μ (𝔰.κ N) := 𝔰.isKernel N (NeZero.ne N)

theorem curveCocycle_eq {φ} (h : Good 𝔰.cut (subs Prod.snd t) φ) :
    𝔰.curveCocycle t φ = ex 𝔈 𝔰.cut (mx (cv F 𝔰.X) (𝔰.basis N)) (𝔰.κ N) (t.map (vx (𝔰.basis N) (𝔰.ρ N))) (φ ∘ (𝔰.basis N).equivFun.symm) := by
  obtain ⟨n, ψ, r, g, e⟩ := h.exists_sum (by simpa using (ArtinSoluble.L.Op.Ker.isUnit_witt 𝔰.coprime).unit.mulLeft_bijective)
  simp only [zsmul_eq_mul] at e
  obtain rfl := funext e
  have u := isUnit_matrixInBasis_coordVector F 𝔰.X (𝔰.basis N)
  refine funext fun α => (ArtinSoluble.L.Op.extend_eq (fun φ ψ a b => ?_) g r).trans (ex_eq (isK N 𝔰).1 u (fun i => good_map_vertex_basis (g i) _ _) r α).symm
  exact (congrArg (wt 𝔈 (𝔰.chart N) · α) ((isK N 𝔰).add _ _ _ (good_map_vertex_basis a (𝔰.basis N) (𝔰.ρ N)) (good_map_vertex_basis b _ _))).trans
    ((ArtinSoluble.L.Op.ZetaOperatorConstruction.wtHom Q u α).map_add (.mk _ ((isK N 𝔰).witt _ _)) (.mk _ ((isK N 𝔰).witt _ _)))

theorem curveCocycle_basis (B : Module.Basis (Idx F N) k (SquareMatrix₁₃ N K)) : ∃ (ρ : GeneralLinearOver K N × GeneralLinearOver K N →* GL (Idx F N) k) (g : _),
    (∀ γ l, (ρ γ).val *ᵥ B.equivFun l = B.equivFun (γ.2.val * l * γ.1⁻¹.val)) ∧ ∀ t φ, Good 𝔰.cut (subs Prod.snd t) φ →
      𝔰.curveCocycle t φ = ex 𝔈 𝔰.cut (mx (cv F 𝔰.X) B) (𝔰.κ N) (t.map (vx B (ρ · * g))) (φ ∘ B.equivFun.symm) := by
  let C : GL (Idx F N) k := ⟨(𝔰.basis N).toMatrix B, B.toMatrix (𝔰.basis N), Module.Basis.toMatrix_mul_toMatrix_flip .., Module.Basis.toMatrix_mul_toMatrix_flip ..⟩
  have e (l) : C.val *ᵥ B.equivFun l = (𝔰.basis N).equivFun l := B.toMatrix_mulVec_repr _ l
  have e' (l) : C⁻¹.val *ᵥ (𝔰.basis N).equivFun l = B.equivFun l := (𝔰.basis N).toMatrix_mulVec_repr _ l
  refine ⟨(MulAut.conj C).symm.toMonoidHom.comp (𝔰.ρ N), C⁻¹, fun γ l => ?_, fun t φ h => funext fun α => ?_⟩
  · change (C⁻¹.val * (𝔰.ρ N γ).val * C.val) *ᵥ _ = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, e, 𝔰.ρ_eq, e']
  have v : t.map (vx (𝔰.basis N) (𝔰.ρ N)) = (t.map (vx B fun γ => C⁻¹ * 𝔰.ρ N γ * C * C⁻¹)).map (C • ·) := by
    rw [List.map_map]
    refine List.map_congr_left fun v _ => ArtinSoluble.L.Op.FramedVertex.ext (show _ = C * _ by simp [vx]) (.trans ?_ (Submodule.map_comp ..))
    exact congrArg (v.2.map ·) (LinearMap.ext fun l => (e l).symm)
  have g := good_map_vertex_basis h (𝔰.basis N) (𝔰.ρ N)
  rw [v] at g
  rw [curveCocycle_eq 𝔰 h, v, ArtinSoluble.L.Op.ZetaOperatorConstruction.ex_smul (isK N 𝔰).1 (isUnit_matrixInBasis_coordVector ..) C g, matrixInBasis_mul_toMatrix]
  refine congrArg (ex 𝔈 _ _ _ _ · α) (funext (B.equivFun.surjective.forall.2 fun l => ?_))
  simp only [e, Function.comp_apply, LinearEquiv.symm_apply_apply]

theorem val_ex {𝔠 : ArtinSoluble.L.Op.Cut p} {d κ} (h : Q.IsCochain (J := J) 𝔠 d κ) {B} (hB : IsUnit B) {I : Type} [Fintype I] {τ} {ψ : I → (J → k) → ℤ}
    (g : ∀ i, Good 𝔠 (subs ArtinSoluble.L.Op.FramedVertex.U τ) (ψ i)) (r : I → Witt p) (t) :
    val t (ex 𝔈 𝔠 B κ τ fun x => ∑ i, (ψ i x : Witt p) * r i) = ∑ i, r i * M.pair (κ τ (ψ i)) (𝔈.pull B t) := by
  have : (ex 𝔈 𝔠 B κ τ fun x => ∑ i, (ψ i x : Witt p) * r i) = ∑ i, r i • wt 𝔈 B (κ τ (ψ i)) := funext fun α => by
    rw [ex_eq h hB g]; simp [mul_comm]
  simp only [this, map_sum, map_smul, val_wt (h.witt _ _) hB]; rfl

end ArtinAllFields.EF.Op.Tm
