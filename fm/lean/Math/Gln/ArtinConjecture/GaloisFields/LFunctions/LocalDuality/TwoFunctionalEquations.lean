import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalDuality.MatrixFourierInversion
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorComparison.FamilyFactors
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical Topology
noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace
namespace ArtinGaloisProofs.MatrixDoubleTransform
open ArtinGaloisProofs.LaurentPolynomialValue (P mu localFieldBorelSpace borelSpaceGroup Hyp ev evL evL_eq_ev isI_unique₂ of_quot ev_uniq)
variable {x : LF} {n : ℕ} {L : LL} {σ τ : Irr x n} {B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ} {μ : Measure (x.G n)} {Φ : x.W}

theorem dia_neg_one : RamanujanSelberg.blockScalarDiagonal n (-1 : x.Kˣ) = (-1 : x.G n) := by
  apply Units.ext
  ext i j
  by_cases h : i = j <;> simp [RamanujanSelberg.blockScalarDiagonal, h]

theorem godementJacquetZeta_neg (hμ : μ.IsHaarMeasure) {ω : x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω) (φ : Fn x n) (a : σ.V) (b : τ.V) (s : ℂ) :
    godementJacquetZeta₂ μ (fun l => φ (-l)) (fun g => B (σ.π g a) b) s = (ω (-1) : ℂ) * godementJacquetZeta₂ μ φ (fun g => B (σ.π g a) b) s := by
  unfold godementJacquetZeta₂
  rw [← integral_mul_left_eq_self _ (-1 : x.G n), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have e1 : ((-1 : x.G n) * g).val = -g.val := by simp
  have e2 : ‖((-1 : x.G n) * g).val.det‖ = ‖g.val.det‖ := by rw [e1, Matrix.det_neg]; simp
  have e3 : σ.π ((-1 : x.G n) * g) a = (ω (-1) : ℂ) • σ.π g a := by
    rw [map_mul, Module.End.mul_apply, ← dia_neg_one, hω]
  show φ (-((-1 : x.G n) * g).val) * B (σ.π ((-1 : x.G n) * g) a) b * _ = _
  rw [e2, e3, e1, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show φ (- -g.val) = φ g.val by rw [neg_neg]]
  ring

theorem flip_hyp (H : Hyp L x n σ τ B μ Φ) (hτ : τ.Generic) : Hyp L x n τ σ B.flip μ Φ where
  llc := H.llc
  gj := H.gj
  pos := H.pos
  gen := hτ
  haar := H.haar
  ne := fun h => H.ne (by rw [← LinearMap.flip_flip B, h]; rfl)
  inv g a b := H.inv g b a
  dg := H.dg

theorem ex_ne (H : Hyp L x n σ τ B μ Φ) (D : Ms x) (s : ℂ) :
    ∃ φ a b E, IsSchwartzVanishingIf false φ ∧ IsZetaMatrixCoefficient L μ Φ B φ a b E ∧ ev x E s ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨Ψ, hΨ, hq⟩ := (H.gj L x n σ τ B μ Φ H.pos H.gen H.haar H.ne H.inv H.dg D _ H.dual).1
  have h : ∃ E, Far (fun z => Ψ z * (L.r x n σ).WeilDeligneLFactorInv Φ z) (ev x E) ∧ ev x E s = 0 := by
    clear hq
    induction hΨ using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨-, ⟨a, b, φ, hφ, rfl⟩, rfl⟩ := hf
      obtain ⟨E, hE, -⟩ := H.exI hφ a b
      exact ⟨E, hE, hno φ a b E hφ hE⟩
    | zero => exact ⟨0, ⟨0, fun z _ => by simp [ArtinGaloisProofs.LaurentPolynomialValue.ev]⟩, by simp [ArtinGaloisProofs.LaurentPolynomialValue.ev]⟩
    | add f g _ _ hf hg =>
      obtain ⟨E, ⟨c, hc⟩, h0⟩ := hf
      obtain ⟨E', ⟨c', hc'⟩, h0'⟩ := hg
      refine ⟨E + E', ⟨max c c', fun z hz => ?_⟩, ?_⟩
      · show (f z + g z) * _ = _
        rw [add_mul, show f z * _ = _ from hc z ((le_max_left _ _).trans_lt hz), show g z * _ = _ from hc' z ((le_max_right _ _).trans_lt hz),
          ← evL_eq_ev, ← evL_eq_ev, ← evL_eq_ev, map_add]
      · rw [← evL_eq_ev, map_add, evL_eq_ev, evL_eq_ev, h0, h0', add_zero]
    | smul r f _ hf =>
      obtain ⟨E, ⟨c, hc⟩, h0⟩ := hf
      refine ⟨r • E, ⟨c, fun z hz => ?_⟩, ?_⟩
      · show (r * f z) * _ = _
        rw [mul_assoc, show f z * _ = _ from hc z hz, ← evL_eq_ev, ← evL_eq_ev, map_smul, smul_eq_mul]
      · rw [← evL_eq_ev, map_smul, evL_eq_ev, h0, smul_zero]
  obtain ⟨E, ⟨c, hc⟩, h0⟩ := h
  obtain ⟨E', hE', c', hc'⟩ := of_quot hq
  have : E = E' := ev_uniq ⟨max c c', fun z hz =>
    (hc z ((le_max_left _ _).trans_lt hz)).symm.trans (hc' z ((le_max_right _ _).trans_lt hz))⟩
  rw [this, hE'] at h0
  exact one_ne_zero h0

theorem eps_mul (H : Hyp L x n σ τ B μ Φ) (hτ : τ.Generic) (hd : LocalCorrespondence.DualWhittakerAndFourierClosed) (D : Ms x) {ω : x.Kˣ →* ℂˣ}
    (hω : σ.IsCentralCharacter ω) (s : ℂ) :
    (L.r x n σ).eps L.ε Φ D.ψ s * (L.r x n τ).eps L.ε Φ D.ψ (1 - s) = ω (-1) := by
  obtain ⟨φ, a, b, E₀, hφ, hE₀, hne⟩ := ex_ne H D s
  obtain ⟨E, E', hE, hE', h⟩ := H.fe D hφ a b
  obtain rfl := isI_unique₂ hE₀ hE
  obtain ⟨E₂, E₂', hE₂, hE₂', h'⟩ := (flip_hyp H hτ).fe D (ArtinGaloisProofs.z6conv.isSchwartzVanishing_godementJacquetFourier D hφ) b a
  obtain rfl := isI_unique₂ hE' hE₂
  have hneg : IsZetaMatrixCoefficient L μ Φ B (godementJacquetFourier D (godementJacquetFourier D φ)) a b ((ω (-1) : ℂ) • E₀) := by
    obtain ⟨c, hc⟩ := hE₀
    refine ⟨c, fun z hz => ?_⟩
    rw [show (godementJacquetFourier D (godementJacquetFourier D φ) : Fn x n) = fun l => φ (-l) from funext fun u => hat_hat D hd hφ u]
    refine (congrArg (· * (L.r x n σ).WeilDeligneLFactorInv Φ z) (godementJacquetZeta_neg H.haar hω φ a b z)).trans ?_
    simp only [mul_assoc, hc z hz]
    show _ * ev x E₀ z = ev x _ z
    rw [← evL_eq_ev, ← evL_eq_ev, map_smul, smul_eq_mul]
  have e : E₂' = (ω (-1) : ℂ) • E₀ := isI_unique₂ (B := B) hE₂' hneg
  have key := h' (1 - s)
  rw [sub_sub_cancel, e, ← evL_eq_ev, map_smul, evL_eq_ev, smul_eq_mul, h s] at key
  refine mul_right_cancel₀ hne ?_
  rw [key]
  ring

theorem tilde_ne {W : x.G n → ℂ} (h : W ≠ 0) : LocalCorrespondence.tilde W ≠ 0 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h
  let J : x.G n := GeneralLinearGroup.mkOfDetNeZero ((1 : Matrix (Fin n) (Fin n) x.K).submatrix Fin.rev id) (by
    rw [show (Fin.rev : Fin n → Fin n) = Fin.revPerm from rfl, Matrix.det_permute]; simp)
  have hJ : ∀ M : Matrix (Fin n) (Fin n) x.K, M.submatrix Fin.rev id = J.val * M := fun M => by
    ext i j; simp [J, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Matrix.one_apply]
  let k : x.G n := J⁻¹ * g
  let k' : x.G n := ⟨k⁻¹.valᵀ, k.valᵀ, by rw [← transpose_mul, k.mul_inv, transpose_one],
    by rw [← transpose_mul, k.inv_mul, transpose_one]⟩
  intro h0
  have e := congrFun h0 k'
  have hk : (k'⁻¹).valᵀ.submatrix Fin.rev id = g.val := by
    show (k.valᵀ)ᵀ.submatrix Fin.rev id = _
    rw [transpose_transpose, hJ, ← Units.val_mul, mul_inv_cancel_left]
  apply hg
  change LocalCorrespondence.ev W _ = 0 at e
  rw [hk, LocalCorrespondence.ev, dif_pos (show g.val.det ≠ 0 from (GeneralLinearGroup.det g).ne_zero)] at e
  rw [Pi.zero_apply, ← e]
  congr 1
  exact Units.ext rfl

theorem tilde_gen {σ' : Irr x n} (hg : σ.Generic)
    (h : ∀ ψ : AddChar x.K Circle, Continuous ψ → ψ ≠ 1 → ∀ W ∈ σ.Wh ψ, LocalCorrespondence.tilde W ∈ σ'.Wh ψ⁻¹) : σ'.Generic := by
  intro ψ hc hne
  have hc' : Continuous ⇑(ψ⁻¹) := by
    rw [show ⇑(ψ⁻¹) = fun a => ψ (-a) from funext fun a => AddChar.inv_apply ψ a]
    exact hc.comp continuous_neg
  have hne' : ψ⁻¹ ≠ 1 := fun h1 => hne (inv_eq_one.1 h1)
  obtain ⟨W, hW, hW0⟩ := hg ψ⁻¹ hc' hne'
  exact ⟨_, inv_inv ψ ▸ h ψ⁻¹ hc' hne' W hW, tilde_ne hW0⟩

end ArtinGaloisProofs.MatrixDoubleTransform
