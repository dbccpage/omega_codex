import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Operators.Commutation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.Ops
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} {Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)}
variable {p : ℕ} [Fact p.Prime] {dξ : ℕ} (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p))

theorem AJ_right_equivariant {w : Pl k} {hw : w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) {t : GLv (Fin (2 * n + 1)) w}
    {J : Finset (GLv (Fin (2 * n + 1)) w)} (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) t J)
    (S : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (f : VectorValuedFunctionSpace k n p dξ)
    (hS1 : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), unitaryElementAtSplitPlace Z w hw x ∈ S) (hS2 : ∀ u ∈ S, prW w u.1 ∈ Z.K w)
    (hf : ∀ u ∈ S, ∀ g, f (g * u) = ξ u⁻¹ *ᵥ f g) {u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hu : u ∈ S) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    UnscaledHeckeOperator ξ hw J f (g * u) = ξ u⁻¹ *ᵥ UnscaledHeckeOperator ξ hw J f g := by
  set x := Z.gl hw (prW w u.1) with hx
  have hxK : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := (Z.K_spl w hw _).1 (hS2 u hu)
  obtain ⟨h, h1, h2, eu⟩ := D.c5 u
  rw [← hx] at eu
  have hhS : h ∈ S := by
    have := mul_mem (inv_mem (hS1 x hxK)) hu
    rwa [eu, inv_mul_cancel_left] at this
  have hh1 : prW w (h⁻¹).1 = 1 := by rw [Subgroup.coe_inv, map_inv, h1, inv_one]
  have hh2 : prW (cP w) (h⁻¹).1 = 1 := by rw [Subgroup.coe_inv, map_inv, h2, inv_one]
  let Φ : GLv (Fin (2 * n + 1)) w → Fin dξ → AutomorphyLiftingStatement.Ql p := fun y => ξ (unitaryElementAtSplitPlace Z w hw y) *ᵥ f (g * unitaryElementAtSplitPlace Z w hw y)
  have hΦ : ∀ y a, a ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) → Φ (y * a) = Φ y := by
    intro y a ha
    simp only [Φ, D.c3, ← mul_assoc, hf _ (hS1 a ha), map_mul, Matrix.mulVec_mulVec]
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have hperm := DefiniteUnitaryGroup.reps_perm hJ Φ hΦ hxK
  have hterm : ∀ c, ξ (unitaryElementAtSplitPlace Z w hw c) *ᵥ f (g * u * unitaryElementAtSplitPlace Z w hw c) = ξ u⁻¹ *ᵥ Φ (x * c) := by
    intro c
    have e1 : g * u * unitaryElementAtSplitPlace Z w hw c = g * unitaryElementAtSplitPlace Z w hw (x * c) * h := by
      have := D.c6 c h h1 h2
      rw [eu, D.c3, show g * (unitaryElementAtSplitPlace Z w hw x * h) * unitaryElementAtSplitPlace Z w hw c = g * unitaryElementAtSplitPlace Z w hw x * (h * unitaryElementAtSplitPlace Z w hw c) by group,
        ← this]
      group
    have e2 : u⁻¹ * unitaryElementAtSplitPlace Z w hw (x * c) = h⁻¹ * unitaryElementAtSplitPlace Z w hw c := by rw [eu, D.c3]; group
    have e3 : unitaryElementAtSplitPlace Z w hw c * h⁻¹ = h⁻¹ * unitaryElementAtSplitPlace Z w hw c := D.c6 c h⁻¹ hh1 hh2
    simp only [Φ]
    rw [e1, hf h hhS, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul, e3, ← e2]
  show ∑ c ∈ J, _ = ξ u⁻¹ *ᵥ ∑ c ∈ J, _
  rw [Finset.sum_congr rfl fun c _ => hterm c, ← Matrix.mulVec_sum, hperm]

theorem fix_of_form {w₁ : Pl k} {h₁ : w₁ ∉ Z.SB} {w : Pl k} {hw : w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) (e1 : w ≠ w₁)
    (e2 : w ≠ cP w₁) {f : VectorValuedFunctionSpace k n p dξ} (hf : IsPadicFormOfLevel Z w₁ h₁ ξ f) :
    f ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (localTranslationAction ξ D) := by
  rintro ⟨a, ha⟩
  funext g
  show ξ (unitaryElementAtSplitPlace Z w hw a) *ᵥ f (g * unitaryElementAtSplitPlace Z w hw a) = f g
  rw [hf.2 _ (D.level_unitaryElementAtSplitPlace w₁ h₁ e1 e2 ha), Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]

def unitaryElementAtSplitPlaceHom {w : Pl k} {hw : w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) : GLv (Fin (2 * n + 1)) w →* FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) where
  toFun := unitaryElementAtSplitPlace Z w hw
  map_one' := D.one
  map_mul' := D.c3

def th {w : Pl k} {hw : w ∉ Z.SB} {hw' : cP w ∉ Z.SB} (D' : IsLocalCosetDecomposition Z (cP w) hw') :
    GLv (Fin (2 * n + 1)) (cP w) →* GLv (Fin (2 * n + 1)) w :=
  (Z.gl hw).comp ((prW w).comp ((UnitarySubgroupOfUnits _).subtype.comp (unitaryElementAtSplitPlaceHom D')))

theorem th_apply {w : Pl k} {hw : w ∉ Z.SB} {hw' : cP w ∉ Z.SB} (D' : IsLocalCosetDecomposition Z (cP w) hw') (x) :
    th (hw := hw) D' x = Z.gl hw (prW w (unitaryElementAtSplitPlace Z (cP w) hw' x).1) := rfl

theorem th_inj {w : Pl k} {hw : w ∉ Z.SB} {hw' : cP w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) (D' : IsLocalCosetDecomposition Z (cP w) hw') :
    Function.Injective (th (hw := hw) D') := by
  intro x y e
  have := congrArg (unitaryElementAtSplitPlace Z w hw) e
  rw [th_apply, th_apply, ← unitaryElementAtSplitPlace_conjPlace D D', ← unitaryElementAtSplitPlace_conjPlace D D'] at this
  rw [← D'.c1 x, ← D'.c1 y, this]

theorem th_map {w : Pl k} {hw : w ∉ Z.SB} {hw' : cP w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) (D' : IsLocalCosetDecomposition Z (cP w) hw') :
    (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * n + 1))).map (th (hw := hw) D') = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine (D.c4 _).1 ?_
    rw [th_apply, ← unitaryElementAtSplitPlace_conjPlace D D']
    have := unitary_integral_conjPlace_iff Z (unitaryElementAtSplitPlace Z (cP w) hw' x) (cP w)
    rw [UnitaryBaseChange.LocB.conjPlace_conjPlace_eq_self] at this
    exact this.2 ((D'.c4 x).2 hx)
  · intro hy
    set x := Z.gl hw' (prW (cP w) (unitaryElementAtSplitPlace Z w hw y).1) with hxd
    have ex : unitaryElementAtSplitPlace Z (cP w) hw' x = unitaryElementAtSplitPlace Z w hw y := by
      refine unitary_eq_of_components_eq Z (w := cP w) (frame_gl_injective hw' (by rw [D'.c1, hxd])) fun u e1 e2 => ?_
      rw [UnitaryBaseChange.LocB.conjPlace_conjPlace_eq_self] at e2
      rw [D'.c2 x u e1 (by rwa [UnitaryBaseChange.LocB.conjPlace_conjPlace_eq_self]), D.c2 y u e2 e1]
    refine ⟨x, (D'.c4 x).1 ?_, ?_⟩
    · rw [ex]; exact unitary_integral_conjPlace Z _ w ((D.c4 y).2 hy)
    · rw [th_apply, ex, D.c1]

theorem AJ_conjugatePlace_eq_AJ_image {w : Pl k} {hw : w ∉ Z.SB} {hw' : cP w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) (D' : IsLocalCosetDecomposition Z (cP w) hw')
    (J : Finset (GLv (Fin (2 * n + 1)) (cP w))) (F : VectorValuedFunctionSpace k n p dξ) :
    UnscaledHeckeOperator ξ hw' J F = UnscaledHeckeOperator ξ hw (J.image (th (hw := hw) D')) F := by
  funext g
  simp only [UnscaledHeckeOperator]
  rw [Finset.sum_image fun a _ b _ e => th_inj D D' e]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [th_apply, ← unitaryElementAtSplitPlace_conjPlace D D']

theorem topEq (hD : SplitPlaceDecomposition) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (hn : 1 ≤ n) (κ : ℕ) (W₀ : Finset (Pl k)) :
    TopEq (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) κ W₀ ξ := by
  intro b hb J hc hJ S f hS1 hS2 hf u hu g
  have D := isLocalCosetDecomposition_conjTransposeFrame hD unr so hn hb hc
  simp only [heckeOperator_eq_smul_unscaledHeckeOperator, Pi.smul_apply, Matrix.mulVec_smul]
  rw [AJ_right_equivariant ξ D hJ S f hS1 hS2 hf hu g]

theorem topComm (hD : SplitPlaceDecomposition) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (hn : 1 ≤ n) (w₁ : Pl k)
    (h₁ : w₁ ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (κ : ℕ) (W₀ : Finset (Pl k)) :
    TopComm (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w₁ h₁ κ W₀ ξ := by
  rintro ⟨w, i⟩ ⟨w', i'⟩ hb hb' J J' okb okb' hJ hJ' f hf g
  obtain ⟨hc, e1, e2, -, -⟩ := id okb
  obtain ⟨hc', -, -, -, -⟩ := id okb'
  have D := isLocalCosetDecomposition_conjTransposeFrame hD unr so hn hb hc
  have D' := isLocalCosetDecomposition_conjTransposeFrame hD unr so hn hb' hc'
  obtain ⟨t, hJ⟩ : ∃ t, DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) t J := ⟨_, hJ⟩
  obtain ⟨t', hJ'⟩ : ∃ t', DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w' (Fin (2 * n + 1))) t' J' := ⟨_, hJ'⟩
  clear okb okb'
  suffices key : UnscaledHeckeOperator ξ hb J (UnscaledHeckeOperator ξ hb' J' f) = UnscaledHeckeOperator ξ hb' J' (UnscaledHeckeOperator ξ hb J f) by
    simp only [heckeOperator_eq_smul_unscaledHeckeOperator, AJ_map_smul, smul_smul]
    rw [key, mul_comm]
  have hfix := fix_of_form ξ D e1 e2 hf
  by_cases f1 : w' = w
  · subst f1
    exact AJ_comm_on_fixedVectors ξ D hJ hJ' hfix
  by_cases f2 : w' = cP w
  · subst f2
    have hJ'' : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (th (hw := hb) D' t') (J'.image (th (hw := hb) D')) := by
      have := DefiniteUnitaryGroup.IsReps.map hJ' (th (hw := hb) D') (th_inj D D')
      rw [th_map D D'] at this
      convert this using 2
    rw [AJ_conjugatePlace_eq_AJ_image ξ D D', AJ_conjugatePlace_eq_AJ_image ξ D D']
    exact AJ_comm_on_fixedVectors ξ D hJ hJ'' hfix
  · funext g
    simp only [UnscaledHeckeOperator, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
    have hcomm : unitaryElementAtSplitPlace _ w hb c * unitaryElementAtSplitPlace _ w' hb' c' = unitaryElementAtSplitPlace _ w' hb' c' * unitaryElementAtSplitPlace _ w hb c :=
      D.c6 c _ (D'.c2 c' w (Ne.symm f1) (fun e => f2 (by rw [e, UnitaryBaseChange.LocB.conjPlace_conjPlace_eq_self])))
        (D'.c2 c' (cP w) (fun e => f2 e.symm) (fun e => f1 (conjPlace_injective₅ e).symm))
    rw [← map_mul, ← map_mul, hcomm, mul_assoc, mul_assoc, hcomm]

end ArtinAllFieldsProofs.ResidualEigenfunction.Ops
