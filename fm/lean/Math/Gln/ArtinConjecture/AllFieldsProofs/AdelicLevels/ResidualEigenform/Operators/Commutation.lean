import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Operators.Basic
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnitaryGroup.Main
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

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

structure IsLocalCosetDecomposition (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w : Pl k) (hw : w ∉ Z.SB) : Prop where
  c1 : ∀ x, Z.gl hw (prW w (unitaryElementAtSplitPlace Z w hw x).1) = x
  c2 : ∀ x (u : Pl k), u ≠ w → u ≠ cP w → prW u (unitaryElementAtSplitPlace Z w hw x).1 = 1
  c3 : ∀ x y, unitaryElementAtSplitPlace Z w hw (x * y) = unitaryElementAtSplitPlace Z w hw x * unitaryElementAtSplitPlace Z w hw y
  c4 : ∀ x, prW w (unitaryElementAtSplitPlace Z w hw x).1 ∈ Z.K w ↔ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))
  c5 : ∀ g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), ∃ h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), prW w h.1 = 1 ∧ prW (cP w) h.1 = 1 ∧
    g = unitaryElementAtSplitPlace Z w hw (Z.gl hw (prW w g.1)) * h
  c6 : ∀ x (h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)), prW w h.1 = 1 → prW (cP w) h.1 = 1 → unitaryElementAtSplitPlace Z w hw x * h = h * unitaryElementAtSplitPlace Z w hw x

theorem isLocalCosetDecomposition_conjTransposeFrame (hD : SplitPlaceDecomposition) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (hn : 1 ≤ n) {w : Pl k}
    (hw : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (hc : cP w ≠ w) : IsLocalCosetDecomposition (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w hw := by
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := hD k n unr so w hw hn hc
  exact ⟨c1, c2, c3, c4, c5, c6⟩

variable {Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)}

theorem frame_gl_injective {w : Pl k} (hw : w ∉ Z.SB) : Function.Injective (Z.gl hw) :=
  Units.map_injective (Z.ψ w hw).toRingEquiv.injective

theorem unitary_eq_of_components_eq (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) {w : Pl k} {g h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (h1 : prW w g.1 = prW w h.1)
    (h2 : ∀ u : Pl k, u ≠ w → u ≠ cP w → prW u g.1 = prW u h.1) : g = h := by
  have h3 : prW (cP w) g.1 = prW (cP w) h.1 := by
    have := Z.star_loc w g.1 h.1 h1
    rw [star_eq_inv, star_eq_inv, map_inv, map_inv] at this
    exact inv_injective this
  refine Subtype.ext (Z.ext _ _ fun u => ?_)
  by_cases e1 : u = w
  · subst e1; exact h1
  by_cases e2 : u = cP w
  · subst e2; exact h3
  exact h2 u e1 e2

theorem conjPlace_ne_of_ne_conjPlace {w v : Pl k} (h : w ≠ cP v) : cP w ≠ v := fun e => h (by rw [← e, UnitaryBaseChange.LocB.conjPlace_conjPlace_eq_self])

theorem conjPlace_injective₅ {w v : Pl k} (h : cP w = cP v) : w = v := by
  rw [← UnitaryBaseChange.LocB.conjPlace_conjPlace_eq_self w, h, UnitaryBaseChange.LocB.conjPlace_conjPlace_eq_self]

section Loc

variable {w : Pl k} {hw : w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw)
include D

theorem IsLocalCosetDecomposition.one : unitaryElementAtSplitPlace Z w hw 1 = 1 := by
  have := D.c3 1 1
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem IsLocalCosetDecomposition.inv (x : GLv (Fin (2 * n + 1)) w) : unitaryElementAtSplitPlace Z w hw x⁻¹ = (unitaryElementAtSplitPlace Z w hw x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← D.c3, inv_mul_cancel, D.one])

theorem IsLocalCosetDecomposition.level_unitaryElementAtSplitPlace (w₁ : Pl k) (h₁ : w₁ ∉ Z.SB) (hw₁ : w ≠ w₁) (hw₁' : w ≠ cP w₁) {x : GLv (Fin (2 * n + 1)) w}
    (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) : IsInUnitaryLevel Z w₁ h₁ (unitaryElementAtSplitPlace Z w hw x) := by
  refine ⟨fun u e1 e2 => ?_, ?_⟩
  · by_cases f1 : u = w
    · subst f1; exact (D.c4 x).2 hx
    by_cases f2 : u = cP w
    · subst f2; exact unitary_integral_conjPlace Z _ w ((D.c4 x).2 hx)
    rw [D.c2 x u f1 f2]; exact one_mem _
  · rw [D.c2 x w₁ hw₁.symm (conjPlace_ne_of_ne_conjPlace hw₁').symm, map_one]; exact one_mem _

end Loc

theorem unitaryElementAtSplitPlace_conjPlace {w : Pl k} {hw : w ∉ Z.SB} {hw' : cP w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) (D' : IsLocalCosetDecomposition Z (cP w) hw')
    (x : GLv (Fin (2 * n + 1)) (cP w)) :
    unitaryElementAtSplitPlace Z (cP w) hw' x = unitaryElementAtSplitPlace Z w hw (Z.gl hw (prW w (unitaryElementAtSplitPlace Z (cP w) hw' x).1)) := by
  refine unitary_eq_of_components_eq Z (w := w) (frame_gl_injective hw (D.c1 _)).symm fun u e1 e2 => ?_
  rw [D.c2 _ u e1 e2, D'.c2 x u e2 (by rwa [UnitaryBaseChange.LocB.conjPlace_conjPlace_eq_self])]

section Rho

variable {p : ℕ} [Fact p.Prime] {dξ : ℕ} (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p))

abbrev VectorValuedFunctionSpace (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n p dξ : ℕ) [Fact p.Prime] := FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p

def localTranslationAction (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) {w : Pl k} {hw : w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) : GLv (Fin (2 * n + 1)) w →* Module.End (AutomorphyLiftingStatement.Ql p) (VectorValuedFunctionSpace k n p dξ) where
  toFun x :=
    { toFun := fun f g => ξ (unitaryElementAtSplitPlace Z w hw x) *ᵥ f (g * unitaryElementAtSplitPlace Z w hw x)
      map_add' := fun f f' => funext fun g => Matrix.mulVec_add _ _ _
      map_smul' := fun a f => funext fun g => by simp [Matrix.mulVec_smul] }
  map_one' := LinearMap.ext fun f => funext fun g => by simp [D.one]
  map_mul' x y := LinearMap.ext fun f => funext fun g => by
    simp [D.c3, Matrix.mulVec_mulVec, mul_assoc]

theorem localTranslationAction_apply {w : Pl k} {hw : w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) (x : GLv (Fin (2 * n + 1)) w) (f : VectorValuedFunctionSpace k n p dξ) (g) :
    localTranslationAction ξ D x f g = ξ (unitaryElementAtSplitPlace Z w hw x) *ᵥ f (g * unitaryElementAtSplitPlace Z w hw x) := rfl

def UnscaledHeckeOperator (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) {w : Pl k} (hw : w ∉ Z.SB) (J : Finset (GLv (Fin (2 * n + 1)) w)) (f : VectorValuedFunctionSpace k n p dξ) : VectorValuedFunctionSpace k n p dξ :=
  fun g => ∑ c ∈ J, ξ (unitaryElementAtSplitPlace Z w hw c) *ᵥ f (g * unitaryElementAtSplitPlace Z w hw c)

theorem AJ_eq_sum_rhoW {w : Pl k} {hw : w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) (J : Finset (GLv (Fin (2 * n + 1)) w)) (f : VectorValuedFunctionSpace k n p dξ) :
    UnscaledHeckeOperator ξ hw J f = ∑ c ∈ J, localTranslationAction ξ D c f := by
  funext g
  simp [UnscaledHeckeOperator, Finset.sum_apply, localTranslationAction_apply]

theorem heckeOperator_eq_smul_unscaledHeckeOperator (κ : ℕ) (W₀ : Finset (Pl k)) (b : Pl k × ℕ) (hb : b.1 ∉ Z.SB) (J : Finset (GLv (Fin (2 * n + 1)) b.1))
    (f : VectorValuedFunctionSpace k n p dξ) :
    PadicHeckeOperator₂ Z κ W₀ ξ b hb J f = (if b.1 ∈ W₀ then (Ideal.absNorm b.1.asIdeal : AutomorphyLiftingStatement.Ql p) ^
      ((κ - 1) * b.2 * (2 * n + 1 - b.2) / 2) else 1) • UnscaledHeckeOperator ξ hb J f := by
  funext g
  simp only [PadicHeckeOperator₂, UnscaledHeckeOperator, Pi.smul_apply, Finset.smul_sum]

theorem AJ_map_smul {w : Pl k} (hw : w ∉ Z.SB) (J : Finset (GLv (Fin (2 * n + 1)) w)) (a : AutomorphyLiftingStatement.Ql p) (f : VectorValuedFunctionSpace k n p dξ) :
    UnscaledHeckeOperator ξ hw J (a • f) = a • UnscaledHeckeOperator ξ hw J f := by
  funext g
  simp only [UnscaledHeckeOperator, Pi.smul_apply, Matrix.mulVec_smul, Finset.smul_sum]

theorem integralGLSubgroup_eq (w : Pl k) : SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) = UnitarySimilitudeShimura.KOs w (2 * n + 1) := by
  show Subgroup.closure _ = Subgroup.closure _
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, SymplecticTransfer.IsIntegralMatrix₃, UnitarySimilitudeShimura.IntegralGLSet, UnitarySimilitudeShimura.IsIntegralLocalMatrix₂, DefiniteUnitaryGroup.norm_le_one_iff_valuation_le_one₂]

def ind {w : Pl k} (t : GLv (Fin (2 * n + 1)) w) (x : GLv (Fin (2 * n + 1)) w) : ℤ :=
  if ∃ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), ∃ v ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), x = u * t * v then 1 else 0

theorem mk_mem {w : Pl k} {t : GLv (Fin (2 * n + 1)) w} {J : Finset (GLv (Fin (2 * n + 1)) w)}
    (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) t J) {x : GLv (Fin (2 * n + 1)) w} (hx : ind t x ≠ 0) :
    (QuotientGroup.mk x : GLv (Fin (2 * n + 1)) w ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) ∈ J.image QuotientGroup.mk := by
  rw [ind] at hx
  split_ifs at hx with h
  · obtain ⟨u, hu, v, hv, rfl⟩ := h
    obtain ⟨j, ⟨hj, hj'⟩, -⟩ := hJ.2 u hu v hv
    exact Finset.mem_image.2 ⟨j, hj, QuotientGroup.eq.2 hj'⟩
  · exact absurd rfl hx

theorem indicator_isHeckeFunction {w : Pl k} {t : GLv (Fin (2 * n + 1)) w} {J : Finset (GLv (Fin (2 * n + 1)) w)}
    (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) t J) : UnitarySimilitudeShimura.HFn (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (ind t) := by
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · simp only [ind]
    congr 1
    refine propext ⟨fun ⟨u, hu, v, hv, e⟩ => ⟨a⁻¹ * u, mul_mem (inv_mem ha) hu, v, hv, (by
      rw [show g = a⁻¹ * (a * g) by group, e]; group)⟩, fun ⟨u, hu, v, hv, e⟩ => ⟨a * u, mul_mem ha hu, v, hv, (by
      rw [e]; group)⟩⟩
  · simp only [ind]
    congr 1
    refine propext ⟨fun ⟨u, hu, v, hv, e⟩ => ⟨u, hu, v * a⁻¹, mul_mem hv (inv_mem ha), (by
      rw [show g = g * a * a⁻¹ by group, e]; group)⟩, fun ⟨u, hu, v, hv, e⟩ => ⟨u, hu, v * a, mul_mem hv ha, (by
      rw [e]; group)⟩⟩
  · refine (J.image QuotientGroup.mk).finite_toSet.subset fun δ hδ => ?_
    have := mk_mem hJ hδ
    rwa [QuotientGroup.out_eq'] at this

theorem ind_of_mem {w : Pl k} {t : GLv (Fin (2 * n + 1)) w} {J : Finset (GLv (Fin (2 * n + 1)) w)}
    (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) t J) {c a : GLv (Fin (2 * n + 1)) w} (hc : c ∈ J)
    (ha : a ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) : ind t (c * a) = 1 := by
  obtain ⟨u, hu, v, hv, e⟩ := hJ.1 c hc
  rw [ind, if_pos ⟨u, hu, v * a, mul_mem hv ha, by rw [e]; group⟩]

theorem AJ_eq_heckeOperator {w : Pl k} {hw : w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) {t : GLv (Fin (2 * n + 1)) w}
    {J : Finset (GLv (Fin (2 * n + 1)) w)} (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) t J) {f : VectorValuedFunctionSpace k n p dξ}
    (hf : f ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (localTranslationAction ξ D)) :
    UnscaledHeckeOperator ξ hw J f = UnitarySimilitudeShimura.hk (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (localTranslationAction ξ D) (ind t) f := by
  have hfix : ∀ a ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), localTranslationAction ξ D a f = f := fun a ha => hf ⟨a, ha⟩
  rw [UnitarySimilitudeShimura.Hk.heckeOperator_eq_sum_representatives₄ (indicator_isHeckeFunction hJ) hf (fun δ => Quotient.out δ) (fun δ => QuotientGroup.out_eq' δ)
    (J.image QuotientGroup.mk) (fun δ hδ => by
      by_contra h
      exact hδ (by have := mk_mem hJ h; rwa [QuotientGroup.out_eq'] at this)),
    AJ_eq_sum_rhoW ξ D, Finset.sum_image]
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hq : c⁻¹ * Quotient.out (QuotientGroup.mk c : GLv (Fin (2 * n + 1)) w ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) ∈
        SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
    have e : Quotient.out (QuotientGroup.mk c : GLv (Fin (2 * n + 1)) w ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) =
        c * (c⁻¹ * Quotient.out (QuotientGroup.mk c : GLv (Fin (2 * n + 1)) w ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)))) := by group
    rw [e, ind_of_mem hJ hc hq, one_smul, map_mul, Module.End.mul_apply, hfix _ hq]
  · intro a ha b hb e
    refine TameTaylorWilesSystems.HeckeCosetRepresentatives₃.reps_uniq hJ (hJ.1 b hb) ha hb (QuotientGroup.eq.1 e) ?_
    rw [inv_mul_cancel]; exact one_mem _

theorem AJ_mem_fixedVectors {w : Pl k} {hw : w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) {t : GLv (Fin (2 * n + 1)) w}
    {J : Finset (GLv (Fin (2 * n + 1)) w)} (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) t J) {f : VectorValuedFunctionSpace k n p dξ}
    (hf : f ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (localTranslationAction ξ D)) :
    UnscaledHeckeOperator ξ hw J f ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (localTranslationAction ξ D) := by
  rintro ⟨a, ha⟩
  show localTranslationAction ξ D a (UnscaledHeckeOperator ξ hw J f) = UnscaledHeckeOperator ξ hw J f
  rw [AJ_eq_sum_rhoW ξ D, map_sum]
  simp only [← Module.End.mul_apply, ← map_mul]
  exact DefiniteUnitaryGroup.reps_perm hJ (fun x => localTranslationAction ξ D x f) (fun x a' ha' => by
    rw [map_mul, Module.End.mul_apply, show localTranslationAction ξ D a' f = f from hf ⟨a', ha'⟩]) ha

theorem AJ_comm_on_fixedVectors {w : Pl k} {hw : w ∉ Z.SB} (D : IsLocalCosetDecomposition Z w hw) {t t' : GLv (Fin (2 * n + 1)) w}
    {J J' : Finset (GLv (Fin (2 * n + 1)) w)} (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) t J)
    (hJ' : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) t' J') {f : VectorValuedFunctionSpace k n p dξ}
    (hf : f ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (localTranslationAction ξ D)) :
    UnscaledHeckeOperator ξ hw J (UnscaledHeckeOperator ξ hw J' f) = UnscaledHeckeOperator ξ hw J' (UnscaledHeckeOperator ξ hw J f) := by
  rw [AJ_eq_heckeOperator ξ D hJ (AJ_mem_fixedVectors ξ D hJ' hf), AJ_eq_heckeOperator ξ D hJ' hf, AJ_eq_heckeOperator ξ D hJ' (AJ_mem_fixedVectors ξ D hJ hf), AJ_eq_heckeOperator ξ D hJ hf,
    ← UnitarySimilitudeShimura.Hk.heckeOperator_conv (indicator_isHeckeFunction hJ) (indicator_isHeckeFunction hJ') hf, ← UnitarySimilitudeShimura.Hk.heckeOperator_conv (indicator_isHeckeFunction hJ') (indicator_isHeckeFunction hJ) hf]
  congr 2
  have h1 := indicator_isHeckeFunction (w := w) hJ
  have h2 := indicator_isHeckeFunction (w := w) hJ'
  rw [integralGLSubgroup_eq] at h1 h2 ⊢
  exact UnitarySimilitudeShimura.LocalHeckeLift.conv_comm h1 h2

end Rho
end ArtinAllFieldsProofs.ResidualEigenfunction.Ops
