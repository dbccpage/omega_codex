import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

structure FrameLocalDescription (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Prop where
  gl_j : ∀ (w : Pl k) (hw : w ∉ Z.SB), cP w ≠ w → ∀ x, Z.gl hw (prW w (unitaryElementAtSplitPlace Z w hw x).1) = x
  off : ∀ (w : Pl k) (hw : w ∉ Z.SB), cP w ≠ w → ∀ x (u : Pl k), u ≠ w → u ≠ cP w → prW u (unitaryElementAtSplitPlace Z w hw x).1 = 1
  mul : ∀ (w : Pl k) (hw : w ∉ Z.SB), cP w ≠ w → ∀ x y, unitaryElementAtSplitPlace Z w hw (x * y) = unitaryElementAtSplitPlace Z w hw x * unitaryElementAtSplitPlace Z w hw y
  split : ∀ (w : Pl k) (hw : w ∉ Z.SB), cP w ≠ w → ∀ g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), ∃ h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k),
    prW w h.1 = 1 ∧ prW (cP w) h.1 = 1 ∧ g = unitaryElementAtSplitPlace Z w hw (Z.gl hw (prW w g.1)) * h

def cmp (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (hS : ∀ w, w ∉ Z.SB) (w : Pl k) : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* GLv (Fin (2 * n + 1)) w where
  toFun g := Z.gl (hS w) (prW w g.1)
  map_one' := by simp
  map_mul' a b := by simp

variable (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (hS : ∀ w, w ∉ Z.SB)

theorem cmp_mem_integralGLSubgroup (w : Pl k) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    cmp Z hS w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) ↔ prW w g.1 ∈ Z.K w :=
  (Z.K_spl w (hS w) _).symm

def EverywhereIntegralSubgroup : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) where
  carrier := {g | ∀ w, prW w g.1 ∈ Z.K w}
  one_mem' w := by simp [one_mem]
  mul_mem' {a b} ha hb w := by simpa using mul_mem (ha w) (hb w)
  inv_mem' {a} ha w := by simpa using inv_mem (ha w)

theorem mem_integralAdelicSubgroup {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} : g ∈ EverywhereIntegralSubgroup Z ↔ ∀ w, prW w g.1 ∈ Z.K w := Iff.rfl

theorem isIntegralAboveP_of_mem_integralAdelicSubgroup {p : ℕ} {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hg : g ∈ EverywhereIntegralSubgroup Z) : IsIntegralAboveP₂ Z p g := fun w _ => hg w

def PrescribedComponentSubgroup (w₁ : Pl k) (H : Subgroup (GLv (Fin (2 * n + 1)) w₁)) : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :=
  EverywhereIntegralSubgroup Z ⊓ H.comap (cmp Z hS w₁)

theorem integral_conjPlace_of_integral {w : Pl k} {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hg : prW w g.1 ∈ Z.K w) : prW (cP w) g.1 ∈ Z.K (cP w) := by
  have h := Z.K_star w g.1 hg
  have e : star g.1 = g.1⁻¹ := eq_inv_of_mul_eq_one_left g.2
  rw [e, map_inv] at h
  exact inv_mem_iff.1 h

variable {Z} {hS}

theorem FrameLocalDescription.one (hD : FrameLocalDescription Z) {w : Pl k} (hw : w ∉ Z.SB) (hc : cP w ≠ w) : unitaryElementAtSplitPlace Z w hw 1 = 1 := by
  have := hD.mul w hw hc 1 1
  rw [one_mul] at this
  exact mul_eq_left.1 this.symm

theorem FrameLocalDescription.inv (hD : FrameLocalDescription Z) {w : Pl k} (hw : w ∉ Z.SB) (hc : cP w ≠ w) (x : GLv (Fin (2 * n + 1)) w) :
    unitaryElementAtSplitPlace Z w hw x⁻¹ = (unitaryElementAtSplitPlace Z w hw x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hD.mul w hw hc, inv_mul_cancel, hD.one hw hc])

theorem FrameLocalDescription.cmp_j (hD : FrameLocalDescription Z) (w : Pl k) (hc : cP w ≠ w) (x : GLv (Fin (2 * n + 1)) w) :
    cmp Z hS w (unitaryElementAtSplitPlace Z w (hS w) x) = x :=
  hD.gl_j w (hS w) hc x

theorem FrameLocalDescription.cmp_off (hD : FrameLocalDescription Z) {w u : Pl k} (hc : cP w ≠ w) (x : GLv (Fin (2 * n + 1)) w) (h1 : u ≠ w) (h2 : u ≠ cP w) :
    cmp Z hS u (unitaryElementAtSplitPlace Z w (hS w) x) = 1 := by
  show Z.gl (hS u) (prW u _) = 1
  rw [hD.off w (hS w) hc x u h1 h2, map_one]

theorem FrameLocalDescription.unitaryElementAtSplitPlace_mem_integralAdelicSubgroup (hD : FrameLocalDescription Z) (hS : ∀ w, w ∉ Z.SB) {w : Pl k} (hc : cP w ≠ w) {x : GLv (Fin (2 * n + 1)) w}
    (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) : unitaryElementAtSplitPlace Z w (hS w) x ∈ EverywhereIntegralSubgroup Z := by
  have hw : prW w (unitaryElementAtSplitPlace Z w (hS w) x).1 ∈ Z.K w := (cmp_mem_integralGLSubgroup Z hS w _).1 (by rw [hD.cmp_j w hc]; exact hx)
  intro u
  by_cases h1 : u = w
  · subst h1; exact hw
  by_cases h2 : u = cP w
  · subst h2; exact integral_conjPlace_of_integral Z hw
  rw [hD.off w (hS w) hc x u h1 h2]
  exact one_mem _

theorem perm (hD : FrameLocalDescription Z) {w : Pl k} (hc : cP w ≠ w) {t : GLv (Fin (2 * n + 1)) w}
    {J : Finset (GLv (Fin (2 * n + 1)) w)} (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) t J)
    {u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hu : u ∈ EverywhereIntegralSubgroup Z) :
    ∃ σ : Equiv.Perm J, ∀ c : J, ∃ q ∈ EverywhereIntegralSubgroup Z, u * unitaryElementAtSplitPlace Z w (hS w) c.1 = unitaryElementAtSplitPlace Z w (hS w) (σ c).1 * q ∧
      cmp Z hS w q = (σ c).1⁻¹ * cmp Z hS w u * c.1 ∧ ∀ v, v ≠ w → v ≠ cP w → cmp Z hS v q = cmp Z hS v u := by
  have hK : cmp Z hS w u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := (cmp_mem_integralGLSubgroup Z hS w u).2 (hu w)
  have hex : ∀ c : J, ∃ j : J, j.1⁻¹ * (cmp Z hS w u * c.1) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := by
    intro c
    obtain ⟨x, hx, y, hy, e⟩ := hJ.1 c.1 c.2
    obtain ⟨j, ⟨hj, hj'⟩, -⟩ := hJ.2 _ (mul_mem hK hx) _ hy
    exact ⟨⟨j, hj⟩, by rw [e]; simpa [mul_assoc] using hj'⟩
  choose f hf using hex
  have inj : Function.Injective f := by
    intro a b e
    obtain ⟨x, hx, y, hy, ea⟩ := hJ.1 a.1 a.2
    obtain ⟨j, -, huniq⟩ := hJ.2 x hx y hy
    have h := mul_mem (inv_mem (hf a)) (e ▸ hf b)
    have hab : a.1⁻¹ * b.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := by convert h using 1; group
    have h1 : a.1 = j := huniq _ ⟨a.2, by rw [← ea, inv_mul_cancel]; exact one_mem _⟩
    have h2 : b.1 = j := huniq _ ⟨b.2, by rw [← ea]; simpa using inv_mem hab⟩
    exact Subtype.ext (h1.trans h2.symm)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj), fun c => ?_⟩
  have hcm : cmp Z hS w ((unitaryElementAtSplitPlace Z w (hS w) (f c).1)⁻¹ * u * unitaryElementAtSplitPlace Z w (hS w) c.1) = (f c).1⁻¹ * cmp Z hS w u * c.1 := by
    rw [map_mul, map_mul, map_inv, hD.cmp_j w hc, hD.cmp_j w hc]
  have hoff : ∀ v, v ≠ w → v ≠ cP w →
      prW v ((unitaryElementAtSplitPlace Z w (hS w) (f c).1)⁻¹ * u * unitaryElementAtSplitPlace Z w (hS w) c.1).1 = prW v u.1 := by
    intro v h1 h2
    simp [hD.off w (hS w) hc _ v h1 h2]
  refine ⟨(unitaryElementAtSplitPlace Z w (hS w) (f c).1)⁻¹ * u * unitaryElementAtSplitPlace Z w (hS w) c.1, ?_, by rw [Equiv.ofBijective_apply]; group, hcm,
    fun v h1 h2 => ?_⟩
  · have hw : prW w ((unitaryElementAtSplitPlace Z w (hS w) (f c).1)⁻¹ * u * unitaryElementAtSplitPlace Z w (hS w) c.1).1 ∈ Z.K w :=
      (cmp_mem_integralGLSubgroup Z hS w _).1 (by rw [hcm, mul_assoc]; exact hf c)
    intro v
    by_cases h1 : v = w
    · subst h1; exact hw
    by_cases h2 : v = cP w
    · subst h2; exact integral_conjPlace_of_integral Z hw
    rw [hoff v h1 h2]
    exact hu v
  · exact congrArg (Z.gl (hS v)) (hoff v h1 h2)

end ArtinAllFieldsProofs.ResidualEigenfunction
