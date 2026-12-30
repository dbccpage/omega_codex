import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.PluckerVector
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
section
open NumberField Matrix Module Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
section abs
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (D : DegF K V)
def DegF.relativeMaxDegree (A B : Submodule K V) (j : ℕ) : ℝ :=
  sSup ((fun U => D.deg U - D.deg A) '' {U | A ≤ U ∧ U ≤ B ∧ finrank K U = finrank K A + j})
def DegF.pI (A B : Submodule K V) (k : ℕ) : ℝ := sSup {y : ℝ | ∃ a b : ℕ, a ≤ k ∧ k ≤ b ∧
  b ≤ finrank K B - finrank K A ∧
  y = if a = b then D.relativeMaxDegree A B k else (((b : ℝ) - k) * D.relativeMaxDegree A B a + ((k : ℝ) - a) * D.relativeMaxDegree A B b) / ((b : ℝ) - a)}
def PolygonConcatenation : Prop := ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (D : DegF K V)
  (W : Submodule K V), 1 ≤ finrank K W → finrank K W < finrank K V →
  D.pI ⊤ ⊤ 0 = 0 →
  D.pI W ⊤ 1 - D.pI W ⊤ 0 < D.pI ⊥ W (finrank K W) - D.pI ⊥ W (finrank K W - 1) →
  (∀ j ≤ finrank K W, D.p j = D.pI ⊥ W j) ∧
  (∀ j, finrank K W + j ≤ finrank K V → D.p (finrank K W + j) = D.deg W + D.pI W ⊤ j) ∧
  D.gap (finrank K W) = (D.pI ⊥ W (finrank K W) - D.pI ⊥ W (finrank K W - 1)) - (D.pI W ⊤ 1 - D.pI W ⊤ 0)
end abs
def standardFlagSubspace (K : Type) [Field K] (N i : ℕ) : Submodule K (Fin N → K) :=
  Submodule.span K ((fun a : Fin N => (Pi.single a (1 : K) : Fin N → K)) '' {a | (a : ℕ) < i})
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def LipschitzSmallNearOne : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (ε : ℝ), 0 < ε →
  ∀ᶠ z in 𝓝 (1 : AutomorphicRepresentationsGL.GA K (Fin N)), lip z ≤ ε ∧ lip z⁻¹ ≤ ε
def DegreeHermitianDerivative : Prop := ∀ (K : Type) [Field K] [NumberField K] (N i : ℕ) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (w : AutomorphicRepresentationsGL.CP K)
  (b k : GL (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ), Yᴴ = Y → b.val.IsUpperTriangular → k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) →
  x.1.2 w = b * k → HasDerivAt (fun t : ℝ => deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y t)) (standardFlagSubspace K N i))
    (2 * (∑ a : Fin N, if (a : ℕ) < i then (k.val * Y * (k⁻¹).val) a a else 0).re) 0
section cm
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (N)
def rvG (R : Type) [CommRing R] : GL (Fin N) R →* GL (Fin N) R :=
  Units.map (Matrix.reindexAlgEquiv R R (Fin.revPerm : Equiv.Perm (Fin N))).toMulEquiv.toMonoidHom
variable {E N}
def thJ (x : AutomorphicRepresentationsGL.GA E (Fin N)) : AutomorphicRepresentationsGL.GA E (Fin N) :=
  ((fun w => rvG N ℝ (star (x.1.1 w))⁻¹, fun w => rvG N ℂ (star (x.1.2 w))⁻¹), rvG N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x.2)⁻¹)
def antidiagonalPerp (W : Submodule E (Fin N → E)) : Submodule E (Fin N → E) where
  carrier := {v | ∀ w ∈ W, ∑ i, star (v i) * w i.rev = 0}
  add_mem' {a b} ha hb w hw := by
    simp only [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib, ha w hw, hb w hw, add_zero]
  zero_mem' w hw := by simp
  smul_mem' c v hv w hw := by
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, ← Finset.mul_sum, hv w hw, mul_zero]
def DegreeDuality : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (x : AutomorphicRepresentationsGL.GA E (Fin N))
  (W : Submodule E (Fin N → E)), deg (thJ x) (antidiagonalPerp W) = deg x W - deg x ⊤
end cm
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
def pol (h : DegreeSupermodularNorthcott) {K : Type} [Field K] [NumberField K] {N : ℕ} (x : AutomorphicRepresentationsGL.GA K (Fin N)) (k : ℕ) : ℝ :=
  (adelicDegreeFunction h x).p k - (k : ℝ) / N * deg x ⊤
def MahlerCompactness : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (h : DegreeSupermodularNorthcott) (C : ℝ), 1 ≤ N →
  ∃ Ω : Set (AutomorphicRepresentationsGL.GA K (Fin N)), IsCompact Ω ∧ ∀ x : AutomorphicRepresentationsGL.GA K (Fin N), (∀ k, 1 ≤ k → k < N → pol h x k ≤ C) →
    0 ≤ deg x ⊤ → deg x ⊤ ≤ C → ∃ γ : GL (Fin N) K, AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x ∈ Ω
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace MatrixEntryBounds₄
theorem maxEntryNorm_le₃ {R : Type} [NormedRing R] {m n : Type} [Fintype m] [Fintype n] {A : Matrix m n R} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a b, ‖A a b‖ ≤ c) : mxE A ≤ c :=
  Real.iSup_le (fun p => h _ _) hc
theorem zero_le_maxEntryNorm {R : Type} [NormedRing R] {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n R) :
    0 ≤ mxE A := Real.iSup_nonneg fun _ => norm_nonneg _
theorem max_zero_log_le_self {y : ℝ} (hy : 0 ≤ y) : max 0 (Real.log y) ≤ y :=
  max_le hy (Real.log_le_self hy)
theorem ev_gl {R : Type} [CommRing R] [TopologicalSpace R] {N : ℕ} {U : Set R} (hU : IsOpen U)
    (h0 : (0 : R) ∈ U) (h1 : (1 : R) ∈ U) :
    ∀ᶠ g in 𝓝 (1 : GL (Fin N) R), ∀ a b, g.val a b ∈ U ∧ (g⁻¹).val a b ∈ U := by
  have hone : ∀ a b : Fin N, ((1 : Matrix (Fin N) (Fin N) R) a b) ∈ U := fun a b => by
    by_cases h : a = b
    · subst h; rw [Matrix.one_apply_eq]; exact h1
    · rw [Matrix.one_apply_ne h]; exact h0
  refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
  have c1 : Continuous fun g : GL (Fin N) R => g.val a b := Units.continuous_val.matrix_elem a b
  have c2 : Continuous fun g : GL (Fin N) R => (g⁻¹).val a b := Units.continuous_coe_inv.matrix_elem a b
  have e1 := (hU.preimage c1).mem_nhds (x := (1 : GL (Fin N) R)) (by simpa using hone a b)
  have e2 := (hU.preimage c2).mem_nhds (x := (1 : GL (Fin N) R)) (by simpa using hone a b)
  exact Filter.Eventually.and e1 e2
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
theorem isOpen_integral_finiteAdeles : IsOpen {x : AutomorphicRepresentationsGL.FiniteAdeles₄ K | ∀ v, ‖AutomorphicRepresentationsGL.ev v x‖ ≤ 1} := by
  have := RestrictedProduct.isOpen_forall_mem (R := fun v : Pl K => Fv K v)
    (A := fun v => (v.adicCompletionIntegers K : Set (Fv K v))) fun v => Valued.isOpen_valuationSubring _
  have e : {x : AutomorphicRepresentationsGL.FiniteAdeles₄ K | ∀ v, ‖AutomorphicRepresentationsGL.ev v x‖ ≤ 1} = {x : AutomorphicRepresentationsGL.FiniteAdeles₄ K | ∀ v, x.1 v ∈ v.adicCompletionIntegers K} :=
    Set.ext fun x : AutomorphicRepresentationsGL.FiniteAdeles₄ K => forall_congr' fun v : Pl K => (SymplecticTransfer.mem_int_iff (AutomorphicRepresentationsGL.ev v x)).symm
  rw [e]; exact this
def cB (K : Type) [Field K] [NumberField K] (N : ℕ) : ℝ :=
  (∑ w : AutomorphicRepresentationsGL.RP K, (N : ℝ) * 2) + ∑ w : AutomorphicRepresentationsGL.CP K, 2 * ((N : ℝ) * 2)
theorem lip_le (z : AutomorphicRepresentationsGL.GA K (Fin N)) (h1 : ∀ w a b, ‖((z.1.1 w)⁻¹).val a b‖ ≤ 2)
    (h2 : ∀ w a b, ‖((z.1.2 w)⁻¹).val a b‖ ≤ 2) (h3 : ∀ v a b, ‖AutomorphicRepresentationsGL.ev v ((z.2⁻¹).val a b)‖ ≤ 1) :
    lip z ≤ cB K N := by
  have hf : ∑ᶠ v : Pl K, max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z.2)⁻¹).val)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    have hm : mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z.2)⁻¹).val ≤ 1 := maxEntryNorm_le₃ zero_le_one fun a b => by
      rw [← map_inv]; exact h3 v a b
    exact max_eq_left (Real.log_nonpos (zero_le_maxEntryNorm _) hm)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold lip cB
  rw [hf, add_zero]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · exact (max_zero_log_le_self (mul_nonneg hN (zero_le_maxEntryNorm _))).trans
      (mul_le_mul_of_nonneg_left (maxEntryNorm_le₃ zero_le_two (h1 w)) hN)
  · exact mul_le_mul_of_nonneg_left ((max_zero_log_le_self (mul_nonneg hN (zero_le_maxEntryNorm _))).trans
      (mul_le_mul_of_nonneg_left (maxEntryNorm_le₃ zero_le_two (h2 w)) hN)) zero_le_two
theorem ev_near : ∀ᶠ z in 𝓝 (1 : AutomorphicRepresentationsGL.GA K (Fin N)),
    ((∀ w a b, ‖(z.1.1 w).val a b‖ < 2 ∧ ‖((z.1.1 w)⁻¹).val a b‖ < 2) ∧
     (∀ w a b, ‖(z.1.2 w).val a b‖ < 2 ∧ ‖((z.1.2 w)⁻¹).val a b‖ < 2)) ∧
    ∀ a b, (∀ v, ‖AutomorphicRepresentationsGL.ev v (z.2.val a b)‖ ≤ 1) ∧ ∀ v, ‖AutomorphicRepresentationsGL.ev v ((z.2⁻¹).val a b)‖ ≤ 1 := by
  have tf : Tendsto (fun z : AutomorphicRepresentationsGL.GA K (Fin N) => z.1) (𝓝 1) (𝓝 1) := continuous_fst.tendsto' _ _ rfl
  have t2 : Tendsto (fun z : AutomorphicRepresentationsGL.GA K (Fin N) => z.2) (𝓝 1) (𝓝 1) := continuous_snd.tendsto' _ _ rfl
  have t11 : Tendsto (fun z : AutomorphicRepresentationsGL.GA K (Fin N) => z.1.1) (𝓝 1) (𝓝 1) :=
    (continuous_fst.tendsto' _ _ rfl).comp tf
  have t12 : Tendsto (fun z : AutomorphicRepresentationsGL.GA K (Fin N) => z.1.2) (𝓝 1) (𝓝 1) :=
    (continuous_snd.tendsto' _ _ rfl).comp tf
  have bR : ∀ᶠ g in 𝓝 (1 : GL (Fin N) ℝ), ∀ a b, g.val a b ∈ {x : ℝ | ‖x‖ < 2} ∧ (g⁻¹).val a b ∈ {x : ℝ | ‖x‖ < 2} :=
    ev_gl (isOpen_lt continuous_norm continuous_const) (by simp) (by simp)
  have bC : ∀ᶠ g in 𝓝 (1 : GL (Fin N) ℂ), ∀ a b, g.val a b ∈ {x : ℂ | ‖x‖ < 2} ∧ (g⁻¹).val a b ∈ {x : ℂ | ‖x‖ < 2} :=
    ev_gl (isOpen_lt continuous_norm continuous_const) (by simp) (by simp)
  have bF : ∀ᶠ g in 𝓝 (1 : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)), ∀ a b, g.val a b ∈ {x : AutomorphicRepresentationsGL.FiniteAdeles₄ K | ∀ v, ‖AutomorphicRepresentationsGL.ev v x‖ ≤ 1} ∧
      (g⁻¹).val a b ∈ {x : AutomorphicRepresentationsGL.FiniteAdeles₄ K | ∀ v, ‖AutomorphicRepresentationsGL.ev v x‖ ≤ 1} :=
    ev_gl isOpen_integral_finiteAdeles (fun v => by simp) (fun v => by simp)
  have eR : ∀ᶠ z in 𝓝 (1 : AutomorphicRepresentationsGL.GA K (Fin N)), ∀ w, ∀ a b, ‖(z.1.1 w).val a b‖ < 2 ∧ ‖((z.1.1 w)⁻¹).val a b‖ < 2 :=
    eventually_all.2 fun w => ((continuous_apply w).tendsto' _ _ rfl |>.comp t11).eventually bR
  have eC : ∀ᶠ z in 𝓝 (1 : AutomorphicRepresentationsGL.GA K (Fin N)), ∀ w, ∀ a b, ‖(z.1.2 w).val a b‖ < 2 ∧ ‖((z.1.2 w)⁻¹).val a b‖ < 2 :=
    eventually_all.2 fun w => ((continuous_apply w).tendsto' _ _ rfl |>.comp t12).eventually bC
  exact (eR.and eC).and (t2.eventually bF)
end MatrixEntryBounds₄
theorem exists_eventually_lip_le : ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), ∃ C : ℝ,
    ∀ᶠ z in 𝓝 (1 : AutomorphicRepresentationsGL.GA K (Fin N)), lip z ≤ C ∧ lip z⁻¹ ≤ C := by
  intro K _ _ N
  refine ⟨MatrixEntryBounds₄.cB K N, MatrixEntryBounds₄.ev_near.mono fun z h => ⟨?_, ?_⟩⟩
  · exact MatrixEntryBounds₄.lip_le z (fun w a b => (h.1.1 w a b).2.le) (fun w a b => (h.1.2 w a b).2.le)
      fun v a b => (h.2 a b).2 v
  · refine MatrixEntryBounds₄.lip_le z⁻¹ (fun w a b => ?_) (fun w a b => ?_) fun v a b => ?_
    · simpa using (h.1.1 w a b).1.le
    · simpa using (h.1.2 w a b).1.le
    · simpa using (h.2 a b).1 v
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Ch
theorem lip_cpt (h1 : DegreeInvariance) {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Set (AutomorphicRepresentationsGL.GA K (Fin N))}
    (hS : IsCompact S) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ S, ∀ (x : AutomorphicRepresentationsGL.GA K (Fin N)) (W : Submodule K (Fin N → K)),
      deg x W - finrank K W * B ≤ deg (x * z) W := by
  obtain ⟨C, hC⟩ := exists_eventually_lip_le K N
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates hS
    (V := {z | lip z ≤ C ∧ lip z⁻¹ ≤ C}) ⟨1, mem_interior_iff_mem_nhds.2 hC⟩
  have l0 : ∀ y : AutomorphicRepresentationsGL.GA K (Fin N), 0 ≤ lip y := fun y => (h1 K N y).2.2.2.2.1
  refine ⟨max C 0 + ∑ g ∈ t, lip g⁻¹, add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun g _ => l0 _), fun z hz x W => ?_⟩
  obtain ⟨g, hg, hgz⟩ := mem_iUnion₂.1 (ht hz)
  have e : x * z = x * g⁻¹ * (g * z) := by group
  have a1 := (h1 K N (x * g⁻¹)).2.2.2.1 (g * z) W
  have a2 := (h1 K N x).2.2.2.1 g⁻¹ W
  have s1 : lip g⁻¹ ≤ ∑ g ∈ t, lip g⁻¹ := Finset.single_le_sum (f := fun g => lip g⁻¹) (fun g _ => l0 _) hg
  have s2 : lip (g * z) ≤ max C 0 := hgz.1.trans (le_max_left _ _)
  have r0 : (0 : ℝ) ≤ finrank K W := Nat.cast_nonneg _
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left s1 r0, mul_le_mul_of_nonneg_left s2 r0]
end TwistedTraceFormula.C.Ch
end
end
section
open NumberField Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.AntidiagonalForm
open TwistedTraceFormula.C
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

def bJ (F : Type) [Field F] (N : ℕ) : LinearMap.BilinForm F (Fin N → F) :=
  LinearMap.mk₂ F (fun a b => ∑ i, a i * b i.rev)
    (fun a a' b => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c a b => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun a b b' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c a b => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)

theorem antidiagonalBilinForm_apply (F : Type) [Field F] (a b : Fin N → F) : bJ F N a b = ∑ i, a i * b i.rev := rfl

theorem bJ_symm_apply (F : Type) [Field F] (a b : Fin N → F) : bJ F N a b = bJ F N b a := by
  rw [antidiagonalBilinForm_apply, antidiagonalBilinForm_apply, ← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem eq_zero_of_forall_bJ_eq_zero (F : Type) [Field F] (a : Fin N → F) (h : ∀ b, bJ F N a b = 0) : a = 0 := by
  funext i
  have := h (Pi.single i.rev 1)
  rw [antidiagonalBilinForm_apply, Finset.sum_eq_single i] at this
  · simpa using this
  · intro j _ hj
    have : j.rev ≠ i.rev := fun e => hj (Fin.rev_injective e)
    simp [this]
  · simp

theorem bJ_nondegenerate (F : Type) [Field F] : (bJ F N).Nondegenerate :=
  ⟨fun a h => eq_zero_of_forall_bJ_eq_zero F a h, fun a h => eq_zero_of_forall_bJ_eq_zero F a fun b => by rw [bJ_symm_apply]; exact h b⟩

theorem bJ_isRefl (F : Type) [Field F] : (bJ F N).IsRefl := fun a b h => by rw [bJ_symm_apply]; exact h

def cjS (U : Submodule E (Fin N → E)) : Submodule E (Fin N → E) where
  carrier := {v | (fun i => star (v i)) ∈ U}
  add_mem' {a b} ha hb := by
    have e : (fun i => star ((a + b) i)) = (fun i => star (a i)) + (fun i => star (b i)) := by funext i; simp
    show (fun i => star ((a + b) i)) ∈ U
    rw [e]; exact U.add_mem ha hb
  zero_mem' := by
    have e : (fun i => star ((0 : Fin N → E) i)) = 0 := by funext i; simp
    show (fun i => star ((0 : Fin N → E) i)) ∈ U
    rw [e]; exact U.zero_mem
  smul_mem' c v hv := by
    have e : (fun i => star ((c • v) i)) = star c • (fun i => star (v i)) := by funext i; simp
    show (fun i => star ((c • v) i)) ∈ U
    rw [e]; exact U.smul_mem _ hv

theorem finrank_conjSubmodule (U : Submodule E (Fin N → E)) : finrank E (cjS U) = finrank E U := by
  let j : cjS U ≃+ U :=
    { toFun := fun v => ⟨fun i => star (v.1 i), v.2⟩
      invFun := fun u => ⟨fun i => star (u.1 i), by
        show (fun i => star (star (u.1 i))) ∈ U
        simpa only [star_star] using u.2⟩
      left_inv := fun v => by ext i; simp
      right_inv := fun u => by ext i; simp
      map_add' := fun a b => by ext i; simp }
  have := rank_eq_of_equiv_equiv (R := E) (R' := E) (star : E → E) j (star_involutive.bijective)
    (fun r m => by ext i; simp [j])
  exact congrArg Cardinal.toNat this

theorem antidiagonalPerp_eq_conj_orthogonal (W : Submodule E (Fin N → E)) : antidiagonalPerp W = cjS ((bJ E N).orthogonal W) := by
  ext v
  constructor
  · intro h n hn
    show bJ E N n (fun i => star (v i)) = 0
    rw [bJ_symm_apply, antidiagonalBilinForm_apply]; exact h n hn
  · intro h w hw
    have : bJ E N w (fun i => star (v i)) = 0 := h w hw
    rwa [bJ_symm_apply, antidiagonalBilinForm_apply] at this

theorem finrank_antidiagonalPerp_add_finrank (W : Submodule E (Fin N → E)) : finrank E (antidiagonalPerp W) + finrank E W = finrank E (Fin N → E) := by
  have e := LinearMap.BilinForm.finrank_orthogonal (bJ_nondegenerate (N := N) E) W
  rw [antidiagonalPerp_eq_conj_orthogonal, finrank_conjSubmodule]
  have := Submodule.finrank_le W
  omega

theorem antidiagonalPerp_antitone {W W' : Submodule E (Fin N → E)} (h : W ≤ W') : antidiagonalPerp W' ≤ antidiagonalPerp W :=
  fun v hv w hw => hv w (h hw)

theorem le_antidiagonalPerp_antidiagonalPerp (W : Submodule E (Fin N → E)) : W ≤ antidiagonalPerp (antidiagonalPerp W) := by
  intro w hw u hu
  have := congrArg star (hu w hw)
  rw [star_sum, star_zero, ← Equiv.sum_comp Fin.revPerm] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem antidiagonalPerp_antidiagonalPerp (W : Submodule E (Fin N → E)) : antidiagonalPerp (antidiagonalPerp W) = W := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (le_antidiagonalPerp_antidiagonalPerp W) ?_
  have a := finrank_antidiagonalPerp_add_finrank W
  have b := finrank_antidiagonalPerp_add_finrank (antidiagonalPerp W)
  omega

end TwistedTraceFormula.C.AntidiagonalForm
end
end
section
open NumberField Matrix Module Set
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Ch
variable {K : Type} [Field K] {N k : ℕ}
def sb (K : Type) [Field K] (hk : k ≤ N) (j : Fin k) : Fin N → K := Pi.single (Fin.castLE hk j) 1
theorem linearIndependent_sb (hk : k ≤ N) : LinearIndependent K (sb K hk) := by
  have : sb K hk = (Pi.basisFun K (Fin N)) ∘ Fin.castLE hk := funext fun j => by simp [sb]
  rw [this]; exact (Pi.basisFun K (Fin N)).linearIndependent.comp _ (Fin.castLE_injective hk)
theorem span_range_sb_eq_stdW (hk : k ≤ N) : Submodule.span K (range (sb K hk)) = standardFlagSubspace K N k := by
  rw [standardFlagSubspace]; congr 1; ext v; constructor
  · rintro ⟨j, rfl⟩; exact ⟨Fin.castLE hk j, j.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
theorem columnMatrix_standardBasis_map {S : Type} [Semiring S] (φ : K →+* S) (hk : k ≤ N) :
    (columnMatrix₄ (sb K hk)).map φ = of fun a j => if a = Fin.castLE hk j then (1 : S) else 0 := by
  ext a j; simp only [columnMatrix₄, sb, map_apply, of_apply, Pi.single_apply]; split_ifs <;> simp
theorem diag_mul {S : Type} [CommSemiring S] (hk : k ≤ N) (e : Fin N → S) :
    diagonal e * (of fun a (j : Fin k) => if a = Fin.castLE hk j then (1 : S) else 0) =
      (of fun a (j : Fin k) => if a = Fin.castLE hk j then (1 : S) else 0) * diagonal (e ∘ Fin.castLE hk) := by
  ext a j; simp only [diagonal_mul, mul_diagonal, of_apply, Function.comp_apply]; split_ifs with h <;> simp [h]
theorem tr_mul {S : Type} [CommSemiring S] (hk : k ≤ N) :
    (of fun a (j : Fin k) => if a = Fin.castLE hk j then (1 : S) else 0)ᵀ *
      (of fun a (j : Fin k) => if a = Fin.castLE hk j then (1 : S) else 0) = 1 := by
  ext i j
  simp only [mul_apply, transpose_apply, of_apply, mul_ite, mul_one, mul_zero, one_apply]
  rw [Finset.sum_eq_single (Fin.castLE hk j)]
  · simp [(Fin.castLE_injective hk).eq_iff, eq_comm]
  · intro b _ hb; simp [hb]
  · simp
theorem nuR_standardBasis_of_inv_eq_diagonal [NumberField K] (hk : k ≤ N) (w : AutomorphicRepresentationsGL.RP K) (g : GL (Fin N) ℝ) (e : Fin N → ℝ)
    (he : (g⁻¹).val = diagonal e) : nuR w g (columnMatrix₄ (sb K hk)) = (∏ j, e (Fin.castLE hk j)) ^ 2 := by
  rw [nuR, columnMatrix_standardBasis_map, he, diag_mul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (of _), tr_mul,
    Matrix.one_mul, det_mul, det_transpose, det_diagonal, sq]; rfl
theorem conjTranspose_castLE_indicator_eq_transpose (hk : k ≤ N) : (of fun a (j : Fin k) => if a = Fin.castLE hk j then (1 : ℂ) else 0)ᴴ =
    (of fun a (j : Fin k) => if a = Fin.castLE hk j then (1 : ℂ) else 0)ᵀ := by
  ext i j; simp only [conjTranspose_apply, transpose_apply, of_apply]; split_ifs <;> simp
theorem nuC_standardBasis_of_inv_eq_diagonal [NumberField K] (hk : k ≤ N) (w : AutomorphicRepresentationsGL.CP K) (g : GL (Fin N) ℂ) (e : Fin N → ℝ)
    (he : (g⁻¹).val = diagonal fun i => (e i : ℂ)) : nuC w g (columnMatrix₄ (sb K hk)) = (∏ j, e (Fin.castLE hk j)) ^ 2 := by
  have hd : (diagonal ((fun i => (e i : ℂ)) ∘ Fin.castLE hk))ᴴ = diagonal ((fun i => (e i : ℂ)) ∘ Fin.castLE hk) := by
    rw [diagonal_conjTranspose]; congr 1; funext i; simp
  rw [nuC, columnMatrix_standardBasis_map, he, diag_mul, conjTranspose_mul, hd, conjTranspose_castLE_indicator_eq_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ (of _), tr_mul,
    Matrix.one_mul, det_mul, det_diagonal, ← sq]
  simp [← Complex.ofReal_prod, ← Complex.ofReal_pow]
open LocalHarmonicAnalysis.FlathNumberField in
theorem aT_val [NumberField K] (t : Fin N → ℝ) : (aT t : GL (Fin N) (AdeleRingProduct K)).val = Matrix.diagonal fun i => eA (t i) := rfl
open LocalHarmonicAnalysis.FlathNumberField in
theorem invR [NumberField K] (t : Fin N → ℝ) (w : AutomorphicRepresentationsGL.RP K) :
    (((tG (aT t : GL (Fin N) (AdeleRingProduct K))).1.1 w)⁻¹).val = diagonal fun i => Real.exp (-t i) := by
  show ((GeneralLinearGroup.map (eR w) (aT t : GL (Fin N) (AdeleRingProduct K)))⁻¹).val = _
  rw [← map_inv, aT_inv]; ext a b
  change eR w ((aT (-t) : GL (Fin N) (AdeleRingProduct K)).val a b) = _
  rw [aT_val, diagonal_apply, diagonal_apply]; split_ifs <;> simp [eA, eR]
open LocalHarmonicAnalysis.FlathNumberField in
theorem inv_tG_aT_complex_eq_diagonal_exp_neg [NumberField K] (t : Fin N → ℝ) (w : AutomorphicRepresentationsGL.CP K) :
    (((tG (aT t : GL (Fin N) (AdeleRingProduct K))).1.2 w)⁻¹).val = diagonal fun i => ((Real.exp (-t i) : ℝ) : ℂ) := by
  show ((GeneralLinearGroup.map (eC w) (aT t : GL (Fin N) (AdeleRingProduct K)))⁻¹).val = _
  rw [← map_inv, aT_inv]; ext a b
  change eC w ((aT (-t) : GL (Fin N) (AdeleRingProduct K)).val a b) = _
  rw [aT_val, diagonal_apply, diagonal_apply]; split_ifs <;> simp [eA, eC]
open LocalHarmonicAnalysis.FlathNumberField in
theorem snd_one [NumberField K] (t : Fin N → ℝ) : (tG (aT t : GL (Fin N) (AdeleRingProduct K))).2 = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  change (RingHom.snd _ _) ((aT t : GL (Fin N) (AdeleRingProduct K)).val a b) = (1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) a b
  rw [aT_val, diagonal_apply, one_apply]; split_ifs <;> simp [eA]
open LocalHarmonicAnalysis.FlathNumberField in
theorem deg_aT (h1 : DegreeInvariance) [NumberField K] (hk : k ≤ N) (t : Fin N → ℝ) :
    deg (tG (aT t : GL (Fin N) (AdeleRingProduct K))) (standardFlagSubspace K N k) =
      (Fintype.card (AutomorphicRepresentationsGL.RP K) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP K)) * ∑ j : Fin k, t (Fin.castLE hk j) -
        ∑ᶠ v : Pl K, Real.log (nuF v (1 : GL (Fin N) (Fv K v)) (columnMatrix₄ (sb K hk))) := by
  rw [← (h1 K N _).1 _ k (sb K hk) (linearIndependent_sb hk) (span_range_sb_eq_stdW hk), degB]
  have e : ∏ j : Fin k, Real.exp (-t (Fin.castLE hk j)) = Real.exp (-∑ j : Fin k, t (Fin.castLE hk j)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hR : ∀ w, Real.log (nuR w ((tG (aT t : GL (Fin N) (AdeleRingProduct K))).1.1 w) (columnMatrix₄ (sb K hk))) / 2 =
      -∑ j : Fin k, t (Fin.castLE hk j) := fun w => by
    rw [nuR_standardBasis_of_inv_eq_diagonal hk w _ _ (invR t w), e, Real.log_pow, Real.log_exp]; push_cast; ring
  have hC : ∀ w, Real.log (nuC w ((tG (aT t : GL (Fin N) (AdeleRingProduct K))).1.2 w) (columnMatrix₄ (sb K hk))) =
      -2 * ∑ j : Fin k, t (Fin.castLE hk j) := fun w => by
    rw [nuC_standardBasis_of_inv_eq_diagonal hk w _ (fun i => Real.exp (-t i)) (inv_tG_aT_complex_eq_diagonal_exp_neg t w), e, Real.log_pow, Real.log_exp]; push_cast; ring
  have hF : ∀ v : Pl K, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (tG (aT t : GL (Fin N) (AdeleRingProduct K))).2 = 1 := fun v => by
    rw [snd_one, map_one]
  simp only [hR, hC, hF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
end TwistedTraceFormula.C.Ch
end
end
section
open Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.IntervalPolygonConcatenation
open TwistedTraceFormula.C TwistedTraceFormula.C.MaximalDegreePolygon
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (D : DegF K V)

theorem exists_mid {A B : Submodule K V} (hAB : A ≤ B) (t : ℕ) (ht : finrank K A + t ≤ finrank K B) :
    ∃ U : Submodule K V, A ≤ U ∧ U ≤ B ∧ finrank K U = finrank K A + t := by
  induction t with
  | zero => exact ⟨A, le_refl _, hAB, rfl⟩
  | succ t ih =>
    obtain ⟨U, h1, h2, h3⟩ := ih (by omega)
    have hlt : U < B := lt_of_le_of_ne h2 (fun h => by rw [h] at h3; omega)
    obtain ⟨x, hxB, hxU⟩ := SetLike.exists_of_lt hlt
    refine ⟨U ⊔ Submodule.span K {x}, h1.trans le_sup_left, sup_le h2 ?_, ?_⟩
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [Submodule.finrank_sup_span_singleton hxU, h3]; omega

theorem le_relativeMaxDegree {A B U : Submodule K V} {j : ℕ} (h1 : A ≤ U) (h2 : U ≤ B) (h3 : finrank K U = finrank K A + j) :
    D.deg U - D.deg A ≤ D.relativeMaxDegree A B j := by
  refine le_csSup ⟨D.dm (finrank K A + j) - D.deg A, ?_⟩ ⟨U, ⟨h1, h2, h3⟩, rfl⟩
  rintro _ ⟨U', ⟨-, -, h⟩, rfl⟩
  have := deg_le_maxDegree D U'
  rw [h] at this
  simpa using this

theorem relativeMaxDegree_le {A B : Submodule K V} {j : ℕ} {y : ℝ} (hAB : A ≤ B) (hj : finrank K A + j ≤ finrank K B)
    (h : ∀ U : Submodule K V, A ≤ U → U ≤ B → finrank K U = finrank K A + j → D.deg U - D.deg A ≤ y) :
    D.relativeMaxDegree A B j ≤ y := by
  obtain ⟨U, h1, h2, h3⟩ := exists_mid hAB j hj
  refine csSup_le ⟨_, U, ⟨h1, h2, h3⟩, rfl⟩ ?_
  rintro _ ⟨U', ⟨a, b, c⟩, rfl⟩
  exact h U' a b c

theorem pI_eq_hull_relativeMaxDegree (A B : Submodule K V) (k : ℕ) :
    D.pI A B k = hull (finrank K B - finrank K A) (D.relativeMaxDegree A B) k := rfl

theorem relativeMaxDegree_bot_finrank (W : Submodule K V) : D.relativeMaxDegree ⊥ W (finrank K W) = D.deg W := by
  apply le_antisymm
  · refine relativeMaxDegree_le D bot_le (by simp) fun U _ h2 h3 => ?_
    have : U = W := Submodule.eq_of_le_of_finrank_eq h2 (by simpa using h3)
    rw [this, D.bot]; simp
  · have := le_relativeMaxDegree D (A := ⊥) (B := W) (U := W) (j := finrank K W) bot_le (le_refl _) (by simp)
    rwa [D.bot, sub_zero] at this

theorem relativeMaxDegree_top_zero (W : Submodule K V) : D.relativeMaxDegree W ⊤ 0 = 0 := by
  apply le_antisymm
  · refine relativeMaxDegree_le D le_top (by simpa using Submodule.finrank_le W) fun U h1 _ h3 => ?_
    have : W = U := Submodule.eq_of_le_of_finrank_eq h1 (by simpa using h3.symm)
    rw [this]; simp
  · have := le_relativeMaxDegree D (A := W) (B := ⊤) (U := W) (j := 0) (le_refl _) le_top (by simp)
    simpa using this

theorem dm_le_concat_polygons (W : Submodule K V) (m : ℕ) (hm : finrank K V = finrank K W + m) {k : ℕ} (hk : k ≤ finrank K V)
    (hc : IsConcaveUpTo (finrank K W + m) (cat (finrank K W) (hull (finrank K W) (D.relativeMaxDegree ⊥ W)) (hull m (D.relativeMaxDegree W ⊤)) (D.deg W)))
    (e : hull (finrank K W) (D.relativeMaxDegree ⊥ W) (finrank K W) = D.deg W + hull m (D.relativeMaxDegree W ⊤) 0)
    (z : hull m (D.relativeMaxDegree W ⊤) 0 = 0) :
    D.dm k ≤ cat (finrank K W) (hull (finrank K W) (D.relativeMaxDegree ⊥ W)) (hull m (D.relativeMaxDegree W ⊤)) (D.deg W) k := by
  obtain ⟨U, hU, eU, -⟩ := exists_deg_eq_maxDegree D hk
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hi : finrank K ↥(U ⊓ W) ≤ finrank K W := Submodule.finrank_mono inf_le_right
  have hw : finrank K W ≤ finrank K ↥(U ⊔ W) := Submodule.finrank_mono le_sup_right
  have hn := Submodule.finrank_le (U ⊔ W)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hw
  have a1 := le_relativeMaxDegree D (A := ⊥) (B := W) (U := U ⊓ W) (j := finrank K ↥(U ⊓ W)) bot_le inf_le_right (by simp)
  have a2 := le_relativeMaxDegree D (A := W) (B := ⊤) (U := U ⊔ W) (j := b) le_sup_right le_top hb
  have a3 := self_le_hull (D.relativeMaxDegree ⊥ W) hi
  have a4 := self_le_hull (n := m) (D.relativeMaxDegree W ⊤) (k := b) (by omega)
  have a5 := cat_major hc e hi (show b ≤ m by omega)
  rw [show finrank K ↥(U ⊓ W) + b = k by omega, z] at a5
  have s := D.submod U W
  rw [D.bot] at a1
  rw [← eU]
  linarith

end TwistedTraceFormula.C.IntervalPolygonConcatenation

namespace TwistedTraceFormula.C
open MaximalDegreePolygon IntervalPolygonConcatenation

theorem hn4 : PolygonConcatenation := by
  intro K V _ _ _ _ D W h1 h2 _ hs
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2.le
  have e1 : ∀ k, D.pI ⊥ W k = hull (finrank K W) (D.relativeMaxDegree ⊥ W) k := fun k => by rw [pI_eq_hull_relativeMaxDegree]; simp
  have e2 : ∀ k, D.pI W ⊤ k = hull m (D.relativeMaxDegree W ⊤) k := fun k => by
    rw [pI_eq_hull_relativeMaxDegree, finrank_top, show finrank K V - finrank K W = m by omega]
  simp only [e1, e2] at hs ⊢
  set g := hull (finrank K W) (D.relativeMaxDegree ⊥ W) with hg
  set h := hull m (D.relativeMaxDegree W ⊤) with hh
  have z : h 0 = 0 := by rw [hh, hull_zero, relativeMaxDegree_top_zero]
  have gt : g (finrank K W) = D.deg W := by rw [hg, hull_top, relativeMaxDegree_bot_finrank]
  have e : g (finrank K W) = D.deg W + h 0 := by rw [gt, z, add_zero]
  have cg : IsConcaveUpTo (finrank K W) g := hull_concave' _ _
  have ch : IsConcaveUpTo m h := hull_concave' _ _
  have cq : IsConcaveUpTo (finrank K W + m) (cat (finrank K W) g h (D.deg W)) := cc_cat cg ch e hs.le
  have cp : IsConcaveUpTo (finrank K V) D.p := polygon_concave D
  have up : ∀ k ≤ finrank K V, D.p k ≤ cat (finrank K W) g h (D.deg W) k := fun k hk => by
    rw [p_eq]
    refine hull_le_cc (hm ▸ cq) (fun i hi => ?_) hk
    exact dm_le_concat_polygons D W m hm hi cq e z
  have dp : ∀ i ≤ finrank K V, D.dm i ≤ D.p i := fun i hi => by
    rw [p_eq]; exact self_le_hull _ hi
  have lo1 : ∀ j ≤ finrank K W, g j ≤ D.p j := fun j hj => by
    refine hull_le_cc (cp.mono h2.le) (fun i hi => ?_) hj
    refine (relativeMaxDegree_le D bot_le (by simpa using hi) fun U _ _ h3 => ?_).trans (dp i (by omega))
    have := deg_le_maxDegree D U
    rw [h3] at this
    simpa [D.bot] using this
  have lo2 : ∀ j, j ≤ m → h j ≤ D.p (finrank K W + j) - D.deg W := fun j hj => by
    refine hull_le_cc (g := fun j => D.p (finrank K W + j) - D.deg W) (cp.shift _ hm.ge) (fun i hi => ?_) hj
    refine relativeMaxDegree_le D le_top (by simp; omega) fun U _ _ h3 => ?_
    have := deg_le_maxDegree D U
    rw [h3] at this
    have := dp (finrank K W + i) (by omega)
    linarith
  have p1 : ∀ j ≤ finrank K W, D.p j = g j := fun j hj =>
    le_antisymm (by simpa [cat_left hj] using up j (by omega)) (lo1 j hj)
  have p2 : ∀ j, finrank K W + j ≤ finrank K V → D.p (finrank K W + j) = D.deg W + h j := fun j hj => by
    apply le_antisymm
    · have := up _ hj
      rwa [cat_right e (by omega), show finrank K W + j - finrank K W = j by omega] at this
    · linarith [lo2 j (by omega)]
  refine ⟨p1, p2, ?_⟩
  have a := p1 (finrank K W - 1) (by omega)
  have b := p2 1 (by omega)
  have c := p1 _ (le_refl _)
  unfold DegF.gap
  rw [a, c, b, gt, z]
  ring

end TwistedTraceFormula.C
end
end
section
open Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.FlagDegreeComparison
open TwistedTraceFormula.C TwistedTraceFormula.C.MaximalDegreePolygon TwistedTraceFormula.C.IntervalPolygonConcatenation
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def Cmp (W W₂ U : Submodule K V) : Prop := U ≤ W ∨ (W ≤ U ∧ U ≤ W₂) ∨ W₂ ≤ U

theorem deg_le_of_flag (D : DegF K V) {W W₂ : Submodule K V} (hW : W ≤ W₂) {f : ℕ → ℝ} (hc : IsConcaveUpTo (finrank K V) f)
    (h : ∀ U, Cmp W W₂ U → D.deg U ≤ f (finrank K U)) (e1 : f (finrank K W) ≤ D.deg W)
    (e2 : f (finrank K W₂) ≤ D.deg W₂) (U : Submodule K V) : D.deg U ≤ f (finrank K U) := by
  set U₁ := U ⊓ W
  set U₀ := U ⊔ W
  set U₂ := U₀ ⊓ W₂
  set U₃ := U₀ ⊔ W₂
  have s1 := D.submod U W
  have s2 := D.submod U₀ W₂
  have b1 := h U₁ (Or.inl inf_le_right)
  have b2 := h U₂ (Or.inr (Or.inl ⟨le_inf le_sup_right hW, inf_le_right⟩))
  have b3 := h U₃ (Or.inr (Or.inr le_sup_right))
  have r1 : finrank K U₀ + finrank K U₁ = finrank K U + finrank K W := Submodule.finrank_sup_add_finrank_inf_eq U W
  have r2 : finrank K U₃ + finrank K U₂ = finrank K U₀ + finrank K W₂ := Submodule.finrank_sup_add_finrank_inf_eq U₀ W₂
  have l1 : finrank K U₁ ≤ finrank K W := Submodule.finrank_mono inf_le_right
  have l2 : finrank K W ≤ finrank K U₂ := Submodule.finrank_mono (le_inf le_sup_right hW)
  have l3 : finrank K U₂ ≤ finrank K W₂ := Submodule.finrank_mono inf_le_right
  have l4 : finrank K W₂ ≤ finrank K U₃ := Submodule.finrank_mono le_sup_right
  have l5 := Submodule.finrank_le U₃
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le l2
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le l4
  have i1 := incr hc (b := a) l1 (by omega)
  have i2 := incr hc (i := finrank K U₁ + a) (b := b) (j := finrank K W₂) (by omega) (by omega)
  rw [← ha] at i1
  rw [← hb] at i2
  rw [show finrank K U₁ + a + b = finrank K U by omega] at i2
  linarith

theorem p_cc (D : DegF K V) : IsConcaveUpTo (finrank K V) D.p := fun k h0 hk => by
  have := gap_nonneg D (show 1 ≤ k by omega) hk
  unfold DegF.gap at this
  linarith

theorem p_le_of_deg_le {D : DegF K V} {f : ℕ → ℝ} (hc : IsConcaveUpTo (finrank K V) f) (h : ∀ U, D.deg U ≤ f (finrank K U))
    {k : ℕ} (hk : k ≤ finrank K V) : D.p k ≤ f k := by
  rw [p_eq]
  refine hull_le_cc hc (fun j hj => ?_) hk
  obtain ⟨U, hU, e, -⟩ := exists_deg_eq_maxDegree D hj
  rw [← e, ← hU]
  exact h U

theorem p_eq_of_agree (D D' : DegF K V) {W W₂ : Submodule K V} (hW : W ≤ W₂)
    (ag : ∀ U, Cmp W W₂ U → D'.deg U = D.deg U) (e1 : D.deg W = D.p (finrank K W))
    (e2 : D.deg W₂ = D.p (finrank K W₂)) {k : ℕ} (hk : k ≤ finrank K V) : D'.p k = D.p k := by
  have cW : Cmp W W₂ W := Or.inl le_rfl
  have cW₂ : Cmp W W₂ W₂ := Or.inr (Or.inr le_rfl)
  have a : ∀ U, D'.deg U ≤ D.p (finrank K U) := deg_le_of_flag D' hW (p_cc D)
    (fun U hU => by rw [ag U hU]; exact deg_le_p D U) (by rw [ag W cW, e1]) (by rw [ag W₂ cW₂, e2])
  have le1 : ∀ k ≤ finrank K V, D'.p k ≤ D.p k := fun k hk => p_le_of_deg_le (p_cc D) a hk
  have f1 : D'.p (finrank K W) ≤ D.deg W := by rw [e1]; exact le1 _ (Submodule.finrank_le W)
  have f2 : D'.p (finrank K W₂) ≤ D.deg W₂ := by rw [e2]; exact le1 _ (Submodule.finrank_le W₂)
  have b : ∀ U, D.deg U ≤ D'.p (finrank K U) := deg_le_of_flag D hW (p_cc D')
    (fun U hU => by rw [← ag U hU]; exact deg_le_p D' U) f1 f2
  exact le_antisymm (le1 k hk) (p_le_of_deg_le (p_cc D') b hk)
end TwistedTraceFormula.C.FlagDegreeComparison
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace MatrixEntryBounds₄
open UnitaryWhittaker.O (HasMatrixDerivAt)
variable {n : ℕ} {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]
theorem matrixDeriv_mul {l m p : Type} [Fintype m] {Z : ℝ → Matrix l m ℂ} {W : ℝ → Matrix m p ℂ} {Z' W' t}
    (h : HasMatrixDerivAt Z Z' t) (h' : HasMatrixDerivAt W W' t) : HasMatrixDerivAt (fun s => Z s * W s) (Z' * W t + Z t * W') t := fun i k => by
  simp only [mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (h i l).mul (h' l k)
theorem MD_conjTranspose {l m : Type} {Z : ℝ → Matrix l m ℂ} {Z' t} (h : HasMatrixDerivAt Z Z' t) :
    HasMatrixDerivAt (fun s => (Z s)ᴴ) Z'ᴴ t := fun i k => by
  simpa [conjTranspose_apply] using (h k i).star
theorem gram_der {U : Matrix (Fin n) I ℂ} {D : Matrix I κ ℂ} {D' : Matrix κ I ℂ} {Y : Matrix (Fin n) (Fin n) ℂ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) (hD : D * D' = 1) (hD' : D' * D = 1) (hY : Yᴴ = Y)
    (hM : HasMatrixDerivAt M (-Y) 0) (h0 : M 0 = 1) :
    HasDerivAt (fun t => Real.log (((M t * (U * D))ᴴ * (M t * (U * D))).det.re))
      (-2 * (trace (Uᴴ * Y * U)).re) 0 := by
  set A := U * D with hA
  set X := Uᴴ * Y * U with hX
  have hP : HasMatrixDerivAt (fun t => M t * A) (-Y * A) 0 := by
    have := matrixDeriv_mul hM (UnitaryWhittaker.O.HasMatrixDerivAt.const A 0)
    simpa using this
  have hG := matrixDeriv_mul (MD_conjTranspose hP) hP
  simp only [h0, Matrix.one_mul] at hG
  set G := fun t => (M t * A)ᴴ * (M t * A) with hGd
  have eG0 : G 0 = Dᴴ * D := by
    simp only [hGd, h0, Matrix.one_mul, hA, conjTranspose_mul]
    calc _ = Dᴴ * (Uᴴ * U) * D := by simp only [Matrix.mul_assoc, conjTranspose_one, Matrix.one_mul]
      _ = _ := by rw [hU, Matrix.mul_one]
  have eG' : (-Y * A)ᴴ * A + Aᴴ * (-Y * A) = (-2 : ℂ) • (Dᴴ * X * D) := by
    have a1 : (-Y * A)ᴴ * A = -(Aᴴ * Y * A) := by
      rw [Matrix.neg_mul, conjTranspose_neg, conjTranspose_mul, hY, Matrix.neg_mul]
    have a2 : Aᴴ * (-Y * A) = -(Aᴴ * Y * A) := by rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    have a3 : Aᴴ * Y * A = Dᴴ * X * D := by simp only [hA, hX, conjTranspose_mul, Matrix.mul_assoc]
    rw [a1, a2, a3, show (-2 : ℂ) = -1 + -1 by norm_num, add_smul]; simp
  rw [eG'] at hG
  have hd := UnitaryWhittaker.O.HasMatrixDerivAt.det hG
  set Gi := D' * D'ᴴ with hGi
  have e1 : G 0 * Gi = 1 := by
    rw [eG0, hGi]
    calc _ = Dᴴ * (D * D') * D'ᴴ := by simp only [Matrix.mul_assoc]
      _ = (D' * D)ᴴ := by rw [hD, Matrix.mul_one, conjTranspose_mul]
      _ = 1 := by rw [hD', conjTranspose_one]
  have eadj : adjugate (G 0) = (G 0).det • Gi := by
    calc adjugate (G 0) = adjugate (G 0) * (G 0 * Gi) := by rw [e1, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have etr : trace (adjugate (G 0) * ((-2 : ℂ) • (Dᴴ * X * D))) = (G 0).det * (-2 * trace X) := by
    have a : Gi * (Dᴴ * X * D) = D' * (X * D) := by
      calc Gi * (Dᴴ * X * D) = D' * ((D'ᴴ * Dᴴ) * (X * D)) := by simp only [hGi, Matrix.mul_assoc]
        _ = _ := by rw [← conjTranspose_mul, hD, conjTranspose_one, Matrix.one_mul]
    have b : trace (D' * (X * D)) = trace X := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hD, Matrix.mul_one]
    rw [eadj, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, a, b]
    simp only [smul_eq_mul]
  have hh : (G 0)ᴴ = G 0 := by rw [eG0]; simp [conjTranspose_mul]
  have hr : star (G 0).det = (G 0).det := by rw [← det_conjTranspose, hh]
  obtain ⟨r, hr'⟩ := Complex.conj_eq_iff_real.1 hr
  have hne : r ≠ 0 := by
    rintro rfl
    have := congrArg det e1
    rw [det_mul, det_one, hr'] at this
    simp at this
  have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).log (by
    simpa [Function.comp, hr'] using hne)
  refine h1.congr_deriv ?_
  rw [etr]
  simp only [Function.comp, hr', Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp
  field_simp
end MatrixEntryBounds₄
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace MatrixEntryBounds₄
def sI (R : Type) [Zero R] [One R] (N i : ℕ) : Matrix (Fin N) {a : Fin N // (a : ℕ) < i} R :=
  of fun a c => if a = c.1 then 1 else 0
variable {N i : ℕ}
theorem mul_initialInclusion_apply {R κ : Type} [Semiring R] (A : Matrix κ (Fin N) R) (a) (c : {a : Fin N // (a : ℕ) < i}) :
    (A * sI R N i) a c = A a c.1 := by
  simp [mul_apply, sI]
theorem initialInclusion_mul_apply {R : Type} [Semiring R] {κ : Type} (B : Matrix {a : Fin N // (a : ℕ) < i} κ R) (a j) :
    (sI R N i * B) a j = if h : (a : ℕ) < i then B ⟨a, h⟩ j else 0 := by
  rw [mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp [sI]
    · intro c _ hc
      have : a ≠ c.1 := fun e => hc (Subtype.ext e.symm)
      simp [sI, this]
    · simp
  · refine Finset.sum_eq_zero fun c _ => ?_
    have : a ≠ c.1 := fun e => h (e ▸ c.2)
    simp [sI, this]
theorem conjTranspose_initialInclusion_mul_apply {κ : Type} (B : Matrix (Fin N) κ ℂ) (c : {a : Fin N // (a : ℕ) < i}) (b) :
    ((sI ℂ N i)ᴴ * B) c b = B c.1 b := by
  simp [mul_apply, sI, conjTranspose_apply, apply_ite]
theorem conjTranspose_sI_mul_self : (sI ℂ N i)ᴴ * sI ℂ N i = 1 := by
  ext c d
  rw [conjTranspose_initialInclusion_mul_apply]
  by_cases h : c = d
  · subst h; simp [sI]
  · have : c.1 ≠ d.1 := fun e => h (Subtype.ext e)
    simp [sI, h, this]
theorem sI_map_ringHom {R S : Type} [Semiring R] [Semiring S] (f : R →+* S) : (sI R N i).map f = sI S N i := by
  ext a c
  simp only [sI, map_apply, of_apply]
  split_ifs <;> simp
theorem tri {R : Type} [CommRing R] {g : Matrix (Fin N) (Fin N) R} (h : g.IsUpperTriangular) :
    g * sI R N i = sI R N i * g.submatrix Subtype.val Subtype.val := by
  ext a c
  rw [mul_initialInclusion_apply]
  refine Eq.trans ?_ (initialInclusion_mul_apply (g.submatrix Subtype.val Subtype.val) a c).symm
  split_ifs with e
  · rfl
  · exact h (show c.1 < a from Fin.lt_def.2 (lt_of_lt_of_le c.2 (not_lt.1 e)))
theorem trace_initialInclusion_compression (Z : Matrix (Fin N) (Fin N) ℂ) :
    trace ((sI ℂ N i)ᴴ * Z * sI ℂ N i) = ∑ a : Fin N, if (a : ℕ) < i then Z a a else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun a : Fin N => (a : ℕ) < i) _ (fun x => by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.diag_apply, mul_initialInclusion_apply, conjTranspose_initialInclusion_mul_apply]
variable {K : Type} [Field K] [NumberField K]
theorem basisDegree_mul_jC (x : AutomorphicRepresentationsGL.GA K (Fin N)) (w : AutomorphicRepresentationsGL.CP K) (g : GL (Fin N) ℂ) {k : ℕ} (B : Matrix (Fin N) (Fin k) K) :
    degB (x * AutomorphicRepresentationsGL.jC w g) B = degB x B + Real.log (nuC w (x.1.2 w) B) - Real.log (nuC w (x.1.2 w * g) B) := by
  have e1 : (x * AutomorphicRepresentationsGL.jC w g).1.1 = x.1.1 := by simp [AutomorphicRepresentationsGL.jC]
  have e2 : (x * AutomorphicRepresentationsGL.jC w g).2 = x.2 := by simp [AutomorphicRepresentationsGL.jC]
  have e3 : ∀ w', w' ≠ w → (x * AutomorphicRepresentationsGL.jC w g).1.2 w' = x.1.2 w' := fun w' h => by simp [AutomorphicRepresentationsGL.jC, h]
  have e4 : (x * AutomorphicRepresentationsGL.jC w g).1.2 w = x.1.2 w * g := by simp [AutomorphicRepresentationsGL.jC]
  have hs : ∑ w', (Real.log (nuC w' ((x * AutomorphicRepresentationsGL.jC w g).1.2 w') B) - Real.log (nuC w' (x.1.2 w') B)) =
      Real.log (nuC w (x.1.2 w * g) B) - Real.log (nuC w (x.1.2 w) B) := by
    rw [Finset.sum_eq_single w, e4]
    · intro w' _ h; rw [e3 w' h, sub_self]
    · simp
  rw [Finset.sum_sub_distrib] at hs
  unfold degB
  rw [e1, e2]
  linarith
theorem std_bas (K : Type) [Field K] (N i : ℕ) :
    ∃ (T : Matrix {a : Fin N // (a : ℕ) < i} (Fin (finrank K (standardFlagSubspace K N i))) K)
      (T' : Matrix (Fin (finrank K (standardFlagSubspace K N i))) {a : Fin N // (a : ℕ) < i} K),
      columnMatrix₄ (fun j => ((Module.finBasis K (standardFlagSubspace K N i) j : standardFlagSubspace K N i) : Fin N → K)) = sI K N i * T ∧
      T * T' = 1 ∧ T' * T = 1 := by
  let v : {a : Fin N // (a : ℕ) < i} → (Fin N → K) := fun c => Pi.single c.1 1
  have hli : LinearIndependent K v := by
    have := (Pi.basisFun K (Fin N)).linearIndependent.comp (Subtype.val : {a : Fin N // (a : ℕ) < i} → _)
      Subtype.val_injective
    convert this using 1
    ext c; simp [v]
  have hs : Submodule.span K (Set.range v) = standardFlagSubspace K N i := by
    unfold standardFlagSubspace
    congr 1
    ext y
    simp [v]
  let e : Basis _ K (standardFlagSubspace K N i) := (Basis.span hli).map (LinearEquiv.ofEq _ _ hs)
  have he : ∀ c, ((e c : standardFlagSubspace K N i) : Fin N → K) = v c := fun c => by simp [e, Basis.span_apply]
  let f := Module.finBasis K (standardFlagSubspace K N i)
  refine ⟨e.toMatrix f, f.toMatrix e, ?_, e.toMatrix_mul_toMatrix_flip f, f.toMatrix_mul_toMatrix_flip e⟩
  ext a j
  have h := e.sum_toMatrix_smul_self f j
  have h2 := congrArg (fun u : standardFlagSubspace K N i => (u : Fin N → K) a) h
  simp only [Submodule.coe_sum, Submodule.coe_smul, he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
    Pi.single_apply] at h2
  rw [mul_apply]
  show ((f j : standardFlagSubspace K N i) : Fin N → K) a = _
  rw [← h2]
  exact Finset.sum_congr rfl fun c _ => by simp only [sI, of_apply]; rw [mul_comm]
theorem inv_eq_conjTranspose_of_mem_KU {k : GL (Fin N) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) : (k⁻¹).val = k.valᴴ := by
  have h : k.valᴴ * k.val = 1 := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk
  calc (k⁻¹).val = (k.valᴴ * k.val) * (k⁻¹).val := by rw [h, Matrix.one_mul]
    _ = k.valᴴ * (k.val * (k⁻¹).val) := Matrix.mul_assoc _ _ _
    _ = k.valᴴ := by rw [Units.mul_inv, Matrix.mul_one]
theorem matrixDeriv_inv_expG (Y : Matrix (Fin N) (Fin N) ℂ) : UnitaryWhittaker.O.HasMatrixDerivAt (fun t => ((AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val) (-Y) 0 := fun a b => by
  have h := AutomorphicRepresentationsGL.Loc.exp_deriv Y 0 a b
  rw [← neg_zero] at h
  simpa [AutomorphicRepresentationsGL.Loc.expG_zero, ← AutomorphicRepresentationsGL.Loc.expG_neg, Function.comp_def] using h.scomp 0 (hasDerivAt_neg 0)
theorem tri_inv {b : GL (Fin N) ℂ} (hb : b.val.IsUpperTriangular) : (b⁻¹).val.IsUpperTriangular := by
  let _ : Invertible b.val := b.invertible
  have := Matrix.blockTriangular_inv_of_blockTriangular hb
  rwa [← Matrix.coe_units_inv] at this
end MatrixEntryBounds₄
open MatrixEntryBounds₄ in
theorem der : DegreeHermitianDerivative := by
  intro K _ _ N i x w b k Y hY hb hk hx
  obtain ⟨T, T', hB, h1, h2⟩ := std_bas K N i
  set B := columnMatrix₄ (fun j => ((Module.finBasis K (standardFlagSubspace K N i) j : standardFlagSubspace K N i) : Fin N → K)) with hBd
  set S := sI ℂ N i with hS
  let Tc := T.map (AutomorphicRepresentationsGL.coE w)
  let Tc' := T'.map (AutomorphicRepresentationsGL.coE w)
  have hT1 : Tc * Tc' = 1 := by
    simp only [Tc, Tc']; rw [← Matrix.map_mul, h1]; simp
  have hT2 : Tc' * Tc = 1 := by
    simp only [Tc, Tc']; rw [← Matrix.map_mul, h2]; simp
  let E : Matrix {a : Fin N // (a : ℕ) < i} {a : Fin N // (a : ℕ) < i} ℂ := (b⁻¹).val.submatrix Subtype.val Subtype.val
  let F : Matrix {a : Fin N // (a : ℕ) < i} {a : Fin N // (a : ℕ) < i} ℂ := b.val.submatrix Subtype.val Subtype.val
  have t1 : b.val * S = S * F := tri hb
  have t2 : (b⁻¹).val * S = S * E := tri (tri_inv hb)
  have cancel : ∀ {P Q : Matrix {a : Fin N // (a : ℕ) < i} {a : Fin N // (a : ℕ) < i} ℂ}, S * P = S * Q → P = Q := fun {P Q} h => by
    have := congrArg (fun Z => Sᴴ * Z) h
    simpa only [← Matrix.mul_assoc, conjTranspose_sI_mul_self, hS, Matrix.one_mul] using this
  have hEF : E * F = 1 := cancel (by
    rw [Matrix.mul_one, ← Matrix.mul_assoc, ← t2, Matrix.mul_assoc, ← t1, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul])
  have hFE : F * E = 1 := cancel (by
    rw [Matrix.mul_one, ← Matrix.mul_assoc, ← t1, Matrix.mul_assoc, ← t2, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul])
  let D := E * Tc
  let D' := Tc' * F
  have hD : D * D' = 1 := by
    calc D * D' = E * (Tc * Tc') * F := by simp only [D, D', Matrix.mul_assoc]
      _ = 1 := by rw [hT1, Matrix.mul_one, hEF]
  have hD' : D' * D = 1 := by
    calc D' * D = Tc' * (F * E) * Tc := by simp only [D, D', Matrix.mul_assoc]
      _ = 1 := by rw [hFE, Matrix.mul_one, hT2]
  let U := (k⁻¹).val * S
  have hki : (k⁻¹).val = k.valᴴ := inv_eq_conjTranspose_of_mem_KU hk
  have hkk : k.val * k.valᴴ = 1 := by rw [← hki]; exact Units.mul_inv k
  have hU : Uᴴ * U = 1 := by
    calc Uᴴ * U = Sᴴ * (k.val * k.valᴴ) * S := by
          simp only [U, conjTranspose_mul, hki, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hkk, Matrix.mul_one]; exact conjTranspose_sI_mul_self
  have key := gram_der hU hD hD' hY (matrixDeriv_inv_expG Y) (by simp [AutomorphicRepresentationsGL.Loc.expG_zero])
  have hmap : B.map (AutomorphicRepresentationsGL.coE w) = S * Tc := by
    rw [hB, Matrix.map_mul, sI_map_ringHom]
  have hinv : ∀ t, ((x.1.2 w * AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w) = ((AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val * (U * D) := fun t => by
    rw [hx, hmap]
    simp only [_root_.mul_inv_rev, Units.val_mul, U, D, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (b⁻¹).val, t2, Matrix.mul_assoc]
  have fn : (fun t : ℝ => deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y t)) (standardFlagSubspace K N i)) = fun t =>
      (degB x B + Real.log (nuC w (x.1.2 w) B)) -
        Real.log ((((((AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val * (U * D))ᴴ * (((AutomorphicRepresentationsGL.matrixExpGL Y t)⁻¹).val * (U * D))).det).re) := by
    funext t
    show degB _ B = _
    rw [basisDegree_mul_jC]
    unfold nuC
    rw [hinv t]
  rw [fn]
  refine (key.const_sub _).congr_deriv ?_
  have e : Uᴴ * Y * U = Sᴴ * (k.val * Y * (k⁻¹).val) * S := by
    simp only [U, conjTranspose_mul, hki, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, trace_initialInclusion_compression]
  ring
end C
end TwistedTraceFormula
end
end
