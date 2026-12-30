import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.LocalComponent
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl cj)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
section alg
variable {H Y Y' Q : Type} [Group H] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y']
  [AddCommGroup Q] [Module ℂ Q]
theorem irred_of (σ : Representation ℂ H Y) (h : σ.IsIrreducible) : (Nontrivial Y) ∧
    ∀ U : Submodule ℂ Y, (∀ g, ∀ y ∈ U, σ g y ∈ U) → U = ⊥ ∨ U = ⊤ := by
  refine ⟨?_, fun U hU => ?_⟩
  · by_contra e
    rw [not_nontrivial_iff_subsingleton] at e
    obtain ⟨a, b, ne⟩ := (inferInstance : Nontrivial (Subrepresentation σ))
    refine ne (le_antisymm (fun x hx => ?_) fun x hx => ?_)
    · rw [Subsingleton.elim x 0]; exact b.toSubmodule.zero_mem
    · rw [Subsingleton.elim x 0]; exact a.toSubmodule.zero_mem
  · let R : Subrepresentation σ := ⟨U, fun g y hy => hU g y hy⟩
    rcases IsSimpleOrder.eq_bot_or_eq_top R with e | e
    · left
      exact congrArg Subrepresentation.toSubmodule e
    · right
      exact congrArg Subrepresentation.toSubmodule e
theorem back (σ : Representation ℂ H Y) (σ' : Representation ℂ H Y') (ρ : H → Q →ₗ[ℂ] Q)
    (hσ : ∀ U : Submodule ℂ Y, (∀ g, ∀ y ∈ U, σ g y ∈ U) → U = ⊥ ∨ U = ⊤) (𝓣 : Set (Y →ₗ[ℂ] Q))
    (hT : ∀ T ∈ 𝓣, ∀ g m, T (σ g m) = ρ g (T m)) (T' : Y' →ₗ[ℂ] Q) (hT' : ∀ g m, T' (σ' g m) = ρ g (T' m))
    (hS : ∀ y, T' y ∈ Submodule.span ℂ {y | ∃ T ∈ 𝓣, y ∈ LinearMap.range T}) (y₀ : Y') (h0 : T' y₀ ≠ 0) :
    ∃ f : Y' →ₗ[ℂ] Y, f ≠ 0 ∧ ∀ g y, f (σ' g y) = σ g (f y) := by
  obtain ⟨p, h1, h2⟩ := AutomorphicRepresentationsGL.Loc.exists_back' (fun i : H => LinearMap.graph (ρ i))
    (fun i y h => by simpa [LinearMap.mem_graph_iff] using h) (fun i => σ i) (fun W hW => hσ W fun g y hy => hW g y hy) 𝓣
    (fun T h i m => by simp [LinearMap.mem_graph_iff, hT T h]) rfl (hS y₀) h0
  refine ⟨p ∘ₗ T', fun e => h2 (by simpa using DFunLike.congr_fun e y₀), fun g y => ?_⟩
  simp only [LinearMap.comp_apply, hT']
  exact h1 g _ (hS y) _ (by simp [LinearMap.mem_graph_iff])
end alg
section mod
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {W V : Submodule ℂ (Fa K n)} {v : Pl K} {Y Y' : Type} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Y'] [Module ℂ Y'] {σ : Representation ℂ (GLv (Fin n) v) Y} {σ' : Representation ℂ (GLv (Fin n) v) Y'}
def Good (W V : Submodule ℂ (Fa K n)) (σ : Representation ℂ (GLv (Fin n) v) Y) (T : Y →ₗ[ℂ] Fa K n) : Prop :=
  ∀ y, T y ∈ V ∧ ∀ g, T (σ g y) - rt (finitePlaceEmbeddingGL v g) (T y) ∈ W
def Gens (W V : Submodule ℂ (Fa K n)) (σ : Representation ℂ (GLv (Fin n) v) Y) : Set (Fa K n) :=
  (W : Set (Fa K n)) ∪ {φ | ∃ T, Good W V σ T ∧ φ ∈ LinearMap.range T}
def LocalComponentSpan (W V : Submodule ℂ (Fa K n)) (σ : Representation ℂ (GLv (Fin n) v) Y) : Submodule ℂ (Fa K n) :=
  Submodule.span ℂ (Gens W V σ)
theorem W_le : W ≤ LocalComponentSpan W V σ := fun φ h => Submodule.subset_span (Or.inl h)
theorem localIsotypic_le (h : W ≤ V) : LocalComponentSpan W V σ ≤ V := Submodule.span_le.2 (by
  rintro φ (a | ⟨T, hT, y, rfl⟩)
  · exact h a
  · exact (hT y).1)
structure IsLocalCommutingOperator (W V : Submodule ℂ (Fa K n)) (v : Pl K) (o : Fa K n → Fa K n) : Prop where
  add : ∀ a ∈ V, ∀ b ∈ V, o (a + b) = o a + o b
  smul : ∀ (c : ℂ), ∀ a ∈ V, o (c • a) = c • o a
  mv : ∀ a ∈ V, o a ∈ V
  mw : ∀ a ∈ W, o a ∈ W
  comm : ∀ g, ∀ a ∈ V, o (rt (finitePlaceEmbeddingGL v g) a) = rt (finitePlaceEmbeddingGL v g) (o a)
theorem IsLocalCommutingOperator.good {o} (ho : IsLocalCommutingOperator W V v o) (hWV : W ≤ V) (hV : ∀ g, ∀ a ∈ V, rt (finitePlaceEmbeddingGL v g) a ∈ V) {T : Y →ₗ[ℂ] Fa K n}
    (hT : Good W V σ T) : ∃ T' : Y →ₗ[ℂ] Fa K n, Good W V σ T' ∧ ∀ y, T' y = o (T y) := by
  refine ⟨{ toFun := fun y => o (T y), map_add' := fun a b => ?_, map_smul' := fun c a => ?_ }, fun y => ⟨?_, fun g => ?_⟩,
    fun y => rfl⟩
  · rw [map_add, ho.add _ (hT a).1 _ (hT b).1]
  · rw [map_smul, ho.smul _ _ (hT a).1]; rfl
  · exact ho.mv _ (hT y).1
  · show o (T (σ g y)) - rt (finitePlaceEmbeddingGL v g) (o (T y)) ∈ W
    have w := (hT y).2 g
    have e : T (σ g y) = (T (σ g y) - rt (finitePlaceEmbeddingGL v g) (T y)) + rt (finitePlaceEmbeddingGL v g) (T y) := by abel
    rw [← ho.comm g _ (hT y).1, e, ho.add _ (hWV w) _ (hV g _ (hT y).1), add_sub_cancel_right]
    exact ho.mw _ w
theorem IsLocalCommutingOperator.stable {o} (ho : IsLocalCommutingOperator W V v o) (hWV : W ≤ V) (hV : ∀ g, ∀ a ∈ V, rt (finitePlaceEmbeddingGL v g) a ∈ V) {φ}
    (hφ : φ ∈ LocalComponentSpan W V σ) : o φ ∈ LocalComponentSpan W V σ := by
  suffices φ ∈ V ∧ o φ ∈ LocalComponentSpan W V σ from this.2
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with a | ⟨T, hT, y, rfl⟩
    · exact ⟨hWV a, W_le (ho.mw _ a)⟩
    · obtain ⟨T', h1, h2⟩ := ho.good hWV hV hT
      exact ⟨(hT y).1, Submodule.subset_span (Or.inr ⟨T', h1, y, h2 y⟩)⟩
  | zero =>
    have := ho.smul 0 0 (zero_mem _)
    simp only [zero_smul] at this
    exact ⟨zero_mem _, by rw [this]; exact zero_mem _⟩
  | add x y _ _ a b => exact ⟨add_mem a.1 b.1, by rw [ho.add _ a.1 _ b.1]; exact add_mem a.2 b.2⟩
  | smul c x _ a => exact ⟨V.smul_mem c a.1, by rw [ho.smul _ _ a.1]; exact Submodule.smul_mem _ c a.2⟩
theorem rt_jF_mem_SS (hW : ∀ g, ∀ a ∈ W, rt (finitePlaceEmbeddingGL v g) a ∈ W) (g) {φ} (hφ : φ ∈ LocalComponentSpan W V σ) : rt (finitePlaceEmbeddingGL v g) φ ∈ LocalComponentSpan W V σ := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with a | ⟨T, hT, y, rfl⟩
    · exact W_le (hW g _ a)
    · have e : rt (finitePlaceEmbeddingGL v g) (T y) = T (σ g y) - (T (σ g y) - rt (finitePlaceEmbeddingGL v g) (T y)) := by abel
      rw [e]
      exact sub_mem (Submodule.subset_span (Or.inr ⟨T, hT, _, rfl⟩)) (W_le ((hT y).2 g))
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul c x _ a => exact Submodule.smul_mem _ c a
theorem isLocalCommutingOperator_rightTranslate {x : GK K n} (hx : ∀ g, x * finitePlaceEmbeddingGL v g = finitePlaceEmbeddingGL v g * x) (hV : ∀ a ∈ V, rt x a ∈ V) (hW : ∀ a ∈ W, rt x a ∈ W) :
    IsLocalCommutingOperator W V v (rt x) where
  add a _ b _ := rfl
  smul c a _ := rfl
  mv := hV
  mw := hW
  comm g a _ := by rw [← AutomorphicRepresentationsGL.Loc.rightTranslate_mul_eq, ← AutomorphicRepresentationsGL.Loc.rightTranslate_mul_eq, hx]
theorem comm_12 {a b : GK K n} (h : a.2 = 1) (h' : b.1 = 1) : a * b = b * a :=
  Prod.ext (by simp [h']) (by simp [h])
theorem op_lie {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) (X : Matrix (Fin n) (Fin n) 𝕜) (hj : ∀ x, (j x).2 = 1)
    (hd : ∀ a ∈ V, ∀ g, DifferentiableAt ℝ (fun t : ℝ => a (g * j (matrixExpGL X t))) 0) (hV : ∀ a ∈ V, lieDerivativeAlong j X a ∈ V)
    (hW : ∀ a ∈ W, lieDerivativeAlong j X a ∈ W) : IsLocalCommutingOperator W V v (lieDerivativeAlong j X) where
  add a ha b hb := funext fun g => deriv_fun_add (hd a ha g) (hd b hb g)
  smul c a ha := funext fun g => deriv_const_mul c (hd a ha g)
  mv := hV
  mw := hW
  comm g a _ := funext fun x => by
    show deriv _ 0 = deriv _ 0
    congr 1
    funext t
    show a (x * j _ * finitePlaceEmbeddingGL v g) = a (x * finitePlaceEmbeddingGL v g * j _)
    rw [mul_assoc, mul_assoc, comm_12 (hj _) (AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst v g)]
end mod
end AutomorphicRepComparison.LocalComponent
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical ContDiff Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.LocalComponent
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl cj)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem diff_of {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) (c0 : ArchimedeanMatrixAlgebra₂ K n) (L : (Fin n → Fin n → 𝕜) →L[ℝ] ArchimedeanMatrixAlgebra₂ K n)
    (e : ∀ x : GLFin n 𝕜, c0 + L x.val = rI (j x).1) (hj : ∀ x, (j x).2 = 1) {φ : Fa K n} (h : RankinSelbergTheory.Sm φ)
    (X : Matrix (Fin n) (Fin n) 𝕜) (g : GK K n) : DifferentiableAt ℝ (fun t : ℝ => φ (g * j (matrixExpGL X t))) 0 := by
  have hs : SmoothG (fun x : GLFin n 𝕜 => φ (g * j x)) := by
    refine ⟨fun x => RankinSelbergTheory.lc φ g (c0 + L x), (h g).comp (contDiff_const.add L.contDiff).contDiffOn fun x hx => ?_, fun x => ?_⟩
    · exact ⟨_, (e (GeneralLinearGroup.mkOfDetNeZero (of x) hx)).symm⟩
    · have e1 : c0 + L (fun a b => x.val a b) = rI (j x).1 := e x
      show _ = RankinSelbergTheory.lc φ g (c0 + L (fun a b => x.val a b))
      rw [e1, RankinSelbergTheory.A1.localChart_matrixRealisation]
      have e2 : j x = ((j x).1, 1) := Prod.ext rfl (hj x)
      exact congrArg (fun z => φ (g * z)) e2
  have := AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG hs X 1
  simp only [one_mul] at this
  exact this.differentiableAt
def lR (w : RP K) : (Fin n → Fin n → ℝ) →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K n := LinearMap.inl ℝ _ _ ∘ₗ
  LinearMap.single ℝ (fun _ : RP K => Matrix (Fin n) (Fin n) ℝ) w ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap
def lC (w : CP K) : (Fin n → Fin n → ℂ) →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K n := LinearMap.inr ℝ _ _ ∘ₗ
  LinearMap.single ℝ (fun _ : CP K => Matrix (Fin n) (Fin n) ℂ) w ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap
def cC : (Fin n → Fin n → ℂ) →ₗ[ℝ] (Fin n → Fin n → ℂ) where
  toFun x a b := conj (x a b)
  map_add' x y := by funext a b; simp
  map_smul' c x := by funext a b; simp
theorem eR (w : RP K) (x : GLFin n ℝ) : 1 - lR w (1 : Matrix (Fin n) (Fin n) ℝ) + lR w x.val = rI (jR w x).1 := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · show 1 - Pi.single (M := fun _ : RP K => Matrix (Fin n) (Fin n) ℝ) w 1 v +
      Pi.single (M := fun _ : RP K => Matrix (Fin n) (Fin n) ℝ) w x.val v =
      (Pi.mulSingle (M := fun _ : RP K => GLFin n ℝ) w x v).val
    by_cases q : v = w
    · subst q; simp
    · simp [q]
  · show (1 : Matrix (Fin n) (Fin n) ℂ) - 0 + 0 = 1
    simp
theorem eC (w : CP K) (x : GLFin n ℂ) : 1 - lC w (1 : Matrix (Fin n) (Fin n) ℂ) + lC w x.val = rI (jC w x).1 := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · show (1 : Matrix (Fin n) (Fin n) ℝ) - 0 + 0 = 1
    simp
  · show 1 - Pi.single (M := fun _ : CP K => Matrix (Fin n) (Fin n) ℂ) w 1 v +
      Pi.single (M := fun _ : CP K => Matrix (Fin n) (Fin n) ℂ) w x.val v =
      (Pi.mulSingle (M := fun _ : CP K => GLFin n ℂ) w x v).val
    by_cases q : v = w
    · subst q; simp
    · simp [q]
theorem differentiableAt_realPlace_exp {φ : Fa K n} (h : RankinSelbergTheory.Sm φ) (w : RP K) (X g) : DifferentiableAt ℝ (fun t : ℝ => φ (g * jR w (matrixExpGL X t))) 0 :=
  diff_of (jR w) _ (LinearMap.toContinuousLinearMap (lR w)) (eR w) (fun _ => rfl) h X g
theorem dC {φ : Fa K n} (h : RankinSelbergTheory.Sm φ) (w : CP K) (X g) : DifferentiableAt ℝ (fun t : ℝ => φ (g * jC w (matrixExpGL X t))) 0 :=
  diff_of (jC w) _ (LinearMap.toContinuousLinearMap (lC w)) (eC w) (fun _ => rfl) h X g
theorem dJ {φ : Fa K n} (h : RankinSelbergTheory.Sm φ) (w : CP K) (X g) :
    DifferentiableAt ℝ (fun t : ℝ => φ (g * (jC w).comp (cj n) (matrixExpGL X t))) 0 :=
  diff_of ((jC w).comp (cj n)) _ (LinearMap.toContinuousLinearMap (lC w ∘ₗ cC)) (fun x => eC w (cj n x)) (fun _ => rfl) h X g
variable {W V : Submodule ℂ (Fa K n)} {v : Pl K} {Y Y' : Type} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Y'] [Module ℂ Y'] {σ : Representation ℂ (GLv (Fin n) v) Y} {σ' : Representation ℂ (GLv (Fin n) v) Y'}
theorem rtF {U : Submodule ℂ (Fa K n)} (hU : IsAdelicLieCompactSubmodule U) (g) (a) (ha : a ∈ U) : rt (finitePlaceEmbeddingGL v g) a ∈ U :=
  (hU a ha).2.2 (finitePlaceEmbeddingGL v g).2
theorem stb_SS (hW : IsAdelicLieCompactSubmodule W) (hV : IsAdelicLieCompactSubmodule V) (hWV : W ≤ V) (hsm : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) : IsAdelicLieCompactSubmodule (LocalComponentSpan W V σ) := by
  intro φ hφ
  have L : ∀ {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) (X : Matrix (Fin n) (Fin n) 𝕜), (∀ x, (j x).2 = 1) →
      (∀ a ∈ V, ∀ g, DifferentiableAt ℝ (fun t : ℝ => a (g * j (matrixExpGL X t))) 0) → (∀ a ∈ V, lieDerivativeAlong j X a ∈ V) →
      (∀ a ∈ W, lieDerivativeAlong j X a ∈ W) → lieDerivativeAlong j X φ ∈ LocalComponentSpan W V σ := fun j X a b c d =>
    (op_lie j X a b c d).stable hWV (rtF hV) hφ
  refine ⟨⟨fun w X => L _ X (fun _ => rfl) (fun a h => differentiableAt_realPlace_exp (hsm a h) w X) (fun a h => (hV a h).1.1 w X)
      (fun a h => (hW a h).1.1 w X), fun w => ⟨fun X => L _ X (fun _ => rfl) (fun a h => dC (hsm a h) w X)
      (fun a h => ((hV a h).1.2 w).1 X) (fun a h => ((hW a h).1.2 w).1 X), fun X => L _ X (fun _ => rfl)
      (fun a h => dJ (hsm a h) w X) (fun a h => ((hV a h).1.2 w).2 X) (fun a h => ((hW a h).1.2 w).2 X)⟩⟩,
    fun k hk => ?_, fun h => ?_⟩
  · exact (isLocalCommutingOperator_rightTranslate (fun g => comm_12 rfl (AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst v g)) (fun a ha => (hV a ha).2.1 k hk)
      (fun a ha => (hW a ha).2.1 k hk)).stable hWV (rtF hV) hφ
  · set b := LocalHarmonicAnalysis.NumberFieldFlath.cA v ((1, h) : GK K n) with hb
    set a : GK K n := (1, h) * (finitePlaceEmbeddingGL v b)⁻¹ with ha
    have a1 : a = (1, a.2) := Prod.ext (by simp [ha, AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) rfl
    have am : a ∈ (LocalHarmonicAnalysis.NumberFieldFlath.cA (n := n) v).ker := by
      rw [MonoidHom.mem_ker, ha, map_mul, map_inv, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self, ← hb, mul_inv_cancel]
    have e : ((1, h) : GK K n) = a * finitePlaceEmbeddingGL v b := by rw [ha, inv_mul_cancel_right]
    have ak : ∀ g, a * finitePlaceEmbeddingGL v g = finitePlaceEmbeddingGL v g * a := fun g => (LocalHarmonicAnalysis.NumberFieldFlath.isLocalProductRight_finitePlace v).comm ⟨a, am⟩ g
    rw [e, AutomorphicRepresentationsGL.Loc.rightTranslate_mul_eq]
    refine (isLocalCommutingOperator_rightTranslate ak (fun f hf => ?_) (fun f hf => ?_)).stable hWV (rtF hV)
      (rt_jF_mem_SS (rtF hW) b hφ)
    · rw [a1]; exact (hV f hf).2.2 _
    · rw [a1]; exact (hW f hf).2.2 _
theorem core (hI : IsIrreducibleAdelicSubquotient W V) (hsm : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) (h1 : IsSubquotientLocalComponent W V v σ) (h2 : IsSubquotientLocalComponent W V v σ')
    (hσ : ∀ U : Submodule ℂ Y, (∀ g, ∀ y ∈ U, σ g y ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ f : Y' →ₗ[ℂ] Y, f ≠ 0 ∧ ∀ g y, f (σ' g y) = σ g (f y) := by
  obtain ⟨hW, hV, hlt, hmin⟩ := hI
  have hWV := hlt.le
  obtain ⟨T, ⟨y₀, hy₀⟩, hT⟩ := h1
  obtain ⟨T', ⟨z₀, hz₀⟩, hT'⟩ := h2
  have hS : LocalComponentSpan W V σ = V := (hmin _ (stb_SS hW hV hWV hsm) W_le (localIsotypic_le hWV)).resolve_left fun e =>
    hy₀ (e ▸ Submodule.subset_span (Or.inr ⟨T, hT, y₀, rfl⟩))
  refine back σ σ' (fun g => W.mapQ W (AutomorphicRepresentationsGL.Loc.rtL (finitePlaceEmbeddingGL v g)) fun a ha => rtF hW g a ha)
    hσ {S | ∃ T, Good W V σ T ∧ S = W.mkQ ∘ₗ T} ?_ (W.mkQ ∘ₗ T') ?_ ?_ z₀ ?_
  · rintro _ ⟨T, hT, rfl⟩ g m
    exact (Submodule.Quotient.eq W).2 ((hT m).2 g)
  · intro g m
    exact (Submodule.Quotient.eq W).2 ((hT' m).2 g)
  · intro y
    have le : LocalComponentSpan W V σ ≤ (Submodule.span ℂ {y | ∃ T ∈ {S | ∃ T, Good W V σ T ∧ S = W.mkQ ∘ₗ T},
        y ∈ LinearMap.range T}).comap W.mkQ := Submodule.span_le.2 (by
      rintro φ (a | ⟨T, hT, y, rfl⟩)
      · have z : W.mkQ φ = 0 := (Submodule.Quotient.mk_eq_zero W).2 a
        rw [SetLike.mem_coe, Submodule.mem_comap, z]
        exact zero_mem _
      · exact Submodule.subset_span ⟨_, ⟨T, hT, rfl⟩, y, rfl⟩)
    exact le (by rw [hS]; exact (hT' y).1)
  · exact fun e => hz₀ ((Submodule.Quotient.mk_eq_zero W).1 e)
end AutomorphicRepComparison.LocalComponent
end
end
