import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.ScalarSubquotient
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.IwasawaDecomposition
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.SmoothFiniteFunctions
section
open Submodule
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.LeviCentreFiniteness
section orbit
variable {X : Type} [AddCommGroup X] [Module ℂ X]
theorem fd_sets (S : X → Submodule ℂ X) (R : Set X) (h : ∀ x ∈ R, FiniteDimensional ℂ (S x)) (t : Finset X)
    (l : (t : Set X) ⊆ R) : FiniteDimensional ℂ (t.sup S : Submodule ℂ X) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; infer_instance
  | insert a t _ ih =>
    rw [Finset.sup_insert]
    have := h a (l (by simp))
    have := ih fun x hx => l (by simp [Finset.mem_coe.1 hx])
    exact Submodule.finiteDimensional_sup _ _
theorem fd_orbit {ι : Type} (A : ι → X →ₗ[ℂ] X) (R : Submodule ℂ X) [FiniteDimensional ℂ R]
    (h : ∀ x ∈ R, FiniteDimensional ℂ (span ℂ (Set.range fun c => A c x))) :
    FiniteDimensional ℂ (span ℂ (⋃ c, A c '' (R : Set X))) := by
  classical
  obtain ⟨s, hs⟩ := (fg_iff_finiteDimensional R).2 inferInstance
  have l : (s : Set X) ⊆ R := by rw [← hs]; exact subset_span
  have := fd_sets (fun x => span ℂ (Set.range fun c => A c x)) R h s l
  refine finiteDimensional_of_le (span_le.2 (Set.iUnion_subset fun c => ?_) :
    _ ≤ s.sup fun x => span ℂ (Set.range fun c => A c x))
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, ← hs] at hx
  induction hx using span_induction with
  | mem x a => exact (Finset.le_sup (f := fun x => span ℂ (Set.range fun c => A c x)) a) (subset_span ⟨c, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | smul a x _ p => rw [map_smul]; exact smul_mem _ _ p
variable {H : Type} [CommGroup H] (T : H →* Module.End ℂ X)
def HasFiniteDimensionalOrbit (S : Set H) (x : X) : Prop := FiniteDimensional ℂ (span ℂ ((fun s => T s x) '' S))
def OrbitSpan₄ (A : Set X) : Submodule ℂ X := span ℂ {y | ∃ h, ∃ a ∈ A, y = T h a}
variable {T} {A : Set X}
theorem T_comm (a b : H) (x : X) : T a (T b x) = T b (T a x) := by
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
theorem Xz_stab (h : H) {x : X} (hx : x ∈ OrbitSpan₄ T A) : T h x ∈ OrbitSpan₄ T A := by
  induction hx using span_induction with
  | mem y a =>
    obtain ⟨g, a, ha, rfl⟩ := a
    exact subset_span ⟨h * g, a, ha, by rw [map_mul, Module.End.mul_apply]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | smul a x _ p => rw [map_smul]; exact smul_mem _ _ p
theorem Xz_mem {a : X} (h : a ∈ A) : a ∈ OrbitSpan₄ T A := subset_span ⟨1, a, h, by simp⟩
theorem fd_gen (S : Set H) (hA : ∀ a ∈ A, HasFiniteDimensionalOrbit T S a) : ∀ x ∈ OrbitSpan₄ T A, HasFiniteDimensionalOrbit T S x := by
  intro x hx
  induction hx using span_induction with
  | mem y h =>
    obtain ⟨g, a, ha, rfl⟩ := h
    have := hA a ha
    unfold HasFiniteDimensionalOrbit at this ⊢
    refine finiteDimensional_of_le (span_le.2 ?_ : _ ≤ (span ℂ ((fun s => T s a) '' S)).map (T g))
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨T s a, subset_span ⟨s, hs, rfl⟩, T_comm _ _ _⟩
  | zero =>
    unfold HasFiniteDimensionalOrbit
    refine finiteDimensional_of_le (span_le.2 ?_ : _ ≤ (⊥ : Submodule ℂ X))
    rintro _ ⟨s, hs, rfl⟩
    simp
  | add x y _ _ p q =>
    unfold HasFiniteDimensionalOrbit at p q ⊢
    refine finiteDimensional_of_le (span_le.2 ?_ : _ ≤ span ℂ ((fun s => T s x) '' S) ⊔ span ℂ ((fun s => T s y) '' S))
    rintro _ ⟨s, hs, rfl⟩
    simp only [map_add]
    exact add_mem_sup (subset_span ⟨s, hs, rfl⟩) (subset_span ⟨s, hs, rfl⟩)
  | smul a x _ p =>
    unfold HasFiniteDimensionalOrbit at p ⊢
    refine finiteDimensional_of_le (span_le.2 ?_ : _ ≤ span ℂ ((fun s => T s x) '' S))
    rintro _ ⟨s, hs, rfl⟩
    simp only [map_smul]
    exact smul_mem _ _ (subset_span ⟨s, hs, rfl⟩)
theorem fd_sup {S S' : Subgroup H} (h : ∀ x ∈ OrbitSpan₄ T A, HasFiniteDimensionalOrbit T S x) (h' : ∀ x ∈ OrbitSpan₄ T A, HasFiniteDimensionalOrbit T S' x) :
    ∀ x ∈ OrbitSpan₄ T A, HasFiniteDimensionalOrbit T (S ⊔ S' : Subgroup H) x := by
  intro x hx
  have fd : FiniteDimensional ℂ (span ℂ ((fun s => T s x) '' (S' : Set H))) := h' x hx
  have le : span ℂ ((fun s => T s x) '' (S' : Set H)) ≤ OrbitSpan₄ T A :=
    span_le.2 (by rintro _ ⟨s, _, rfl⟩; exact Xz_stab s hx)
  have := fd_orbit (fun c : S => T c.1) (span ℂ ((fun s => T s x) '' (S' : Set H))) fun y hy => by
    have := h y (le hy)
    unfold HasFiniteDimensionalOrbit at this
    rwa [Set.image_eq_range] at this
  unfold HasFiniteDimensionalOrbit
  refine finiteDimensional_of_le (span_le.2 ?_ : _ ≤ span ℂ (⋃ c : S, (T c.1) '' ((span ℂ ((fun s => T s x) '' (S' : Set H)) : Submodule ℂ X) : Set X)))
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 hz
  exact subset_span (Set.mem_iUnion.2 ⟨⟨a, ha⟩, T b x, subset_span ⟨b, hb, rfl⟩, by
    simp only [map_mul, Module.End.mul_apply]⟩)
theorem fd_fin {I : Type} (s : Finset I) (S : I → Subgroup H) (h : ∀ i, ∀ x ∈ OrbitSpan₄ T A, HasFiniteDimensionalOrbit T (S i) x) :
    ∀ x ∈ OrbitSpan₄ T A, HasFiniteDimensionalOrbit T (s.sup S : Subgroup H) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x _
    unfold HasFiniteDimensionalOrbit
    rw [Finset.sup_empty, Subgroup.coe_bot, Set.image_singleton]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  | insert a t _ ih =>
    rw [Finset.sup_insert]
    exact fd_sup (h a) ih
theorem fd_index (B : Subgroup H) [Finite (H ⧸ B)] (R : Submodule ℂ X) [FiniteDimensional ℂ R]
    (st : ∀ b ∈ B, ∀ y ∈ R, T b y ∈ R) {x : X} (hx : x ∈ R) : HasFiniteDimensionalOrbit T Set.univ x := by
  have := fd_orbit (fun q : H ⧸ B => T q.out) R fun y _ => FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  unfold HasFiniteDimensionalOrbit
  refine finiteDimensional_of_le (span_le.2 ?_ : _ ≤ span ℂ (⋃ q : H ⧸ B, (T q.out) '' (R : Set X)))
  rintro _ ⟨h, -, rfl⟩
  have b : (h : H ⧸ B).out⁻¹ * h ∈ B := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  exact subset_span (Set.mem_iUnion.2 ⟨(h : H ⧸ B), _, st _ b x hx, by
    simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]⟩)
end orbit
theorem flow_gen {Z : Type} (U : Submodule ℂ (Z → ℂ)) [FiniteDimensional ℂ U] (a : ℝ → Z → Z) (a0 : ∀ x, a 0 x = x)
    (D : (Z → ℂ) → Z → ℂ) (st : ∀ φ ∈ U, D φ ∈ U)
    (hd : ∀ φ ∈ U, ∀ x t, HasDerivAt (fun t => φ (a t x)) (D φ (a t x)) t) (t : ℝ) : ∀ φ ∈ U, (fun x => φ (a t x)) ∈ U := by
  let b := Module.finBasis ℂ U
  let L : (Fin (Module.finrank ℂ U) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ U) → ℂ) := ContinuousLinearMap.pi fun i =>
    ∑ c, b.repr ⟨_, st _ (b i).2⟩ c • ContinuousLinearMap.proj c
  have k : ∀ i, (fun x => (b i).1 (a t x)) ∈ U := fun i => by
    have : (fun x => (b i).1 (a t x)) = ∑ c, NormedSpace.exp (t • L) (Pi.single c 1) i • (b c).1 := funext fun g => by
      have := ScalarSubquotient.eq_exp_smul_apply_of_hasDerivAt_linear L (y := fun t i => (b i).1 (a t g)) (fun t => hasDerivAt_pi.2 fun i => by
        refine (hd _ (b i).2 g t).congr_deriv ?_
        have := congrFun (congrArg Subtype.val (b.sum_repr ⟨_, st _ (b i).2⟩)) (a t g)
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at this
        rw [← this]
        simp [L]) t
      have e := congrFun this i
      rw [pi_eq_sum_univ' (fun i => (b i).1 (a 0 g)), map_sum] at e
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a0] at e ⊢
      exact e.trans (Finset.sum_congr rfl fun c _ => mul_comm _ _)
    rw [this]
    exact U.sum_mem fun c _ => U.smul_mem _ (b c).2
  intro φ h
  have e := congrArg Subtype.val (b.sum_repr ⟨φ, h⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at e
  have : (fun x => φ (a t x)) = ∑ c, b.repr ⟨φ, h⟩ c • (fun x => (b c).1 (a t x)) := funext fun x => by
    have := congrFun e (a t x)
    simpa only [Finset.sum_apply, Pi.smul_apply] using this.symm
  rw [this]
  exact U.sum_mem fun c _ => U.smul_mem _ (k c)
end AutomorphicRepComparison.V.LeviCentreFiniteness
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V.LeviCentreFiniteness
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero expG_val mem_unitaryMaximalCompact lD)
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt)
open RamanujanSelberg.CapelliOperatorCalculus (Q RightLieDerivative ElementaryMatrixOperator SmoothFunctionEnd capelliColumnDet_elementaryMatrixOperator_val Q_val dd)
open SymplecticTransfer (rt)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc dlt)
open Cen
variable {K : Type} [Field K] [NumberField K]
section fin
variable {n : ℕ}
theorem fin_add {φ ψ : Fa K n} (a : Fin' φ) (b : Fin' ψ) : Fin' (φ + ψ) := ((InducedModule.finC K n).1 φ ψ a b).1
theorem fin_smul (c : ℂ) {φ : Fa K n} (a : Fin' φ) : Fin' (c • φ) := by
  have := ((InducedModule.finC K n).1 _ φ ((InducedModule.finC K n).2.1 c) a).2
  convert this using 1 <;> exact funext fun _ => rfl
theorem fin_zero : Fin' (0 : Fa K n) := (InducedModule.finC K n).2.1 0
theorem finiteUnder_of_finiteVector {φ : Fa K n} (a : Fin' φ) : IsRightTranslationFinite (StandardMaximalCompactAdelic K n) φ := ((InducedModule.finC K n).2.2.1 φ a).2.1
theorem finiteVector_rightTranslate_maximalCompact {φ : Fa K n} (a : Fin' φ) {k} (h : k ∈ StandardMaximalCompactAdelic K n) : Fin' (rt k φ) := ((InducedModule.finC K n).2.2.1 φ a).2.2.2.1 k h
end fin
variable {r : ℕ} {m : Fin r → ℕ}
section levi
theorem leviEmbedding_mul₄ (y y' : AdelicLevi K m) : adelicBlockDiagonal₂ (y * y') = adelicBlockDiagonal₂ y * adelicBlockDiagonal₂ y' := ((InducedModule.grp K r m).2.2.1 y y').1
theorem leviModulus_mul₃ (y y' : AdelicLevi K m) : dlt (y * y') = dlt y * dlt y' := ((InducedModule.grp K r m).2.2.1 y y').2.1
theorem leviModulus_ne_zero₃ (y : AdelicLevi K m) : dlt y ≠ 0 := ((InducedModule.grp K r m).2.2.1 y 1).2.2
theorem leviEmbedding_one₂ : adelicBlockDiagonal₂ (1 : AdelicLevi K m) = 1 := (InducedModule.grp K r m).2.2.2.1
theorem hasAdelicLeviComponent_leviEmbedding (y : AdelicLevi K m) : HasAdelicLeviComponent (adelicBlockDiagonal₂ y) y := (InducedModule.grp K r m).2.1 y
theorem leviEmbedding_mem_maximalCompact₂ {y : AdelicLevi K m} (h : ∀ i, y i ∈ StandardMaximalCompactAdelic K _) : adelicBlockDiagonal₂ y ∈ StandardMaximalCompactAdelic K _ := (InducedModule.grp K r m).2.2.2.2.2.2.2.2.1 y h
theorem leviModulus_eq_one_of_maximalCompact {y : AdelicLevi K m} (h : ∀ i, y i ∈ StandardMaximalCompactAdelic K _) : dlt y = 1 :=
  (((InducedModule.grp K r m).2.2.2.2.2.2.2.1 _ y (hasAdelicLeviComponent_leviEmbedding y)).2.2 (leviEmbedding_mem_maximalCompact₂ h)).2
theorem slc_rt_levG (y' : AdelicLevi K m) (φ : Fa K (∑ i, m i)) : slc (rt (adelicBlockDiagonal₂ y') φ) = dlt y' • rt y' (slc φ) := funext fun y => by
  show (dlt y)⁻¹ * φ (adelicBlockDiagonal₂ y * adelicBlockDiagonal₂ y') = dlt y' * ((dlt (y * y'))⁻¹ * φ (adelicBlockDiagonal₂ (y * y')))
  rw [leviEmbedding_mul₄, leviModulus_mul₃, mul_inv, ← mul_assoc, ← mul_assoc, mul_comm (dlt y'), mul_assoc (dlt y)⁻¹, mul_inv_cancel₀ (leviModulus_ne_zero₃ y'), mul_one]
end levi
def rtM (y : AdelicLevi K m) : Module.End ℂ (AdelicLeviFunction K m) := LinearMap.funLeft ℂ ℂ (· * y)
theorem leviRightTranslate_apply (y : AdelicLevi K m) (Φ : AdelicLeviFunction K m) : rtM y Φ = rt y Φ := rfl
section upd
theorem update_mul_mulSingle (y : AdelicLevi K m) (i : Fin r) (h k : GK K (m i)) :
    Function.update y i h * Pi.mulSingle i k = Function.update y i (h * k) := funext fun l => by
  by_cases e : l = i
  · subst e; simp
  · simp [e]
theorem mul_mulSingle_eq_update (y : AdelicLevi K m) (i : Fin r) (k : GK K (m i)) : y * Pi.mulSingle i k = Function.update y i (y i * k) := by
  rw [← update_mul_mulSingle, Function.update_eq_self]
theorem vr_mul_mulSingle (Φ : AdelicLeviFunction K m) (i : Fin r) (y : AdelicLevi K m) (k : GK K (m i)) : vr Φ i (y * Pi.mulSingle i k) = vr Φ i y :=
  funext fun h => by simp only [vr, mul_mulSingle_eq_update, Function.update_idem]
theorem inVariable_rightTranslate_mulSingle (Φ : AdelicLeviFunction K m) (i : Fin r) (y : AdelicLevi K m) (k : GK K (m i)) :
    vr (rt (Pi.mulSingle i k) Φ) i y = rt k (vr Φ i y) := funext fun h => by
  show Φ (Function.update y i h * Pi.mulSingle i k) = Φ (Function.update y i (h * k))
  rw [update_mul_mulSingle]
theorem vr_apply_self (Φ : AdelicLeviFunction K m) (i : Fin r) (y : AdelicLevi K m) : vr Φ i y (y i) = Φ y := by
  show Φ (Function.update y i (y i)) = Φ y
  rw [Function.update_eq_self]
end upd
variable {𝕜 : Type} [RCLike 𝕜]
section ops
variable (i : Fin r) (j : GLFin (m i) 𝕜 →* GK K (m i))
def lfM (X : SquareMatrix₇ (m i) 𝕜) (Φ : AdelicLeviFunction K m) : AdelicLeviFunction K m := fun y => lieDerivativeAlong j X (vr Φ i y) (y i)
def holomorphicCentralDerivInVariable (Φ : AdelicLeviFunction K m) : AdelicLeviFunction K m := fun y => HolomorphicCentralDerivative j (vr Φ i y) (y i)
def evM {Φ : AdelicLeviFunction K m} (s : ∀ y, SmoothAt j (vr Φ i y)) : SmoothFunctionEnd 𝕜 (m i) →ₗ[ℂ] AdelicLeviFunction K m where
  toFun P y := (P ⟨_, RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt (s y) (y i)⟩).1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end ops
theorem holomorphicCentralDerivInVariable_mem (J : ∀ n, GLFin n 𝕜 →* GK K n) {i : Fin r} (hn : 0 < m i) {U : Submodule ℂ (AdelicLeviFunction K m)} {Φ : AdelicLeviFunction K m}
    (s : ∀ y, SmoothAt (J (m i)) (vr Φ i y)) (h1 : Φ ∈ U) (h : ∀ u, blockCapelliOperator J i u Φ ∈ U) : holomorphicCentralDerivInVariable i (J (m i)) Φ ∈ U := by
  have := trace_mem hn (ElementaryMatrixOperator : _ → _ → SmoothFunctionEnd 𝕜 (m i)) (evM i (J (m i)) s) U (fun u => ?_) ?_
  · rw [← map_sum, show ∑ a : Fin (m i), single a a (1 : 𝕜) = 1 from by
      rw [← diagonal_one, ← sum_single_eq_diagonal]] at this
    convert this using 1
    funext y
    refine Eq.trans ?_ (Q_val 1 ⟨_, RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt (s y) (y i)⟩ 1).symm
    simp only [lD_at_one_eq_lieD, holomorphicCentralDerivInVariable, HolomorphicCentralDerivative, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  · convert h u using 1
    funext y
    show _ = capelli (J (m i)) u (vr Φ i y) (y i)
    rw [RamanujanSelberg.CapelliAlongHomomorphism.cap_one]
    exact congrFun (capelliColumnDet_elementaryMatrixOperator_val u ⟨_, RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt (s y) (y i)⟩) 1
  · convert h1 using 1
    funext y
    show vr Φ i y (y i * J (m i) 1) = Φ y
    rw [map_one, mul_one, vr_apply_self]
end AutomorphicRepComparison.V.LeviCentreFiniteness
end
end
