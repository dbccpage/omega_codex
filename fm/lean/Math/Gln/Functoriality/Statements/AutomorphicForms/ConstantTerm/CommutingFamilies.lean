import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.ScalarSubquotient
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Admissibility
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.SmoothKFinite
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.CommutingFamilies
variable {M : Type} [AddCommGroup M] [Module ℂ M]
def StZ (Z : Set (Module.End ℂ M)) (U : Submodule ℂ M) : Prop := ∀ z ∈ Z, ∀ v ∈ U, z v ∈ U
def FZ (Z : Set (Module.End ℂ M)) : Submodule ℂ M where
  carrier := {v | ∃ U : Submodule ℂ M, FiniteDimensional ℂ U ∧ v ∈ U ∧ StZ Z U}
  add_mem' := by
    rintro a b ⟨U, fU, hU, sU⟩ ⟨W, fW, hW, sW⟩
    refine ⟨U ⊔ W, inferInstance, Submodule.add_mem_sup hU hW, fun z hz v hv => ?_⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (sU z hz p hp) (sW z hz q hq)
  zero_mem' := ⟨⊥, inferInstance, Submodule.zero_mem _, fun z _ v hv => by
    rw [(Submodule.mem_bot ℂ).1 hv, map_zero]; exact Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c a ⟨U, fU, hU, sU⟩
    exact ⟨U, fU, U.smul_mem c hU, sU⟩
theorem apply_mem_finitePart_of_commute {Z : Set (Module.End ℂ M)} (b : Module.End ℂ M) (hb : ∀ z ∈ Z, z * b = b * z) {v : M} (h : v ∈ FZ Z) :
    b v ∈ FZ Z := by
  obtain ⟨U, fU, hU, sU⟩ := h
  refine ⟨U.map b, inferInstance, Submodule.mem_map_of_mem hU, ?_⟩
  rintro z hz _ ⟨p, hp, rfl⟩
  have e : z (b p) = b (z p) := LinearMap.congr_fun (hb z hz) p
  rw [e]
  exact Submodule.mem_map_of_mem (sU z hz p hp)
def hull (Z : Set (Module.End ℂ M)) (U : Submodule ℂ M) : Submodule ℂ M := sInf {W | U ≤ W ∧ StZ Z W}
theorem le_hull (Z : Set (Module.End ℂ M)) (U : Submodule ℂ M) : U ≤ hull Z U := le_sInf fun _ h => h.1
theorem hull_le {Z : Set (Module.End ℂ M)} {U W : Submodule ℂ M} (h : U ≤ W) (s : StZ Z W) : hull Z U ≤ W := sInf_le ⟨h, s⟩
theorem st_hull (Z : Set (Module.End ℂ M)) (U : Submodule ℂ M) : StZ Z (hull Z U) := fun z hz v hv => by
  refine (Submodule.mem_sInf).2 fun W hW => hW.2 z hz v ((Submodule.mem_sInf).1 hv W hW)
theorem exists_st {Z : Set (Module.End ℂ M)} (N : Submodule ℂ M) (hN : N.FG) :
    N ≤ FZ Z → ∃ W : Submodule ℂ M, FiniteDimensional ℂ W ∧ N ≤ W ∧ StZ Z W := by
  induction N, hN using Submodule.fg_induction with
  | singleton x =>
    intro h
    obtain ⟨U, fU, hU, sU⟩ := h (Submodule.mem_span_singleton_self x)
    exact ⟨U, fU, (Submodule.span_singleton_le_iff_mem _ _).2 hU, sU⟩
  | sup A B _ _ hA hB =>
    intro h
    obtain ⟨U, fU, hU, sU⟩ := hA (le_sup_left.trans h)
    obtain ⟨W, fW, hW, sW⟩ := hB (le_sup_right.trans h)
    refine ⟨U ⊔ W, inferInstance, sup_le_sup hU hW, fun z hz v hv => ?_⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (sU z hz p hp) (sW z hz q hq)
theorem hull_fd {Z : Set (Module.End ℂ M)} {U : Submodule ℂ M} (f : FiniteDimensional ℂ U) (h : U ≤ FZ Z) :
    FiniteDimensional ℂ (hull Z U) := by
  obtain ⟨W, fW, hW, sW⟩ := exists_st U (Module.Finite.iff_fg.1 f) h
  exact Submodule.finiteDimensional_of_le (hull_le hW sW)
theorem hull_st {Z Z' : Set (Module.End ℂ M)} {U : Submodule ℂ M} (hc : ∀ a ∈ Z, ∀ b ∈ Z', a * b = b * a) (s : StZ Z' U) :
    StZ Z' (hull Z U) := by
  intro b hb v hv
  have : hull Z U ≤ (hull Z U).comap b := by
    refine hull_le (fun p hp => le_hull Z U (s b hb p hp)) fun a ha p hp => ?_
    show b (a p) ∈ hull Z U
    have e : a (b p) = b (a p) := LinearMap.congr_fun (hc a ha b hb) p
    rw [← e]
    exact st_hull Z U a ha _ hp
  exact this hv
theorem hull_le_finitePart_of_commute {Z Z' : Set (Module.End ℂ M)} {U : Submodule ℂ M} (hc : ∀ a ∈ Z, ∀ b ∈ Z', b * a = a * b) (h : U ≤ FZ Z') :
    hull Z U ≤ FZ Z' :=
  hull_le h fun a ha v hv => apply_mem_finitePart_of_commute a (fun b hb => hc a ha b hb) hv
theorem common {ι : Type} [Finite ι] (Z : ι → Set (Module.End ℂ M)) (hc : ∀ t t', ∀ a ∈ Z t, ∀ b ∈ Z t', a * b = b * a)
    (x : M) (hx : ∀ t, x ∈ FZ (Z t)) : ∃ U : Submodule ℂ M, FiniteDimensional ℂ U ∧ x ∈ U ∧ ∀ t, StZ (Z t) U := by
  cases nonempty_fintype ι
  have P : ∀ s : Finset ι, ∃ U : Submodule ℂ M, FiniteDimensional ℂ U ∧ x ∈ U ∧ (∀ t, U ≤ FZ (Z t)) ∧ ∀ t ∈ s, StZ (Z t) U := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Submodule.span ℂ {x}, inferInstance, Submodule.mem_span_singleton_self x,
        fun t => (Submodule.span_singleton_le_iff_mem _ _).2 (hx t), fun t h => absurd h (Finset.notMem_empty t)⟩
    | insert a s _ ih =>
      obtain ⟨U, fU, hU, FU, sU⟩ := ih
      refine ⟨hull (Z a) U, hull_fd fU (FU a), le_hull _ _ hU, fun t => hull_le_finitePart_of_commute (fun p hp q hq => hc t a q hq p hp) (FU t), fun t ht => ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | h
      · exact st_hull _ _
      · exact hull_st (hc a t) (sU t h)
  obtain ⟨U, f, h, _, s⟩ := P Finset.univ
  exact ⟨U, f, h, fun t => s t (Finset.mem_univ t)⟩
end AutomorphicRepComparison.V.CommutingFamilies
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V.CommutingFamilies
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt elementaryLieDerivative cj)
open RamanujanSelberg.CapelliOperatorCalculus (ElementaryMatrixOperator SmoothFunctionEnd elementaryMatrixOperator_gl_relations)
open AutomorphicRepComparison.Cen (evL trace_mem)
open AutomorphicRepComparison.CapelliCasimir₂
open DeterminantTwist₂ (cx)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {Y : Type}
def evY {v : Y → Fa K n} (s : ∀ y, SmoothAt j (v y)) : SmoothFunctionEnd 𝕜 n →ₗ[ℂ] (Y → Fa K n) := LinearMap.pi fun y => evL (s y)
theorem familyEval_capelliDet {v : Y → Fa K n} (s : ∀ y, SmoothAt j (v y)) (u : ℂ) :
    evY s (RamanujanSelberg.capelliColumnDet (ElementaryMatrixOperator : _ → _ → SmoothFunctionEnd 𝕜 n) u) = fun y => capelli j u (v y) := funext fun y => ev_cap (s y) u
theorem familyEval_one {v : Y → Fa K n} (s : ∀ y, SmoothAt j (v y)) : evY s (1 : SmoothFunctionEnd 𝕜 n) = v := funext fun y => ev_one (s y)
theorem familyEval_trace {v : Y → Fa K n} (s : ∀ y, SmoothAt j (v y)) :
    evY s (∑ a, (ElementaryMatrixOperator a a : SmoothFunctionEnd 𝕜 n)) = fun y => TT j (v y) := funext fun y => by
  show evL (s y) _ = _
  rw [map_sum]
  simp only [ev_E]
  rfl
theorem trace_family_mem_of_capelli_mem (hn : 0 < n) {N : Submodule ℂ (Y → Fa K n)} {v : Y → Fa K n} (s : ∀ y, SmoothAt j (v y)) (h1 : v ∈ N)
    (h : ∀ u, (fun y => capelli j u (v y)) ∈ N) : (fun y => TT j (v y)) ∈ N := by
  have := trace_mem hn (ElementaryMatrixOperator : _ → _ → SmoothFunctionEnd 𝕜 n) (evY s) N (fun u => by rw [familyEval_capelliDet]; exact h u) (by rw [familyEval_one]; exact h1)
  rwa [familyEval_trace] at this
theorem casimir_and_trace_family_mem (hn : 0 < n) {N : Submodule ℂ (Y → Fa K n)} (sN : ∀ v ∈ N, ∀ y, SmoothAt j (v y))
    (dN : ∀ v ∈ N, ∀ y a b, SmoothAt j (elementaryLieDerivative j a b (v y))) (cN : ∀ u, ∀ v ∈ N, (fun y => capelli j u (v y)) ∈ N)
    {v : Y → Fa K n} (h1 : v ∈ N) : (fun y => OO j (v y)) ∈ N ∧ (fun y => TT j (v y)) ∈ N := by
  have s := sN v h1
  have tm := trace_family_mem_of_capelli_mem hn s h1 fun u => cN u v h1
  refine ⟨?_, tm⟩
  have sT := sN _ tm
  have tt : evY s ((∑ a, (ElementaryMatrixOperator a a : SmoothFunctionEnd 𝕜 n)) * ∑ a, (ElementaryMatrixOperator a a : SmoothFunctionEnd 𝕜 n)) ∈ N := by
    have e : evY s ((∑ a, (ElementaryMatrixOperator a a : SmoothFunctionEnd 𝕜 n)) * ∑ a, (ElementaryMatrixOperator a a : SmoothFunctionEnd 𝕜 n)) = evY sT (∑ a, (ElementaryMatrixOperator a a : SmoothFunctionEnd 𝕜 n)) :=
      funext fun y => ev_mul _ _ (s y) (sT y) (T_step (s y) (sT y))
    rw [e, familyEval_trace]
    exact trace_family_mem_of_capelli_mem hn sT tm fun u => cN u _ tm
  have := CapelliCasimir₂.casimir_mem_of_capelliDet_mem hn (elementaryMatrixOperator_gl_relations : UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations (ElementaryMatrixOperator : _ → _ → SmoothFunctionEnd 𝕜 n)) (evY s) N (fun u => by rw [familyEval_capelliDet]; exact cN u v h1)
    (by rw [familyEval_one]; exact h1) tt
  have e : evY s (∑ a, ∑ b, (ElementaryMatrixOperator a b : SmoothFunctionEnd 𝕜 n) * (ElementaryMatrixOperator b a : SmoothFunctionEnd 𝕜 n)) = fun y => OO j (v y) := funext fun y => by
    show evL (s y) _ = _
    have e : ∀ a b, evL (s y) ((ElementaryMatrixOperator a b : SmoothFunctionEnd 𝕜 n) * (ElementaryMatrixOperator b a : SmoothFunctionEnd 𝕜 n)) = elementaryLieDerivative j a b (elementaryLieDerivative j b a (v y)) := fun a b => by
      rw [ev_mul _ _ (s y) (dN v h1 y b a) (E_step (s y) b a (dN v h1 y b a)), ev_E (dN v h1 y b a)]
    simp only [map_sum, e]
    rfl
  rwa [e] at this
def mfY (Y : Type) (x : ℝ) : (Y → Fa K n) →ₗ[ℂ] (Y → Fa K n) := LinearMap.compLeft (mulFn (cx x)) Y
theorem placeF (hx : ∀ z : 𝕜, ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z)) (A : RestrictsAbsDet j) (hn : 0 < n) (x : ℝ)
    {U : Submodule ℂ (Y → Fa K n)} {V : Submodule ℂ (Fa K n)} (sm : ∀ ψ ∈ V, SmoothAt j ψ) (st : ∀ ψ ∈ V, ∀ X, lieDerivativeAlong j X ψ ∈ V)
    (hV : ∀ v ∈ U, ∀ y, v y ∈ V) (cU : ∀ u, ∀ v ∈ U, (fun y => capelli j u (v y)) ∈ U) :
    ∀ v ∈ U.map (mfY Y x), (fun y => ∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a (v y))) ∈ U.map (mfY Y x) := by
  rintro _ ⟨v, hv, rfl⟩
  have dV : ∀ ψ ∈ V, ∀ a b, elementaryLieDerivative j a b ψ ∈ V := fun ψ h a b => by
    rw [dE_eq_finrank_inv_smul_lieD_sub]
    exact V.smul_mem _ (V.sub_mem (st ψ h _) (V.smul_mem _ (st ψ h _)))
  obtain ⟨o, t⟩ := casimir_and_trace_family_mem hn (fun v h y => sm _ (hV v h y)) (fun v h y a b => sm _ (dV _ (hV v h y) a b)) cU hv
  refine ⟨fun y => OO j (v y) + ((2 * (x : ℂ)) • TT j (v y) + ((n : ℂ) * (x : ℂ) ^ 2) • v y),
    U.add_mem o (U.add_mem (U.smul_mem (2 * (x : ℂ)) t) (U.smul_mem ((n : ℂ) * (x : ℂ) ^ 2) hv)), funext fun y => ?_⟩
  show mulFn (cx x) (OO j (v y) + ((2 * (x : ℂ)) • TT j (v y) + ((n : ℂ) * (x : ℂ) ^ 2) • v y)) =
    ∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a (mulFn (cx x) (v y)))
  simp only [key hx A x sm dV (hV v hv y), ← map_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 2
  simp only [CapelliCasimir₂.TT, Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
end AutomorphicRepComparison.V.CommutingFamilies
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin capelli SmoothAt elementaryLieDerivative cj)
open DeterminantTwist₂ (cx)
open IsobaricSumTheory (SmoothKFiniteSpan SmoothKFiniteActionAlgebra)
namespace CommutingFamilies
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {Y : Type}
def inY (K : Type) [Field K] [NumberField K] (n : ℕ) (Y : Type) : (Y → SmoothKFiniteSpan K n) →ₗ[ℂ] (Y → Fa K n) :=
  LinearMap.compLeft (SmoothKFiniteSpan K n).subtype Y
theorem familyInclusion_injective : Function.Injective (inY K n Y) := fun a b h => funext fun y =>
  Subtype.ext (congrFun h y)
def ZsE {𝕜 : Type} [RCLike 𝕜] (Y : Type) (j : GLFin n 𝕜 →* GK K n) : Set (Module.End ℂ (Y → SmoothKFiniteSpan K n)) :=
  {e | ∃ z ∈ SmoothKFiniteActionAlgebra K n, ∃ u, (∀ φ, (z φ).1 = capelli j u φ.1) ∧ (∀ b ∈ SmoothKFiniteActionAlgebra K n, z * b = b * z) ∧ e = LinearMap.compLeft z Y}
theorem familyCentralOperators_commute {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜'] {j : GLFin n 𝕜 →* GK K n} {j' : GLFin n 𝕜' →* GK K n} :
    ∀ a ∈ ZsE Y j, ∀ b ∈ ZsE Y j', a * b = b * a := by
  rintro _ ⟨z, hz, u, -, cz, rfl⟩ _ ⟨z', hz', u', -, -, rfl⟩
  refine LinearMap.ext fun v => funext fun y => ?_
  exact LinearMap.congr_fun (cz z' hz') (v y)
theorem fz_of {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {U : Submodule ℂ (Y → Fa K n)} (f : FiniteDimensional ℂ U)
    (cU : ∀ u, ∀ v ∈ U, (fun y => capelli j u (v y)) ∈ U) {x : Y → SmoothKFiniteSpan K n} (h : inY K n Y x ∈ U) : x ∈ FZ (ZsE Y j) := by
  refine ⟨U.comap (inY K n Y), ?_, h, ?_⟩
  · exact FiniteDimensional.of_injective (((inY K n Y).comp (Submodule.subtype _)).codRestrict U fun v => v.2)
      fun a b e => Subtype.ext (familyInclusion_injective (congrArg Subtype.val e))
  · rintro _ ⟨z, hz, u, e, cz, rfl⟩ v hv
    have : inY K n Y (LinearMap.compLeft z Y v) = fun y => capelli j u (inY K n Y v y) := funext fun y => e (v y)
    show inY K n Y _ ∈ U
    rw [this]
    exact cU u _ hv
theorem cap_of {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {U : Submodule ℂ (Y → SmoothKFiniteSpan K n)} (s : StZ (ZsE Y j) U)
    (c : ∀ u, ∃ z ∈ SmoothKFiniteActionAlgebra K n, (∀ φ, (z φ).1 = capelli j u φ.1) ∧ ∀ b ∈ SmoothKFiniteActionAlgebra K n, z * b = b * z) :
    ∀ u, ∀ v ∈ U.map (inY K n Y), (fun y => capelli j u (v y)) ∈ U.map (inY K n Y) := by
  rintro u _ ⟨v, hv, rfl⟩
  obtain ⟨z, hz, e, cz⟩ := c u
  exact ⟨_, s _ ⟨z, hz, u, e, cz, rfl⟩ v hv, funext fun y => e (v y)⟩
theorem finite_mulFn_determinantTwist (x : ℝ) {φ : Fa K n} (h : Fin' φ) : Fin' (mulFn (cx x) φ) :=
  ⟨DeterminantTwist₂.sm_mulFn_cx x h.sm, DeterminantTwist₂.exists_open_fix_mulFn_absDetPow x h.lev, DeterminantTwist₂.finiteUnder_mulFn_absDetPow x (by rintro _ ⟨k, hk, rfl⟩; exact DeterminantTwist₂.cx_eq_one_of_mem_KI x hk) h.kf⟩
theorem lie_S {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} (hD : ∀ X, lieDerivativeAlong j X ∈ IsobaricSumTheory.Acts K n) {ψ : Fa K n} (h : ψ ∈ SmoothKFiniteSpan K n) (X) :
    lieDerivativeAlong j X ψ ∈ SmoothKFiniteSpan K n := by
  obtain ⟨d, hd⟩ := (IsobaricSumTheory.smoothKFinite_statement_holds K n).2.2.1 _ (hD X)
  have := (d ⟨ψ, h⟩).2
  rwa [hd] at this
end CommutingFamilies
open CommutingFamilies in
theorem zy : TwistedFamilyCasimirFinite := by
  intro K _ _ n hn Y w hw x
  have mS : ∀ {φ : Fa K n}, φ ∈ SmoothKFiniteSpan K n ↔ Fin' φ := fun {φ} => (IsobaricSumTheory.smoothKFinite_statement_holds K n).1 φ
  have fw : ∀ y, Fin' (w y) := by
    obtain ⟨p⟩ : Nonempty (InfinitePlace K) := inferInstance
    rcases InfinitePlace.isReal_or_isComplex p with h | h
    · obtain ⟨U, _, a, b, _⟩ := hw.1 ⟨p, h⟩
      exact b w a
    · obtain ⟨U, _, a, b, _⟩ := (hw.2 ⟨p, h⟩).1
      exact b w a
  let wX : Y → SmoothKFiniteSpan K n := fun y => ⟨w y, mS.2 (fw y)⟩
  have wE : inY K n Y wX = w := rfl
  let Z : RP K ⊕ CP K ⊕ CP K → Set (Module.End ℂ (Y → SmoothKFiniteSpan K n)) :=
    Sum.elim (fun p => ZsE Y (jR p)) (Sum.elim (fun p => ZsE Y (jC p)) fun p => ZsE Y ((jC p).comp (cj n)))
  have hc : ∀ t t', ∀ a ∈ Z t, ∀ b ∈ Z t', a * b = b * a := by
    rintro (t | t | t) (t' | t' | t') <;> exact familyCentralOperators_commute
  have hz : ∀ t, wX ∈ FZ (Z t) := by
    rintro (t | t | t)
    · obtain ⟨U, f, a, _, c⟩ := hw.1 t
      exact fz_of f c a
    · obtain ⟨U, f, a, _, c⟩ := (hw.2 t).1
      exact fz_of f c a
    · obtain ⟨U, f, a, _, c⟩ := (hw.2 t).2
      exact fz_of f c a
  obtain ⟨U, fU, hU, sU⟩ := common Z hc wX hz
  have C := IsobaricSumTheory.capelliInActionAlgebra_holds IsobaricSumTheory.smoothKFinite_statement_holds K n
  have hV : ∀ v ∈ U.map (inY K n Y), ∀ y, v y ∈ SmoothKFiniteSpan K n := by
    rintro _ ⟨v, _, rfl⟩ y
    exact (v y).2
  have sR : ∀ p : RP K, ∀ ψ ∈ SmoothKFiniteSpan K n, SmoothAt (jR p) ψ := fun p ψ h => Cen.smoothAt_jR (mS.1 h).sm p
  have sC : ∀ p : CP K, ∀ ψ ∈ SmoothKFiniteSpan K n, SmoothAt (jC p) ψ := fun p ψ h => Cen.smoothAt_jC (mS.1 h).sm p
  have sJ : ∀ p : CP K, ∀ ψ ∈ SmoothKFiniteSpan K n, SmoothAt ((jC p).comp (cj n)) ψ := fun p ψ h =>
    RamanujanSelberg.CapelliAlongHomomorphism.smoothAt_comp_conjGL (Cen.smoothAt_jC (mS.1 h).sm p)
  refine ⟨(U.map (inY K n Y)).map (mfY Y x), inferInstance, ⟨w, ⟨wX, hU, rfl⟩, rfl⟩, ?_, fun p => ?_, fun p => ⟨?_, ?_⟩⟩
  · rintro _ ⟨_, ⟨v, _, rfl⟩, rfl⟩ y
    exact finite_mulFn_determinantTwist x (mS.1 (v y).2)
  · exact placeF CapelliCasimir₂.nrm_R (CapelliCasimir₂.ab_fR p) hn x (sR p) (fun ψ h X => lie_S (fun X => Or.inr (Or.inr (Or.inl ⟨p, X, rfl⟩))) h X) hV
      (cap_of (sU (Sum.inl p)) (C.1 p))
  · exact placeF CapelliCasimir₂.nrm_C (CapelliCasimir₂.restrictsAbsDet_complexPlace p) hn x (sC p) (fun ψ h X => lie_S (fun X => Or.inr (Or.inr (Or.inr (Or.inl ⟨p, X, rfl⟩)))) h X) hV
      (cap_of (sU (Sum.inr (Sum.inl p))) (C.2 p).1)
  · exact placeF CapelliCasimir₂.nrm_C (CapelliCasimir₂.restrictsAbsDet_conj_complexPlace p) hn x (sJ p) (fun ψ h X => lie_S (fun X => Or.inr (Or.inr (Or.inr (Or.inr ⟨p, X, rfl⟩)))) h X) hV
      (cap_of (sU (Sum.inr (Sum.inr p))) (C.2 p).2)
end AutomorphicRepComparison.V
end
end
