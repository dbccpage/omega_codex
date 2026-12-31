import Gln.Functoriality.Statements.Statements.LanglandsQuotients.IrreducibilityStatements
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.InvariantPairing
open Matrix Finset
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.ArchimedeanSimplicity
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def elementaryGKOperators (V : Submodule ℂ (GLFunction n 𝕜)) : Set (GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜) :=
  {a | (∃ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), a = Loc.rtL k) ∨ ∃ (s t : Fin n) (z : 𝕜), ∀ f ∈ V, a f = lD (single s t z) f}
theorem exists_linearMap_eq_leftDeriv {V : Submodule ℂ (GLFunction n 𝕜)} (h : ∀ f ∈ V, SmoothG f) (X) :
    ∃ a : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜, ∀ f ∈ V, a f = lD X f := by
  let a0 : V →ₗ[ℂ] GLFunction n 𝕜 :=
    { toFun := fun f => lD X f.1
      map_add' := fun f g => funext fun x => lD_eq_of_hasDerivAt ((hasDerivAt_lD_of_smoothG (h _ f.2) X x).add (hasDerivAt_lD_of_smoothG (h _ g.2) X x))
      map_smul' := fun c f => funext fun x => lD_eq_of_hasDerivAt ((hasDerivAt_lD_of_smoothG (h _ f.2) X x).const_mul c) }
  obtain ⟨a, ha⟩ := a0.exists_extend
  exact ⟨a, fun f hf => LinearMap.congr_fun ha ⟨f, hf⟩⟩
theorem lD_eq_sum_single {f : GLFunction n 𝕜} (h : SmoothG f) (X) : lD X f = ∑ s, ∑ t, lD (single s t (X s t)) f := by
  have : lX h X = ∑ s, ∑ t, lX h (single s t (X s t)) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum]
  exact this
theorem isGK_of_le_of_opsG_stable {U V : Submodule ℂ (GLFunction n 𝕜)} (hV : IsGK V) (le : U ≤ V) (h : ∀ a ∈ elementaryGKOperators V, ∀ x ∈ U, a x ∈ U) :
    IsGK U := fun f hf => by
  refine ⟨(hV f (le hf)).1, (hV f (le hf)).2.1, fun k hk => h _ (.inl ⟨k, hk, rfl⟩) f hf, fun X => ?_⟩
  rw [show lieDerivativeAlong _ X f = _ from lD_eq_sum_single (hV f (le hf)).1 X]
  refine U.sum_mem fun s _ => U.sum_mem fun t _ => ?_
  obtain ⟨a, ha⟩ := exists_linearMap_eq_leftDeriv (fun f hf => (hV f hf).1) (single s t (X s t))
  exact ha f (le hf) ▸ h a (.inr ⟨s, t, _, ha⟩) f hf
theorem ops_mem {U V : Submodule ℂ (GLFunction n 𝕜)} (hU : IsGK U) (le : U ≤ V) : ∀ a ∈ elementaryGKOperators V, ∀ x ∈ U, a x ∈ U := by
  rintro a (⟨k, hk, rfl⟩ | ⟨s, t, z, e⟩) x hx
  · exact (hU x hx).2.2.1 k hk
  · exact e x (le hx) ▸ (hU x hx).2.2.2 _
theorem isSimpleUnderOperators_of_irrGK {V : Submodule ℂ (GLFunction n 𝕜)} (h : IsIrreducibleAdmissibleLieKModule V) : IsSimpleUnderOperators V (elementaryGKOperators V) := by
  obtain ⟨gk, ne, ir, ad⟩ := h
  refine ⟨ne, ops_mem gk le_rfl, fun U le s => ir U le (isGK_of_le_of_opsG_stable gk le s), fun T hT => ?_⟩
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 ne
  have le : AutomorphicRepComparison.InvariantPairing.compactOrbitSpan (UnitaryMaximalCompact 𝕜 (Fin n)) x ≤ V := AutomorphicRepComparison.InvariantPairing.orb_le _ (fun k hk f hf => (gk f hf).2.2.1 k hk) hx
  obtain ⟨W, fW, hW⟩ := ad _ le (gk x hx).2.1 (AutomorphicRepComparison.InvariantPairing.orb_st _ x)
  have pw (j : ℕ) : ∀ y ∈ V, (T ^ j) y ∈ V ∧ ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), (T ^ j) (rt k y) = rt k ((T ^ j) y) := by
    induction j with
    | zero => exact fun y hy => ⟨hy, fun _ _ => rfl⟩
    | succ j ih =>
      intro y hy
      simp only [pow_succ', Module.End.mul_apply]
      refine ⟨(hT _ (ih y hy).1).1, fun k hk => ?_⟩
      rw [(ih y hy).2 k hk]
      exact (hT _ (ih y hy).1).2 _ (.inl ⟨k, hk, rfl⟩)
  let Z : Submodule ℂ (GLFunction n 𝕜) := V ⊓ ⨅ j : ℕ, W.comap (T ^ j)
  have mZ (y) : y ∈ Z ↔ y ∈ V ∧ ∀ j : ℕ, (T ^ j) y ∈ W := by simp [Z]
  have : FiniteDimensional ℂ Z := Submodule.finiteDimensional_of_le (S₂ := W) fun y hy => ((mZ y).1 hy).2 0
  have xZ : x ∈ Z := (mZ x).2 ⟨hx, fun j => hW _ (fun f hf => (pw j f (le hf)).1) (fun k hk f hf => (pw j f (le hf)).2 k hk) x
    (AutomorphicRepComparison.InvariantPairing.mem_orb _ x)⟩
  have : Nontrivial Z := ⟨⟨x, xZ⟩, 0, fun e => x0 (congrArg Subtype.val e)⟩
  have sZ : ∀ y ∈ Z, T y ∈ Z := fun y hy => (mZ _).2 ⟨(hT y ((mZ y).1 hy).1).1, fun j => by
    have := ((mZ y).1 hy).2 (j + 1)
    rwa [pow_succ, Module.End.mul_apply] at this⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict sZ)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have ev : T v.1 = c • v.1 := congrArg Subtype.val hv.apply_eq_smul
  let U : Submodule ℂ (GLFunction n 𝕜) := V ⊓ LinearMap.ker (T - c • LinearMap.id)
  have mU (y) : y ∈ U ↔ y ∈ V ∧ T y = c • y := by simp [U, sub_eq_zero]
  rcases ir U inf_le_left (isGK_of_le_of_opsG_stable gk inf_le_left fun a ha y hy => (mU _).2 ⟨ops_mem gk le_rfl a ha y hy.1, by
    rw [(hT y hy.1).2 a ha, ((mU y).1 hy).2, map_smul]⟩) with e | e
  · have : v.1 ∈ U := (mU _).2 ⟨v.2.1, ev⟩
    rw [e] at this
    exact (hv.2 (Subtype.ext this)).elim
  · exact ⟨c, fun y hy => ((mU y).1 (e ▸ hy)).2⟩
variable {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} {o : ∀ i, Fin (m i) ≃o β.B i} {M : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)}
def tensorGKOperators (M : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)) : Set ((LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ)) :=
  {b | ∃ i, ∃ a ∈ elementaryGKOperators (M i), b = inVar i a}
theorem isSimpleUnderOperators_tensor (hT : TensorProductSimple) (h : ∀ i, IsIrreducibleAdmissibleLieKModule (M i)) : IsSimpleUnderOperators (tn (β := β) M) (tensorGKOperators (β := β) M) :=
  hT β.r (fun i => GLn (m i) 𝕜) M (fun i => elementaryGKOperators (M i)) fun i => isSimpleUnderOperators_of_irrGK (h i)
theorem inVar_rtL_eq_rt_mulSingle (i) (k : GLn (m i) 𝕜) (F : LeviProductGL 𝕜 m → ℂ) : inVar i (Loc.rtL k) F = rt (Pi.mulSingle i k) F :=
  funext fun l => by
    show F (Function.update l i (l i * k)) = F (l * Pi.mulSingle i k)
    congr 1
    funext j
    by_cases e : j = i
    · subst e; simp
    · simp [e]
theorem inVar_prod (i) (a : GLFunction (m i) 𝕜 →ₗ[ℂ] GLFunction (m i) 𝕜) (φ : ∀ i, GLFunction (m i) 𝕜) :
    inVar i a (fun l : LeviProductGL 𝕜 m => ∏ j, φ j (l j)) = fun l => ∏ j, Function.update φ i (a (φ i)) j (l j) := funext fun l => by
  have : (fun y => ∏ j, φ j (Function.update l i y j)) = (∏ j ∈ univ.erase i, φ j (l j)) • φ i := funext fun y => by
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self, mul_comm]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  show a (fun y => ∏ j, φ j (Function.update l i y j)) (l i) = _
  rw [this, map_smul, ← mul_prod_erase _ (fun j => Function.update φ i (a (φ i)) j (l j)) (mem_univ i),
    Function.update_self, mul_comm, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
theorem inVar_of_eq_lD (hM : ∀ i, IsGK (M i)) (i) {a : GLFunction (m i) 𝕜 →ₗ[ℂ] GLFunction (m i) 𝕜} {Y} (ha : ∀ f ∈ M i, a f = lD Y f) :
    ∀ F ∈ tn (β := β) M, IsBlockDerivative (β := β) i Y F (inVar i a F) :=
  tn_induction (fun φ b => by rw [inVar_prod, ha _ (b i)]; exact isBlockDerivative_prod φ i Y (hasDerivAt_lD_of_smoothG (hM _ _ (b i)).1 Y))
    (by rw [map_zero]; exact fun _ => hasDerivAt_const _ _)
    (fun x y a b => by rw [map_add]; exact fun l => (a l).add (b l))
    fun c x a => by rw [map_smul]; exact fun l => (a l).const_mul c
theorem lev_mulSingle_mem_KU_and_inVar_E (i) {k : GLn (m i) 𝕜} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin (m i))) (F : GLFunction n 𝕜) :
    lev o (Pi.mulSingle i k) ∈ UnitaryMaximalCompact 𝕜 (Fin n) ∧
      inVar i (Loc.rtL k) (E o F) = E o (rt (lev o (Pi.mulSingle i k)) F) := by
  refine ⟨lev_K fun j => ?_, ?_⟩
  · by_cases e : j = i
    · subst e; simpa using hk
    · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _
  · rw [inVar_rtL_eq_rt_mulSingle]
    funext l
    show (dl β (l * _))⁻¹ * F (lev o (l * _)) = (dl β l)⁻¹ * F (lev o l * _)
    rw [leviModulus_mul, leviModulus_mulSingle, detNormPow_eq_one_of_mem_maximalCompact _ hk, mul_one, map_mul]
theorem E_lie (hM : ∀ i, IsGK (M i)) (i) {a : GLFunction (m i) 𝕜 →ₗ[ℂ] GLFunction (m i) 𝕜} {s t z}
    (ha : ∀ f ∈ M i, a f = lD (single s t z) f) {F} (hF : F ∈ InducedFromLeviSubmodule o (tn M)) :
    inVar i a (E o F) = E o (lD (single (o i s).1 (o i t).1 z) F - lD (single s t z) (nuCpow (β.rho i)) 1 • F) := by
  rw [map_sub, map_smul, E_L (inVar_of_eq_lD hM i ha _ (Id_E hF))]
  simp
theorem E_stab (hM : ∀ i, IsGK (M i)) {N : Submodule ℂ (GLFunction n 𝕜)} (le : N ≤ InducedFromLeviSubmodule o (tn M)) (hN : IsGK N) :
    ∀ b ∈ tensorGKOperators (β := β) M, ∀ x ∈ N.map (E o), b x ∈ N.map (E o) := by
  rintro _ ⟨i, a, (⟨k, hk, rfl⟩ | ⟨s, t, z, e⟩), rfl⟩ _ ⟨F, hF, rfl⟩
  · exact ⟨_, (hN F hF).2.2.1 _ (lev_mulSingle_mem_KU_and_inVar_E i hk F).1, (lev_mulSingle_mem_KU_and_inVar_E i hk F).2.symm⟩
  · exact ⟨_, N.sub_mem ((hN F hF).2.2.2 _) (N.smul_mem _ hF), (E_lie hM i e (le hF)).symm⟩
theorem E_le {N : Submodule ℂ (GLFunction n 𝕜)} (le : N ≤ InducedFromLeviSubmodule o (tn M)) : N.map (E o) ≤ tn M := by
  rintro _ ⟨F, hF, rfl⟩; exact Id_E (le hF)
theorem E_alt (hT : TensorProductSimple) (h : ∀ i, IsIrreducibleAdmissibleLieKModule (M i)) {N : Submodule ℂ (GLFunction n 𝕜)} (le : N ≤ InducedFromLeviSubmodule o (tn M)) (hN : IsGK N) :
    N = ⊥ ∨ N.map (E o) = tn M := by
  refine ((isSimpleUnderOperators_tensor hT h).2.2.1 _ (E_le le) (E_stab (fun i => (h i).1) le hN)).imp_left fun e => ?_
  refine (Submodule.eq_bot_iff _).2 fun F hF => (le hF).2.2.1.ext (fun _ _ _ _ => rfl) fun k hk => ?_
  have : E o (rt k F) ∈ N.map (E o) := ⟨_, (hN F hF).2.2.1 k hk, rfl⟩
  rw [e] at this
  rw [map_zero, map_zero]
  exact this
end InducedModule.ArchimedeanSimplicity
end
