import Gln.Functoriality.Statements.RealGroups.StandardModules.SubmoduleValues
open Matrix Finset
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.ArchimedeanIrreducibilityStep
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P InducedModule.ArchimedeanSimplicity
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem irr_quo {χ : Fin n → 𝕜 → ℂ} {P L : Submodule ℂ (GLFunction n 𝕜)} {Φ} (le : P ≤ PrincipalSeriesSubmodule₂ χ) (hP : IsGK P) (hL : IsGK L)
    (t : IsGKModuleMap (.id _) P L Φ) (on : ∀ y ∈ L, ∃ f ∈ P, Φ f = y) (s : Simp L) : IsIrreducibleAdmissibleLieKModule L := by
  refine ⟨hL, s.1, s.2, fun W WL fW sW => ?_⟩
  obtain ⟨S, hS⟩ := sec hP hL t on
  let 𝓜 : Submodule ℂ (W →ₗ[ℂ] GLFunction n 𝕜) :=
    { carrier := {u | ∀ w : W, u w ∈ L ∧ ∀ k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)), u ⟨_, sW k hk w w.2⟩ = Loc.rtL k (u w)}
      zero_mem' := fun w => ⟨zero_mem _, fun _ _ => rfl⟩
      add_mem' := fun a b w => ⟨add_mem (a w).1 (b w).1, fun k hk => by
        simp only [LinearMap.add_apply, map_add, (a w).2 k hk, (b w).2 k hk]⟩
      smul_mem' := fun c _ a w => ⟨L.smul_mem c (a w).1, fun k hk => by
        simp only [LinearMap.smul_apply, map_smul, (a w).2 k hk]⟩ }
  let ev : 𝓜 →ₗ[ℂ] (W →ₗ[ℂ] ℂ) := LinearMap.llcomp ℂ _ _ _ (LinearMap.proj 1 ∘ₗ S) ∘ₗ 𝓜.subtype
  have : FiniteDimensional ℂ 𝓜 := FiniteDimensional.of_injective ev ((injective_iff_map_eq_zero _).2 fun u h =>
    Subtype.ext (LinearMap.ext fun w => by
      have z (w : W) : S (u.1 w) 1 = 0 := LinearMap.congr_fun h w
      have m := hS _ (u.2 w).1
      have : S (u.1 w) = 0 := funext fun g => by
        obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
        have := z ⟨_, sW k hk w w.2⟩
        rw [(u.2 w).2 k hk, show S (Loc.rtL k (u.1 w)) = _ from m.2.2 k hk] at this
        rw [(le m.1).2.2 b k hb, show S (u.1 w) k = 0 by simpa [rt] using this]; simp
      rw [← m.2.1, this, map_zero]; rfl))
  refine ⟨LinearMap.range (TensorProduct.lift 𝓜.subtype), inferInstance, fun T h1 h2 f hf => ?_⟩
  exact ⟨TensorProduct.tmul ℂ ⟨T ∘ₗ W.subtype, fun w => ⟨h1 w w.2, fun k hk => h2 k hk w w.2⟩⟩ ⟨f, hf⟩, rfl⟩
variable {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i) {M : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)}
abbrev Gen (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := UnitaryMaximalCompact 𝕜 (Fin n) ⊕ Matrix (Fin n) (Fin n) 𝕜
def IsParabolicGenerator : Gen 𝕜 n → Prop
  | .inl k => ∃ l, InP β o l k.1
  | .inr X => ∀ t, ∃ l, InP β o l (matrixExpGL X t)
theorem isGK_induced_tensor (hM : ∀ i, IsGK (M i)) : IsGK (InducedFromLeviSubmodule o (tn M)) :=
  isGK_inducedFromLevi (dat o hM (T := fun _ => .id) (TT := .id) (fun i f hf => ⟨hf, fun _ _ => rfl⟩) fun _ => rfl)
    (lie hM (M := M) (T := fun _ => .id) (fun i f hf => ⟨hf, fun _ _ => rfl, hasDerivAt_lD_of_smoothG (hM i f hf).1⟩) fun _ => rfl)
structure Act (L : Submodule ℂ (GLFunction n 𝕜)) (a : Gen 𝕜 n → GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜) : Prop where
  kk : ∀ k f, a (.inl k) f = rt k.1 f
  dd : ∀ X, ∀ f ∈ L, a (.inr X) f = lD X f
theorem exAct {L : Submodule ℂ (GLFunction n 𝕜)} (h : IsGK L) : ∃ a, Act L a := by
  choose D hD using exists_linearMap_eq_leftDeriv fun f hf => (h f hf).1
  exact ⟨Sum.elim (fun k => Loc.rtL k.1) D, fun _ _ => rfl, hD⟩
variable {o} {a : Gen 𝕜 n → GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜}
theorem Act.st {L} (A : Act L a) (h : IsGK L) : ∀ i, ∀ x ∈ L, a i x ∈ L
  | .inl k, x, hx => A.kk k x ▸ (h x hx).2.2.1 _ k.2
  | .inr X, x, hx => A.dd X x hx ▸ (h x hx).2.2.2 X
theorem Act.sim {L} (A : Act L a) (h : IsIrreducibleAdmissibleLieKModule L) (U) (le : U ≤ L) (s : ∀ i, ∀ x ∈ U, a i x ∈ U) : U = ⊥ ∨ U = L :=
  h.2.2.1 U le fun f hf => ⟨(h.1 f (le hf)).1, (h.1 f (le hf)).2.1, fun k hk => A.kk ⟨k, hk⟩ f ▸ s _ f hf,
    fun X => by have := s (.inr X) f hf; rwa [A.dd X f (le hf)] at this⟩
theorem Act.schur_of_irreducible_lieCompactModule {L} (A : Act L a) (h : IsIrreducibleAdmissibleLieKModule L) (T : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜)
    (s : ∀ x ∈ L, T x ∈ L ∧ ∀ i, T (a i x) = a i (T x)) : ∃ c : ℂ, ∀ x ∈ L, T x = c • x := by
  refine (isSimpleUnderOperators_of_irrGK h).2.2.2 T fun x hx => ⟨(s x hx).1, ?_⟩
  rintro b (⟨k, hk, rfl⟩ | ⟨u, v, z, e⟩)
  · have := (s x hx).2 (.inl ⟨k, hk⟩)
    rwa [A.kk, A.kk] at this
  · rw [e _ hx, e _ (s x hx).1, ← A.dd _ _ hx, ← A.dd _ _ (s x hx).1]; exact (s x hx).2 _
theorem van_P {f : GLFunction n 𝕜} (h : f ∈ InducedFromLeviSubmodule o (tn M)) (e : E o f = 0) {l p} (q : InP β o l p) : f p = 0 := by
  have := congrFun e l
  rw [E_ap, Pi.zero_apply, mul_eq_zero, inv_eq_zero] at this
  have e2 := h.2.2.1 l p q 1
  rw [mul_one, mul_one] at e2
  exact e2.trans (this.resolve_left (leviModulus_ne_zero l))
theorem Act.zl (A : Act (InducedFromLeviSubmodule o (tn M)) a) : ∀ i, IsParabolicGenerator o i → ∀ x ∈ InducedFromLeviSubmodule o (tn M), E o x = 0 → E o (a i x) = 0
  | .inl k, ⟨l, q⟩, x, hx, e => funext fun l' => by
    rw [A.kk, E_ap, rt, van_P hx e ((lev_P o l').mul q)]; simp
  | .inr X, q, x, hx, e => funext fun l' => by
    have : lD X x (lev o l') = 0 := lD_eq_of_hasDerivAt (by
      have this (t) : x (lev o l' * matrixExpGL X t) = 0 := let ⟨l, q⟩ := q t; van_P hx e ((lev_P o l').mul q)
      simp only [this]; exact hasDerivAt_const _ _)
    rw [A.dd _ _ hx, E_ap, this]; simp
theorem Act.nk (A : Act (InducedFromLeviSubmodule o (tn M)) a) (x) (hx : x ∈ InducedFromLeviSubmodule o (tn M))
    (h : ∀ k ∈ Set.range (Sum.inl : _ → Gen 𝕜 n), E o (a k x) = 0) : x = 0 :=
  hx.2.2.1.ext (fun _ _ _ _ => rfl) fun k hk => by
    have := h _ ⟨⟨k, hk⟩, rfl⟩
    rw [A.kk] at this
    rw [map_zero, map_zero]; exact this
theorem Act.opE (A : Act (InducedFromLeviSubmodule o (tn M)) a) (hM : ∀ i, IsGK (M i)) : ∀ b ∈ tensorGKOperators (β := β) M, ∃ i, IsParabolicGenerator o i ∧ ∃ c : ℂ,
    ∀ F ∈ InducedFromLeviSubmodule o (tn M), b (E o F) = E o (a i F) - c • E o F := by
  rintro _ ⟨i, b, (⟨k, hk, rfl⟩ | ⟨s, t, z, e⟩), rfl⟩
  · exact ⟨.inl ⟨_, (lev_mulSingle_mem_KU_and_inVar_E (o := o) i hk 0).1⟩, ⟨_, lev_P o _⟩, 0, fun F hF => by
      rw [(lev_mulSingle_mem_KU_and_inVar_E i hk F).2, A.kk, zero_smul, sub_zero]⟩
  · exact ⟨.inr (single (o i s).1 (o i t).1 z), fun u => ⟨_, lev_exp o i s t z u ▸ lev_P o _⟩, _, fun F hF => by
      rw [E_lie hM i e hF, A.dd _ _ hF, map_sub, map_smul]⟩
theorem Act.s2 (A : Act (InducedFromLeviSubmodule o (tn M)) a) (hT : TensorProductSimple) (hM : ∀ i, IsIrreducibleAdmissibleLieKModule (M i)) (U) (le : U ≤ InducedFromLeviSubmodule o (tn M))
    (s : ∀ i ∈ {i | IsParabolicGenerator o i}, ∀ x ∈ U, a i x ∈ U) :
    U.map (E o) = ⊥ ∨ U.map (E o) = (InducedFromLeviSubmodule o (tn M)).map (E o) := by
  refine ((isSimpleUnderOperators_tensor hT hM).2.2.1 _ (E_le le) ?_).imp_right fun e =>
    le_antisymm (Submodule.map_mono le) ((E_le le_rfl).trans e.ge)
  rintro b hb _ ⟨F, hF, rfl⟩
  obtain ⟨i, hi, c, e⟩ := A.opE (fun i => (hM i).1) b hb
  rw [e F (le hF)]
  exact sub_mem ⟨_, s i hi F hF, rfl⟩ (Submodule.smul_mem _ c ⟨_, hF, rfl⟩)
theorem Act.c2 (A : Act (InducedFromLeviSubmodule o (tn M)) a) (hT : TensorProductSimple) (hM : ∀ i, IsIrreducibleAdmissibleLieKModule (M i)) (ne : InducedFromLeviSubmodule o (tn M) ≠ ⊥)
    (T : (LeviProductGL 𝕜 m → ℂ) →ₗ[ℂ] (LeviProductGL 𝕜 m → ℂ))
    (h : ∀ x ∈ InducedFromLeviSubmodule o (tn M), ∃ y ∈ InducedFromLeviSubmodule o (tn M), T (E o x) = E o y ∧ ∀ i ∈ {i | IsParabolicGenerator o i}, T (E o (a i x)) = E o (a i y)) :
    ∃ c : ℂ, ∀ x ∈ InducedFromLeviSubmodule o (tn M), T (E o x) = c • E o x := by
  have e := (E_alt hT hM le_rfl (isGK_induced_tensor o fun i => (hM i).1)).resolve_left ne
  obtain ⟨c, hc⟩ := (isSimpleUnderOperators_tensor hT hM).2.2.2 T fun u hu => by
    obtain ⟨x, hx, rfl⟩ := e.ge hu
    obtain ⟨y, hy, e1, e2⟩ := h x hx
    refine ⟨e1 ▸ Id_E hy, fun b hb => ?_⟩
    obtain ⟨i, hi, c, e⟩ := A.opE (fun i => (hM i).1) b hb
    rw [e x hx, map_sub, map_smul, e1, e y hy, e2 i hi]
  exact ⟨c, fun x hx => hc _ (Id_E hx)⟩
end InducedModule.ArchimedeanIrreducibilityStep
end
