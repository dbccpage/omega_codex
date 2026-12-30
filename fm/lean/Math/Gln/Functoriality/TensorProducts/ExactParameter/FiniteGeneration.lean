import Gln.Functoriality.TensorProducts.ExactParameter.CapelliScalars
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Q
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open UnitaryConverseTheorem (LocalFunctionSpaces Pif LocFam GLFiniteAdeles)
open AutomorphicRepComparison (Fa Fin' Pre Mod IsAdelicLieCompactSubmodule AtI IsCapelliFinite IsIrreducibleAdelicSubquotient IsRep SubquotientReceivesModule)
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt cj Pl)
open InducedModule (GenBy IsFinitelyGeneratedGK)
open FontaineMazurTheory.E0
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {Pf : LocalFunctionSpaces S N}
  {P : RP K → Submodule ℂ (GL (Fin N) ℝ → ℂ)} {Q : CP K → Submodule ℂ (GL (Fin N) ℂ → ℂ)}
  {B : (ArchimedeanGL₃ K N → ℂ) →ₗ[ℂ] (GLFiniteAdeles K N → ℂ) →ₗ[ℂ] Fa K N}
theorem rightTranslate_one_one (φ : Fa K N) : rt ((1, 1) : GK K N) φ = φ := funext fun g => congrArg φ (mul_one g)
theorem kR (w : RP K) {k : GL (Fin N) ℝ} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin N)) :
    ((MonoidHom.fst _ _).comp (jR (ι := Fin N) w)) k ∈ ArchimedeanMaximalCompactGL K N := by
  have e1 : (((MonoidHom.fst _ _).comp (jR (ι := Fin N) w)) k).1 = Pi.mulSingle w k := by simp [jR]
  have e2 : (((MonoidHom.fst _ _).comp (jR (ι := Fin N) w)) k).2 = 1 := by simp [jR]
  refine Subgroup.mem_prod.2 ⟨(Subgroup.mem_pi _).2 fun w' _ => ?_, (Subgroup.mem_pi _).2 fun w' _ => ?_⟩
  · rw [e1]
    by_cases e : w' = w
    · subst e; simpa using hk
    · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _
  · rw [e2]; exact one_mem _
theorem kC (w : CP K) {k : GL (Fin N) ℂ} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin N)) :
    ((MonoidHom.fst _ _).comp (jC (ι := Fin N) w)) k ∈ ArchimedeanMaximalCompactGL K N := by
  have e1 : (((MonoidHom.fst _ _).comp (jC (ι := Fin N) w)) k).2 = Pi.mulSingle w k := by simp [jC]
  have e2 : (((MonoidHom.fst _ _).comp (jC (ι := Fin N) w)) k).1 = 1 := by simp [jC]
  refine Subgroup.mem_prod.2 ⟨(Subgroup.mem_pi _).2 fun w' _ => ?_, (Subgroup.mem_pi _).2 fun w' _ => ?_⟩
  · rw [e2]; exact one_mem _
  · rw [e1]
    by_cases e : w' = w
    · subst e; simpa using hk
    · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _
theorem eR (w : RP K) (k : GL (Fin N) ℝ) : ((((MonoidHom.fst _ _).comp (jR (ι := Fin N) w)) k, 1) : GK K N) = jR w k :=
  Prod.ext rfl (by simp [jR])
theorem eC (w : CP K) (k : GL (Fin N) ℂ) : ((((MonoidHom.fst _ _).comp (jC (ι := Fin N) w)) k, 1) : GK K N) = jC w k :=
  Prod.ext rfl (by simp [jC])
theorem gen_V (hS : FontaineMazurTheory.Slots S (ArchimedeanTensorSubmodule P Q) Pf B) (hP : ∀ w, IsGK (P w)) (hQ : ∀ w, IsGK (Q w)) (hPf : LocFam Pf)
    (sR' : RP K → Set (GL (Fin N) ℝ → ℂ)) (hsR : ∀ w, sR' w ⊆ P w)
    (hgR : ∀ w (U' : Submodule ℂ (GL (Fin N) ℝ → ℂ)), U' ≤ P w → IsGK U' → sR' w ⊆ U' → U' = P w)
    (sC' : CP K → Set (GL (Fin N) ℂ → ℂ)) (hsC : ∀ w, sC' w ⊆ Q w)
    (hgC : ∀ w (U' : Submodule ℂ (GL (Fin N) ℂ → ℂ)), U' ≤ Q w → IsGK U' → sC' w ⊆ U' → U' = Q w)
    (G : ∀ v : SymplecticTransfer.Pf K S, Set (GL (Fin N) (AdelicSymplecticBasics.Fv K v.1) → ℂ)) (hG : ∀ v, GenBy (Pf v) (G v))
    (hGs : ∀ᶠ v in cofinite, ∃ W0, G v = {W0} ∧ SymplecticTransfer.IsNormalizedSphericalGL W0 ∧ ∀ W' ∈ Pf v, SymplecticTransfer.IsNormalizedSphericalGL W' → W' = W0)
    {U : Submodule ℂ (Fa K N)} (hU : IsAdelicLieCompactSubmodule U)
    (h0 : ∀ f f' x, (∀ w, f w ∈ sR' w) → (∀ w, f' w ∈ sC' w) → (∀ v, x v ∈ G v) → B (archimedeanPureTensor f f') (UnitaryConverseTheorem.productOutside x) ∈ U) :
    ∀ f f' x, (∀ w, f w ∈ P w) → (∀ w, f' w ∈ Q w) → UnitaryConverseTheorem.Pure Pf x → B (archimedeanPureTensor f f') (UnitaryConverseTheorem.productOutside x) ∈ U := by
  have adm : ∀ x : UnitaryConverseTheorem.LocalFunctionFamily₃ S N, (∀ v, x v ∈ Pf v) → {v | x v ∉ G v}.Finite → UnitaryConverseTheorem.Pure Pf x := fun x a fin =>
    ⟨a, (hGs.and fin.eventually_cofinite_notMem).mono fun v ⟨⟨W0, e, s, _⟩, m⟩ => by
      rw [Set.mem_ofPred_eq, not_not, e, Set.mem_singleton_iff] at m; rw [m]; exact s⟩
  have exists_finite_pur_mem_span : ∀ x : UnitaryConverseTheorem.LocalFunctionFamily₃ S N, UnitaryConverseTheorem.Pure Pf x → {v | x v ∉ G v}.Finite := fun x hx =>
    Filter.eventually_cofinite.1 ((hGs.and hx.2).mono fun v ⟨⟨W0, e, s, u⟩, t⟩ => by
      show x v ∈ G v; rw [e, Set.mem_singleton_iff]; exact u _ (hx.1 v) t)
  have h1 : ∀ f f', (∀ w, f w ∈ sR' w) → (∀ w, f' w ∈ sC' w) → ∀ x, UnitaryConverseTheorem.Pure Pf x → B (archimedeanPureTensor f f') (UnitaryConverseTheorem.productOutside x) ∈ U := by
    intro f f' hf hf'
    have hF : archimedeanPureTensor f f' ∈ ArchimedeanTensorSubmodule P Q := pure_mem_archimedeanTensorSubmodule (fun w => hsR w (hf w)) fun w => hsC w (hf' w)
    have key := slot_ind (fun v => (Pf v : Set _)) G (fun x => B (archimedeanPureTensor f f') (UnitaryConverseTheorem.productOutside x) ∈ U) (fun v => (hG v).1)
      (fun x hx => h0 f f' x hf hf' hx) fun x hA hfin v hy => by
        have hx := adm x hA hfin
        let Uv : Submodule ℂ (GL (Fin N) (AdelicSymplecticBasics.Fv K v.1) → ℂ) :=
          { carrier := {φ | φ ∈ Pf v ∧ B (archimedeanPureTensor f f') (UnitaryConverseTheorem.tensorExtensionAt x v φ) ∈ U}
            add_mem' := fun a b => ⟨add_mem a.1 b.1, by rw [map_add, map_add]; exact add_mem a.2 b.2⟩
            zero_mem' := ⟨zero_mem _, by rw [map_zero, map_zero]; exact zero_mem _⟩
            smul_mem' := fun c φ a => ⟨Submodule.smul_mem _ c a.1, by rw [map_smul, map_smul]; exact U.smul_mem c a.2⟩ }
        have e : Uv = Pf v := (hG v).2 Uv (fun φ h => h.1) (fun g φ hφ => ⟨hPf.rinv v g φ hφ.1, by
            show B (archimedeanPureTensor f f') (UnitaryConverseTheorem.tensorExtensionAt x v (rt g φ)) ∈ U
            rw [← UnitaryConverseTheorem.rt_jF_extL_eq, hS.fin _ hF _ (hx.tensorExtensionAt_mem_Pif v hφ.1) _ (UnitaryConverseTheorem.jF_snd_mem_GS v g)]
            exact InducedModule.SphericalLine₃.rt_mem_of_stb_of_fst_eq_one hU rfl hφ.2⟩) fun y hy' => ⟨(hG v).1 hy', by
              show B (archimedeanPureTensor f f') (UnitaryConverseTheorem.tensorExtensionAt x v y) ∈ U
              rw [UnitaryConverseTheorem.tensorExtensionAt_eq_productOutside_update hx.2]; exact hy y hy'⟩
        have m : x v ∈ Uv := e ▸ hx.1 v
        have := m.2
        rwa [UnitaryConverseTheorem.tensorExtensionAt_self hx.2] at this
    exact fun x hx => key x hx.1 (exists_finite_pur_mem_span x hx)
  have h2 : ∀ f', (∀ w, f' w ∈ sC' w) → ∀ f, (∀ w, f w ∈ P w) → ∀ x, UnitaryConverseTheorem.Pure Pf x → B (archimedeanPureTensor f f') (UnitaryConverseTheorem.productOutside x) ∈ U := by
    intro f' hf'
    have hf'' : ∀ w, f' w ∈ Q w := fun w => hsC w (hf' w)
    have key := slot_ind (fun w => (P w : Set _)) sR' (fun f => ∀ x, UnitaryConverseTheorem.Pure Pf x → B (archimedeanPureTensor f f') (UnitaryConverseTheorem.productOutside x) ∈ U) hsR
      (fun f hf x hx => h1 f f' hf hf' x hx) fun f hA _ w hy => by
        let Uw : Submodule ℂ (GL (Fin N) ℝ → ℂ) :=
          { carrier := {φ | φ ∈ P w ∧ ∀ x, UnitaryConverseTheorem.Pure Pf x → B (sR f f' w φ) (UnitaryConverseTheorem.productOutside x) ∈ U}
            add_mem' := fun a b => ⟨add_mem a.1 b.1, fun x hx => by rw [map_add, map_add]; exact add_mem (a.2 x hx) (b.2 x hx)⟩
            zero_mem' := ⟨zero_mem _, fun x hx => by rw [map_zero, map_zero]; exact zero_mem _⟩
            smul_mem' := fun c φ a => ⟨Submodule.smul_mem _ c a.1, fun x hx => by
              rw [map_smul, map_smul]; exact U.smul_mem c (a.2 x hx)⟩ }
        have gk : IsGK Uw := fun φ hφ => ⟨(hP w φ hφ.1).1, (hP w φ hφ.1).2.1, fun k hk => ⟨(hP w φ hφ.1).2.2.1 k hk, fun x hx => by
            rw [realSlot_rightTranslate, hS.kk _ (sR_mem hA hf'' w hφ.1) _ hx.mem _ (kR w hk)]
            exact (hU _ (hφ.2 x hx)).2.1 _ (kR w hk)⟩, fun X => ⟨(hP w φ hφ.1).2.2.2 X, fun x hx => by
            have e : sR f f' w (lieDerivativeAlong (MonoidHom.id _) X φ) = lieDerivativeAlong ((MonoidHom.fst _ _).comp (jR (ι := Fin N) w)) X (sR f f' w φ) :=
              funext fun g => ((sR_has f f' w (hP w φ hφ.1).1 X g).deriv).symm
            rw [e, hS.lie.1 w X _ (sR_mem hA hf'' w hφ.1) _ hx.mem]
            exact (hU _ (hφ.2 x hx)).1.1 w X⟩⟩
        have e := hgR w Uw (fun φ h => h.1) gk fun y hy' => ⟨hsR w hy', fun x hx => by
          show B (sR f f' w y) (UnitaryConverseTheorem.productOutside x) ∈ U
          rw [sR_eq]; exact hy y hy' x hx⟩
        intro x hx
        have m : f w ∈ Uw := e ▸ hA w
        have := m.2 x hx
        rwa [sR_eq, Function.update_eq_self] at this
    exact fun f hf x hx => key f hf (Set.toFinite _) x hx
  intro f f' x hf hf' hx
  have key := slot_ind (fun w => (Q w : Set _)) sC' (fun f' => ∀ x, UnitaryConverseTheorem.Pure Pf x → B (archimedeanPureTensor f f') (UnitaryConverseTheorem.productOutside x) ∈ U) hsC
    (fun f' hf' x hx => h2 f' hf' f hf x hx) fun f' hA _ w hy => by
      let Uw : Submodule ℂ (GL (Fin N) ℂ → ℂ) :=
        { carrier := {φ | φ ∈ Q w ∧ ∀ x, UnitaryConverseTheorem.Pure Pf x → B (sC f f' w φ) (UnitaryConverseTheorem.productOutside x) ∈ U}
          add_mem' := fun a b => ⟨add_mem a.1 b.1, fun x hx => by rw [map_add, map_add]; exact add_mem (a.2 x hx) (b.2 x hx)⟩
          zero_mem' := ⟨zero_mem _, fun x hx => by rw [map_zero, map_zero]; exact zero_mem _⟩
          smul_mem' := fun c φ a => ⟨Submodule.smul_mem _ c a.1, fun x hx => by
            rw [map_smul, map_smul]; exact U.smul_mem c (a.2 x hx)⟩ }
      have gk : IsGK Uw := fun φ hφ => ⟨(hQ w φ hφ.1).1, (hQ w φ hφ.1).2.1, fun k hk => ⟨(hQ w φ hφ.1).2.2.1 k hk, fun x hx => by
          rw [complexSlot_rightTranslate, hS.kk _ (sC_mem hf hA w hφ.1) _ hx.mem _ (kC w hk)]
          exact (hU _ (hφ.2 x hx)).2.1 _ (kC w hk)⟩, fun X => ⟨(hQ w φ hφ.1).2.2.2 X, fun x hx => by
          have e : sC f f' w (lieDerivativeAlong (MonoidHom.id _) X φ) = lieDerivativeAlong ((MonoidHom.fst _ _).comp (jC (ι := Fin N) w)) X (sC f f' w φ) :=
            funext fun g => ((sC_has f f' w (hQ w φ hφ.1).1 X g).deriv).symm
          rw [e, (hS.lie.2 w).1 X _ (sC_mem hf hA w hφ.1) _ hx.mem]
          exact ((hU _ (hφ.2 x hx)).1.2 w).1 X⟩⟩
      have e := hgC w Uw (fun φ h => h.1) gk fun y hy' => ⟨hsC w hy', fun x hx => by
        show B (sC f f' w y) (UnitaryConverseTheorem.productOutside x) ∈ U
        rw [sC_eq]; exact hy y hy' x hx⟩
      intro x hx
      have m : f' w ∈ Uw := e ▸ hA w
      have := m.2 x hx
      rwa [sC_eq, Function.update_eq_self] at this
  exact key f' hf' (Set.toFinite _) x hx
end FontaineMazurTheory.Q
