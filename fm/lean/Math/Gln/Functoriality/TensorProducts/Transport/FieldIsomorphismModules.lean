import Gln.Functoriality.TensorProducts.Statements.AssemblyDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.FieldIsomorphismModules
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient AtI)
variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] (σ : K ≃+* L) {n : ℕ}

theorem tau_tau (w : CP L) (z : ℂ) : tau σ w (tau σ w z) = z := by
  rcases tau_or σ w with h | h <;> rw [h] <;> simp

theorem map_tau_tau (w : CP L) (g : GL (Fin n) ℂ) :
    GeneralLinearGroup.map (tau σ w) (GeneralLinearGroup.map (tau σ w) g) = g :=
  Units.ext (Matrix.ext fun a b => tau_tau σ w _)

def th (σ : K ≃+* L) (n : ℕ) : GA L (Fin n) →* GA K (Fin n) := MonoidHom.mk' (cjG σ.symm) (adelicTransport_mul σ.symm)

theorem th_apply (g : GA L (Fin n)) : th σ n g = cjG σ.symm g := rfl

theorem conjugate_realInclusion (w : RP L) (g : GL (Fin n) ℝ) : cjG σ (jR (rpE σ w) g) = jR w g := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => map_one (GeneralLinearGroup.map (tau σ w'))))
    (map_one (GeneralLinearGroup.map (afH σ)))
  show Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) (rpE σ w) g (rpE σ w') =
    Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) w g w'
  simp [Pi.mulSingle_apply]

theorem conjugate_complexInclusion (w : CP L) (g : GL (Fin n) ℂ) :
    cjG σ (jC (cpE σ w) g) = jC w (GeneralLinearGroup.map (tau σ w) g) := by
  refine Prod.ext (Prod.ext rfl (funext fun w' => ?_)) (map_one (GeneralLinearGroup.map (afH σ)))
  show GeneralLinearGroup.map (tau σ w') (Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) (cpE σ w) g (cpE σ w')) =
    Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) w _ w'
  by_cases e : w' = w
  · subst e; simp
  · simp [e]

theorem conjugate_finiteInclusion (w : AdelicSymplecticBasics.Pl L) (g : GL (Fin n) (AdelicSymplecticBasics.Fv K (plE σ w))) :
    cjG σ (finitePlaceEmbeddingGL (plE σ w) g) = finitePlaceEmbeddingGL w (GeneralLinearGroup.map (completionTransportEquiv σ w).toRingHom g) := by
  refine Prod.ext (Prod.ext rfl (funext fun w' => map_one (GeneralLinearGroup.map (tau σ w')))) (Loc.gl_ext fun u => ?_)
  have : Loc.cp u (GeneralLinearGroup.map (afH σ) (finitePlaceEmbeddingGL (plE σ w) g).2) =
      GeneralLinearGroup.map (completionTransportEquiv σ u).toRingHom (Loc.cp (plE σ u) (finitePlaceEmbeddingGL (plE σ w) g).2) :=
    Units.ext (Matrix.ext fun a b => rfl)
  refine this.trans ?_
  by_cases z : u = w
  · subst z; rw [Loc.cp_jF_snd, Loc.cp_jF_snd]
  · rw [Loc.localComponent_finiteEmbedding_of_ne₂ z, Loc.localComponent_finiteEmbedding_of_ne₂ fun h => z ((plE σ).injective h), map_one]

theorem conjugate_symm_realInclusion (w : RP L) (g : GL (Fin n) ℝ) : cjG σ.symm (jR w g) = jR (rpE σ w) g := by
  rw [← conjugate_realInclusion σ w g, adelicTransport_symm_apply]

theorem conjugate_symm_complexInclusion (w : CP L) (g : GL (Fin n) ℂ) :
    cjG σ.symm (jC w g) = jC (cpE σ w) (GeneralLinearGroup.map (tau σ w) g) := by
  rw [← map_tau_tau σ w g, ← conjugate_complexInclusion σ w, adelicTransport_symm_apply, map_tau_tau]

theorem conjugate_symm_finiteInclusion (w : AdelicSymplecticBasics.Pl L) (g : GL (Fin n) (AdelicSymplecticBasics.Fv L w)) :
    cjG σ.symm (finitePlaceEmbeddingGL w g) = finitePlaceEmbeddingGL (plE σ w) (GeneralLinearGroup.map (completionTransportEquiv σ w).symm.toRingHom g) := by
  have : GeneralLinearGroup.map (completionTransportEquiv σ w).toRingHom (GeneralLinearGroup.map (completionTransportEquiv σ w).symm.toRingHom g) = g :=
    Units.ext (Matrix.ext fun a b => by simp)
  conv_lhs => rw [← this]
  rw [← conjugate_finiteInclusion σ w, adelicTransport_symm_apply]

theorem th_fin (h : GL (Fin n) (FiniteAdeles₄ L)) :
    cjG σ.symm ((1, h) : GA L (Fin n)) = (1, GeneralLinearGroup.map (afH σ.symm) h) := adelicTransport_finite σ.symm h

theorem th_inf (x : (RP L → GL (Fin n) ℝ) × (CP L → GL (Fin n) ℂ)) :
    cjG σ.symm ((x, 1) : GA L (Fin n)) = ((cjG σ.symm ((x, 1) : GA L (Fin n))).1, 1) :=
  Prod.ext rfl (map_one (GeneralLinearGroup.map (afH σ.symm)))

theorem map_id_gl (g : GL (Fin n) ℂ) : GeneralLinearGroup.map (RingHom.id ℂ) g = g := Units.ext (Matrix.ext fun _ _ => rfl)

theorem conjugate_symm_mem_maximalCompact {x : (RP L → GL (Fin n) ℝ) × (CP L → GL (Fin n) ℂ)} (hx : x ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL L n) :
    (cjG σ.symm ((x, 1) : GA L (Fin n))).1 ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 hx
  refine Subgroup.mem_prod.2 ⟨(Subgroup.mem_pi _).2 fun w _ => ?_, (Subgroup.mem_pi _).2 fun w _ => ?_⟩
  · exact (Subgroup.mem_pi _).1 h1 _ (Set.mem_univ _)
  · have k := (Subgroup.mem_pi _).1 h2 (cpE σ.symm w) (Set.mem_univ _)
    show GeneralLinearGroup.map (tau σ.symm w) (x.2 (cpE σ.symm w)) ∈ UnitaryMaximalCompact ℂ (Fin n)
    rcases tau_or σ.symm w with t | t <;> rw [t]
    · rwa [map_id_gl]
    · exact Loc.conjGL_mem_unitaryMaximalCompact k

theorem atInfinitePlaces_transport {P : ∀ (𝕜 : Type) [RCLike 𝕜], (RamanujanSelberg.GLFin n 𝕜 →* RamanujanSelberg.GK K n) → Prop} (h : AtI P) :
    AtI (K := L) fun 𝕜 _ j => P 𝕜 ((th σ n).comp j) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have e : (th σ n).comp (jR w) = jR (rpE σ w) := MonoidHom.ext fun g => conjugate_symm_realInclusion σ w g
    show P ℝ ((th σ n).comp (jR w))
    rw [e]; exact h.1 _
  · have e : (th σ n).comp (jC w) = (jC (cpE σ w)).comp (GeneralLinearGroup.map (tau σ w)) :=
      MonoidHom.ext fun g => conjugate_symm_complexInclusion σ w g
    show P ℂ ((th σ n).comp (jC w)) ∧ P ℂ ((th σ n).comp ((jC w).comp (RamanujanSelberg.cj n)))
    rw [← MonoidHom.comp_assoc, e, MonoidHom.comp_assoc]
    rcases tau_or σ w with t | t <;> rw [t]
    · have e1 : (GeneralLinearGroup.map (RingHom.id ℂ) : GL (Fin n) ℂ →* _) = MonoidHom.id _ :=
        MonoidHom.ext fun g => map_id_gl g
      rw [e1, MonoidHom.comp_id, MonoidHom.id_comp]
      exact h.2 _
    · have e1 : (GeneralLinearGroup.map (starRingEnd ℂ)).comp (RamanujanSelberg.cj n) = MonoidHom.id (GL (Fin n) ℂ) :=
        MonoidHom.ext fun g => Units.ext (Matrix.ext fun _ _ => by simp [RamanujanSelberg.cj])
      rw [e1, MonoidHom.comp_id]
      exact ⟨(h.2 _).2, (h.2 _).1⟩

theorem rightTranslate_comp_conjugate (x : GA L (Fin n)) (φ : GA K (Fin n) → ℂ) :
    rt x (φ ∘ cjG σ.symm) = (rt (cjG σ.symm x) φ) ∘ cjG σ.symm :=
  funext fun g => by simp [rt, adelicTransport_mul]

theorem lieDeriv_comp_conjugate {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* GA L (Fin n)) (X : Matrix (Fin n) (Fin n) 𝕜)
    (φ : GA K (Fin n) → ℂ) : lieDerivativeAlong j X (φ ∘ cjG σ.symm) = (lieDerivativeAlong ((th σ n).comp j) X φ) ∘ cjG σ.symm :=
  funext fun g => by simp [lieDerivativeAlong, adelicTransport_mul, th_apply]

theorem lie_tr {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* GA L (Fin n)) (X : Matrix (Fin n) (Fin n) 𝕜)
    (φ : GA K (Fin n) → ℂ) : RamanujanSelberg.lie j X (φ ∘ cjG σ.symm) = (RamanujanSelberg.lie ((th σ n).comp j) X φ) ∘ cjG σ.symm :=
  funext fun g => by simp [RamanujanSelberg.lie, adelicTransport_mul, th_apply]

theorem elementaryDeriv_comp_conjugate {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* GA L (Fin n)) (a b : Fin n)
    (φ : GA K (Fin n) → ℂ) : RamanujanSelberg.elementaryLieDerivative j a b (φ ∘ cjG σ.symm) = (RamanujanSelberg.elementaryLieDerivative ((th σ n).comp j) a b φ) ∘ cjG σ.symm :=
  funext fun g => by simp only [RamanujanSelberg.elementaryLieDerivative, lie_tr, Function.comp_apply]

theorem foldr_tr {A B : Type} (e : A → B) (l : List (Fin n)) (S : Fin n → (A → ℂ) → A → ℂ)
    (S' : Fin n → (B → ℂ) → B → ℂ) (hS : ∀ b F, S b (F ∘ e) = S' b F ∘ e) (φ : B → ℂ) :
    l.foldr S (φ ∘ e) = (l.foldr S' φ) ∘ e := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons, List.foldr_cons, ih, hS]

theorem capelli_tr {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* GA L (Fin n)) (u : ℂ) (φ : GA K (Fin n) → ℂ) :
    RamanujanSelberg.capelli j u (φ ∘ cjG σ.symm) = (RamanujanSelberg.capelli ((th σ n).comp j) u φ) ∘ cjG σ.symm := by
  funext g
  simp only [RamanujanSelberg.capelli, Function.comp_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [foldr_tr (cjG σ.symm) _ _ _ (fun b F => funext fun x => ?_) φ]
  · rfl
  · simp only [elementaryDeriv_comp_conjugate, Function.comp_apply]

theorem transportSubmodule_eq_map (U : Submodule ℂ (Fa K n)) : FontaineMazurTheory.pu σ U = U.map (LinearMap.funLeft ℂ ℂ (cjG σ.symm)) := rfl

theorem mem_transportSubmodule {U : Submodule ℂ (Fa K n)} {f : Fa L n} : f ∈ FontaineMazurTheory.pu σ U ↔ ∃ φ ∈ U, φ ∘ cjG σ.symm = f := by
  rw [transportSubmodule_eq_map, Submodule.mem_map]; rfl

theorem comp_mem {U : Submodule ℂ (Fa K n)} {φ : Fa K n} (h : φ ∈ U) : φ ∘ cjG σ.symm ∈ FontaineMazurTheory.pu σ U :=
  (mem_transportSubmodule σ).2 ⟨φ, h, rfl⟩

theorem comp_inj {φ ψ : Fa K n} (h : φ ∘ cjG σ.symm = ψ ∘ cjG σ.symm) : φ = ψ :=
  funext fun x => by simpa [adelicTransport_symm_apply] using congrFun h (cjG σ x)

theorem comp_mem_iff {U : Submodule ℂ (Fa K n)} {φ : Fa K n} : φ ∘ cjG σ.symm ∈ FontaineMazurTheory.pu σ U ↔ φ ∈ U := by
  refine ⟨fun h => ?_, comp_mem σ⟩
  obtain ⟨ψ, hψ, e⟩ := (mem_transportSubmodule σ).1 h
  rwa [← comp_inj σ e]

theorem pu_symm_pu (U : Submodule ℂ (Fa K n)) : FontaineMazurTheory.pu σ.symm (FontaineMazurTheory.pu σ U) = U := by
  ext f
  rw [mem_transportSubmodule]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := (mem_transportSubmodule σ).1 hg
    have : (φ ∘ cjG σ.symm) ∘ cjG σ.symm.symm = φ := funext fun x => by simp [adelicTransport_symm_apply]
    rwa [this]
  · intro h
    exact ⟨_, comp_mem σ h, funext fun x => by simp [adelicTransport_symm_apply]⟩

theorem pu_pu_symm (U : Submodule ℂ (Fa L n)) : FontaineMazurTheory.pu σ (FontaineMazurTheory.pu σ.symm U) = U := pu_symm_pu σ.symm U

theorem transportSubmodule_mono {U U' : Submodule ℂ (Fa K n)} (h : U ≤ U') : FontaineMazurTheory.pu σ U ≤ FontaineMazurTheory.pu σ U' := Submodule.map_mono h

theorem stable_transportSubmodule {U : Submodule ℂ (Fa K n)} (h : IsAdelicLieCompactSubmodule U) : IsAdelicLieCompactSubmodule (FontaineMazurTheory.pu σ U) := by
  intro f hf
  obtain ⟨φ, hφ, rfl⟩ := (mem_transportSubmodule σ).1 hf
  obtain ⟨h1, h2, h3⟩ := h φ hφ
  refine ⟨?_, fun k hk => ?_, fun g => ?_⟩
  · have := atInfinitePlaces_transport σ (P := fun 𝕜 _ j => ∀ X, lieDerivativeAlong j X φ ∈ U) h1
    refine ⟨fun w X => ?_, fun w => ⟨fun X => ?_, fun X => ?_⟩⟩
    · rw [lieDeriv_comp_conjugate]; exact comp_mem σ (this.1 w X)
    · rw [lieDeriv_comp_conjugate]; exact comp_mem σ ((this.2 w).1 X)
    · rw [lieDeriv_comp_conjugate]; exact comp_mem σ ((this.2 w).2 X)
  · rw [rightTranslate_comp_conjugate, th_inf σ k]
    exact comp_mem σ (h2 _ (conjugate_symm_mem_maximalCompact σ hk))
  · rw [rightTranslate_comp_conjugate, th_fin]
    exact comp_mem σ (h3 _)

theorem irreducibleSubquotient_transportSubmodule {W V : Submodule ℂ (Fa K n)} (h : IsIrreducibleAdelicSubquotient W V) : IsIrreducibleAdelicSubquotient (FontaineMazurTheory.pu σ W) (FontaineMazurTheory.pu σ V) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨stable_transportSubmodule σ h1, stable_transportSubmodule σ h2, lt_of_le_of_ne (transportSubmodule_mono σ h3.le) fun e => h3.ne ?_, fun U hU a b => ?_⟩
  · rw [← pu_symm_pu σ W, e, pu_symm_pu]
  · rcases h4 _ (stable_transportSubmodule σ.symm hU) (by rw [← pu_symm_pu σ W]; exact transportSubmodule_mono _ a) (by rw [← pu_symm_pu σ V]; exact transportSubmodule_mono _ b)
      with e | e
    · left; rw [← pu_pu_symm σ U, e]
    · right; rw [← pu_pu_symm σ U, e]
end FontaineMazurTheory.FieldIsomorphismModules
