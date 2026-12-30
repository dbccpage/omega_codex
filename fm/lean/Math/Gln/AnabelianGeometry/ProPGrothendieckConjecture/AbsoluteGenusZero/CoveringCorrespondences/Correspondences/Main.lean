import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.ScalarExtension

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb chi)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {m : ℕ}
  {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {ι : V →ₗ[ℚ_[p]] Ge (Qb p)⟮u, y⟯ → ℚ_[p]} {g : GaloisGroupOverLine k u →* End ℚ_[p] V} {H : Type} [AddCommGroup H] [Module ℂ_[p] H] {η : GaloisGroupOverLine k u →* End ℂ_[p] H}
  {Ω' : Type} [Field Ω'] [Algebra (Qb p) Ω'] [IsAlgClosed Ω'] {r : ℕ} {C : Fin r → IntermediateField (Qb p) Ω'} {J : H →ₗ[ℂ_[p]] Ge (Qb p)⟮u, y⟯ → ℂ_[p]}
attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000 in
theorem j1_fin [IsAlgClosed F] (rb : CompleteCurveMapsFreeValues) (ge : GermsNatural) (xt : CurveAutomorphismExtensionFacts) (cy : Cv (Qb p)⟮u, y⟯ ∅) (cv : ∀ i, Cv (C i) ∅) {j : H →ₗ[ℂ_[p]] CurveHomProduct p fun _ : Fin 1 => (Qb p)⟮u, y⟯} (hJ : ∀ h, J h = (j h 0).1)
    {ψ : V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω'} {T : H →ₗ[ℂ_[p]] CurveHomProduct p C} (hT : ∀ h (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]), ∃ v, ι v = f ∘ J h ∧ linearFormGerms C f (T h) = ψ v) (pr : CommutesWithFiniteFixingPairs ι Set.univ ψ) :
    ∃ (K₀ : Finset (Qb p)⟮u, y⟯) (K₁ : ∀ i, Finset (C i)), ∀ g (s : Fin 1 → RingAut F) ρ s' ρ', IsCurvePermutingAction (fun _ => (Qb p)⟮u, y⟯) g 1 s ρ → IsCurvePermutingAction C g 1 s' ρ' → (∀ z ∈ K₀, s 0 z = z) → (∀ i, ∀ z ∈ K₁ i, s' i z = z) →
      ∀ l l', j l' = ρ (j l) → T l' = ρ' (T l) := by
  obtain ⟨J₀, J₁, pr⟩ := pr
  obtain ⟨K₀, k0⟩ := (xt p F _ cy).1 J₀
  choose K₁ k1 using fun i => (xt p Ω' _ (cv i)).1 J₁
  refine ⟨K₀, K₁, fun G s q s' q' s1 s2 f1 f2 l l' e => eq_of_linearFormGerms_eq rb ge cv fun f => funext fun i => ?_⟩
  obtain ⟨v, b, b'⟩ := hT l f
  obtain ⟨v', c, c'⟩ := hT l' f
  obtain ⟨w, hw⟩ := k0 _ f1
  obtain ⟨w', hw'⟩ := k1 i _ (f2 i)
  obtain ⟨t, t1, t2⟩ := (xt p F _ cy).2.2 _ G (s1 0).2.1 (s1 0).1
  obtain ⟨t', t3, t4⟩ := (xt p Ω' _ (cv i)).2.2 _ G (s2 i).2.1 (s2 i).1
  have M : CarriesFunctionTo ((liftTrivialOnConstants w).1.1 * s 0) (J l) (J l') := j1_in (by rw [hJ]; exact span_padicComplexHoms_map_mul _) w (by rw [hJ, hJ, e]; exact (s1 0).2.2 _)
  rw [← t1] at hw M
  rw [← t3] at hw'
  have z : linearFormGerms C f (q' (T l)) i = _ := linearFormGerms_symmetry_apply rb ge cv s2 t3 f (T l)
  have e2 : (liftTrivialOnConstants w * t).1.2 = (liftTrivialOnConstants w' * t').1.2 := congrArg (1 * ·) (DFunLike.coe_injective (t2.trans t4.symm))
  have := pr (liftTrivialOnConstants w * t) trivial (liftTrivialOnConstants w' * t') e2 hw hw' v v' (fun x z o => (congrFun c z).trans ((congrArg f (M x z o)).trans (congrFun b x).symm)) i
  rw [j1_ac, End.mul_apply, ← b', ← z, ← c'] at this
  exact this.trans (germ_action_eq_self_of_fixed ge (cv i) (fun z m => w'.1.commutes ⟨z, m⟩) (linearFormGerms_mem_germSpanOfClasses rb cv _ _ _))
set_option maxHeartbeats 400000 in
theorem j1_mid (rb : CompleteCurveMapsFreeValues) (ge : GermsNatural) (tf : AveragingOperatorExists) (xt : CurveAutomorphismExtensionFacts) (cc : IsCyclicCoveringOfLine y π d m) (ii : Function.Injective ι) {θ : ℂ_[p]} (hθ : IsPrimitiveRoot θ (p ^ (m + 1))) (si : IsIrreducibleAction₂ g) (ag : ExistsAlgebraicMap π d ι g) {ε B}
    (mo : IsCurveMotiveRealization C (fun γ => π γ) η (Subfield.closure {θ}) ε B) (tp : Algebra.adjoin ℂ_[p] (Set.range η) = ⊤) {P : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H} (Ji : Function.Injective J)
    (mJ : ∀ (γ : GaloisGroupOverLine k u) h, CarriesFunctionTo γ (J h) (J (η γ h))) (hP : ∀ v, J (P v) = fun x => ∑ i ∈ Finset.range (p ^ (m + 1)), ι (g (d ^ i) v) x • θ⁻¹ ^ i) (sp : Submodule.span ℂ_[p] (Set.range P) = ⊤)
    (eP : ∀ γ v, P (g γ v) = η γ (P v)) (mv : ∀ (γ : GaloisGroupOverLine k u) v v', CarriesFunctionTo γ (ι v) (ι v') → v' = g γ v) (hd : ∀ h, η d h = θ • h) :
    ∃ T ∈ Submodule.span ℂ_[p] B, Function.Injective T ∧ ∃ ψ, CommutesWithFiniteFixingPairs ι Set.univ ψ ∧ ∀ h (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]), ∃ v, ι v = f ∘ J h ∧ linearFormGerms C f (T h) = ψ v := by
  obtain ⟨σ, a, ρ, h1, h2, h3, h4, h5, h6⟩ := mo
  have cv := fun i => (h1 i).1
  have ev : ∀ e, ∀ T ∈ B, ∀ v, T (P (g e v)) = ρ e (T (P v)) := fun e T m v => (congrArg T (eP e v)).trans (LinearMap.congr_fun ((h2 e).2.2 T m) (P v))
  have hR := fun γ => actsOnGermsByMatrix_of_symmetry rb ge cv (h2 γ).1 (b := fun i => ⟨(a γ i, (π γ).toRingEquiv), ((h2 γ).1 i).1⟩) fun _ => ⟨rfl, rfl⟩
  obtain ⟨A, mA, eA, a2⟩ := exists_matrix_id_on_images rb cv sp hθ (D := ρ d) (by have : actsOnGermsByMatrix C (π d) _ := hR d; rwa [cc.2.2.2.2.1] at this) h3 h6
  have a1 : ∀ ψ ∈ linearFormOfValuesSpan P B, ∀ v, ψ v = A (ψ v) := fun ψ => linearFormOfValuesSpan_apply_comm (D := 1) fun f T m v => by
    obtain ⟨w, e⟩ : T (P v) ∈ ε.range := h6.ge (Submodule.mem_iSup_of_mem T (Submodule.mem_iSup_of_mem m ⟨_, rfl⟩))
    refine (congrArg (linearFormGerms C f) ?_).trans (eA f (T (P v)) ((ev d T m v).symm.trans ((congrArg T ((eP d v).trans (hd _))).trans (T.map_smul _ _))))
    exact e.symm.trans ((LinearMap.congr_fun h4 w).symm.trans (congrArg ε e))
  obtain ⟨ψ, mψ, n0, pr⟩ := ag Ω' r _ (inertiaActsByCorrespondences_linearFormOfValuesSpan rb ge tf xt cc.2.2.2.1 mv h1 (fun e => (h2 e).1) ev sp (fun v => (eP d v).trans (hd _)) h5 h6 mA a1 a2)
  choose R _ eR using hR
  have eψ := fun γ => linearFormOfValuesSpan_apply_comm (D := g γ) (A := R γ) (fun f T m v => (congrArg (linearFormGerms C f) (ev γ T m v)).trans (eR γ f _)) mψ
  have iψ : ψ.ker = ⊥ := (si _ fun γ x m => LinearMap.mem_ker.2 (by rw [eψ, LinearMap.mem_ker.1 m, map_zero])).resolve_right fun o => n0 (LinearMap.ker_eq_top.1 o)
  obtain ⟨T, hT⟩ := j1_T rb ge cv ii (D := fun i v => g (d ^ i) v) hP sp (linearFormOfValuesSpan_apply_mem_germSpan rb cv mψ)
  have eT : ∀ γ h, T (η γ h) = ρ γ (T h) := fun γ h => eq_of_linearFormGerms_eq rb ge cv fun f => by
    obtain ⟨v, b, b'⟩ := hT h f
    obtain ⟨v', c, c'⟩ := hT (η γ h) f
    rw [c', eR, b', mv γ v v' (fun x z o => (congrFun c z).trans ((congrArg f (mJ γ h x z o)).trans (congrFun b x).symm)), eψ]
  refine ⟨T, equivariant_mem_span_of_range_le η ρ tp (fun e => (h2 e).2.2) (fun e => LinearMap.ext (eT e)) fun h => h6.le ⟨T h, eq_of_linearFormGerms_eq rb ge cv fun f => ?_⟩, (injective_iff_map_eq_zero T).2 fun h o => Ji (funext fun x => ?_), ψ, pr, hT⟩
  · obtain ⟨v, -, b⟩ := hT h f
    rw [eA f (T h) ((eT d h).symm.trans ((congrArg T (hd h)).trans (T.map_smul _ _))), b, ← a1 ψ mψ]
  · rw [map_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun f => ?_
    obtain ⟨v, b, b'⟩ := hT h f
    rw [o, map_zero] at b'
    rw [LinearMap.ker_eq_bot'.1 iψ v b'.symm, map_zero] at b
    exact (congrFun b x).symm
theorem j1_of (rb : CompleteCurveMapsFreeValues) (ge : GermsNatural) (tf : AveragingOperatorExists) (xt : CurveAutomorphismExtensionFacts) (v1 : V1) (j0 : J0) : J1 := by
  intro p _ F _ _ _ k u y π d m V _ _ ι g cc nw Y θ τ H _ _ j η ji jr hY hθ sy si ce ag Ω' _ _ _ r C ε B mo
  have tp := (j0 p F k u y π d m V ι g cc nw Y θ τ H j η ji jr hY hθ sy si ce).1
  obtain rfl : Y = fun _ => (Qb p)⟮u, y⟯ := funext fun i => by rw [Subsingleton.elim i 0, hY]
  obtain ⟨P, J, hJ, Ji, mJ, hP, sp, eP⟩ := j1_P v1 cc nw ji jr hθ sy
  have mv : ∀ (γ : GaloisGroupOverLine k u) v v', CarriesFunctionTo γ (ι v) (ι v') → v' = g γ v := fun γ v v' h => nw.1 (j1_mv γ.toRingEquiv (fun z => (((sy γ).1 0).2.1 z).2) h (nw.2.1 γ v))
  have hd : ∀ h, η d h = θ • h := fun h => ji (((sy d).2 h).trans ((End.mem_eigenspace_iff.1 (jr.le ⟨h, rfl⟩)).trans (map_smul j θ h).symm))
  obtain ⟨T, a, b, ψ, pr, hT⟩ := j1_mid rb ge tf xt cc nw.1 hθ si ag mo tp Ji mJ hP sp eP mv hd
  obtain ⟨_, _, _, h1, -⟩ := mo
  exact ⟨T, a, b, j1_fin rb ge xt cc.2.2.1 (fun i => (h1 i).1) hJ hT pr⟩
end ProPGrothendieck.AbsoluteGenusZero.N
