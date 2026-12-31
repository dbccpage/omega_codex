import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part08.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.TransferAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension

noncomputable section
namespace ProPGrothendieck.CurveTowers.N
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal TensorProduct ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {L : Subfield F} {Z : IntermediateField (Qb p) F} {π : (F ≃ₐ[L] F) →* padicAbsGaloisGroup p} {d : F ≃ₐ[L] F} {m : ℕ}
  {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {ι : V →ₗ[ℚ_[p]] Ge Z → ℚ_[p]} {g : (F ≃ₐ[L] F) →* End ℚ_[p] V} {H : Type} [AddCommGroup H] [Module ℂ_[p] H] {η : (F ≃ₐ[L] F) →* End ℂ_[p] H}
  {Ω' : Type} [Field Ω'] [Algebra (Qb p) Ω'] [IsAlgClosed Ω'] {r : ℕ} {C : Fin r → IntermediateField (Qb p) Ω'} {J : H →ₗ[ℂ_[p]] Ge Z → ℂ_[p]}
attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction
set_option synthInstance.maxHeartbeats 100000
section
variable {P : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H} {B : Set (H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C)}
variable {σ : (F ≃ₐ[L] F) →* Equiv.Perm (Fin r)} {a : (F ≃ₐ[L] F) → Fin r → RingAut Ω'} {ρ : (F ≃ₐ[L] F) → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)}
theorem gradedMapCondition_of_mem_linearFormOfValuesSpan (rb : AbsoluteGenusZero.CompleteCurveMapsFreeValues) (ge : AbsoluteGenusZero.N.GermsNatural) (hπ : ∀ γ c, γ (algebraMap _ F c) = algebraMap _ F (π γ c)) (mv : ∀ (γ : F ≃ₐ[L] F) v v', CarriesFunctionTo γ (ι v) (ι v') → v' = g γ v)
    (h1 : ∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (h2 : ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e))
    (ev : ∀ e, ∀ T ∈ B, ∀ v, T (P (g e v)) = ρ e (T (P v))) {ψ} (m : ψ ∈ linearFormOfValuesSpan P B) : GradedMapCondition ι {s | ∀ c ∈ L, s.1.1 c = c} ψ := by
  have cv := fun i => (h1 i).1
  choose t ht using fun i => (cv i).1
  have o : ∀ i, ∀ z ∈ C i, ∀ᶠ e in nhds 1, σ e i = i ∧ a e i z = z := fun i z m => ((h1 i).2 z m).1.mem_nhds ⟨by simp, (a 1 i).injective (by simpa using (((h1 i).2 z m).2 1 1).symm)⟩
  obtain ⟨J, hJ⟩ := exists_finset_fixing_subset_of_mem_nhds (s := {e | ∀ i, σ e i = i ∧ ∀ z ∈ t i, a e i z = z}) (eventually_all.2 fun i => ((o i 0 (zero_mem _)).mono fun _ h => h.1).and
    ((eventually_all_finset _).2 fun z m => (o i z (ht i ▸ subset_adjoin _ _ m)).mono fun _ h => h.2))
  refine ⟨J, Finset.univ.biUnion t, fun s hs s' e a1 a2 v v' h i => ?_⟩
  let γ : F ≃ₐ[L] F := AlgEquiv.ofRingEquiv (f := s.1.1) fun z => hs z.1 z.2
  have n := hJ γ a1
  rw [mv γ v v' h]
  refine congrFun (linearFormOfValuesSpan_apply_comm (A := LinearMap.pi fun i => ac p s' ∘ₗ LinearMap.proj i) (fun f T m v => funext fun i => ?_) m v) i
  have := linearFormGerms_symmetry_apply rb ge cv (h2 γ) (b := ⟨(a γ i, (π γ).toRingEquiv), (h2 γ i).1⟩) rfl f (T (P v))
  rw [ev γ T m, (congrArg _ (n i).1.symm).trans this]
  refine germ_action_eq_of_agree ge (cv i) (fun z m => ringAut_eq_of_mem_adjoin (k' := Qb p) _ _ (t i) (fun z m => ((n i).2 z m).trans (a2 z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, m⟩)).symm) (fun c => ?_) z (ht i ▸ m)) (linearFormGerms_mem_germSpanOfClasses rb cv _ _ _)
  rw [s'.2 c, ← e, ← show π γ c = s.1.2 c from (algebraMap _ F).injective ((hπ γ c).symm.trans (s.2 c))]
  exact (h2 γ i).1 c
theorem gradedMapSpaceCondition_linearFormOfValuesSpan (rb : AbsoluteGenusZero.CompleteCurveMapsFreeValues) (ge : AbsoluteGenusZero.N.GermsNatural) (tf : AbsoluteGenusZero.N.AveragingOperatorExists) (xt : AbsoluteGenusZero.N.CurveAutomorphismExtensionFacts) (hπ : ∀ γ c, γ (algebraMap _ F c) = algebraMap _ F (π γ c)) (mv : ∀ (γ : F ≃ₐ[L] F) v v', CarriesFunctionTo γ (ι v) (ι v') → v' = g γ v)
    (h1 : ∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (h2 : ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e))
    (ev : ∀ e, ∀ T ∈ B, ∀ v, T (P (g e v)) = ρ e (T (P v))) (sp : Submodule.span ℂ_[p] (Set.range P) = ⊤) {θ : ℂ_[p]} (hd : ∀ v, P (g d v) = θ • P v) {ε : End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)} (h5 : ε ≠ 0)
    (h6 : ε.range = ⨆ T ∈ B, T.range) {A} (mA : j1M id A) (a1 : ∀ ψ ∈ linearFormOfValuesSpan P B, ∀ v, ψ v = A (ψ v)) (a2 : ∀ f w, A (linearFormGerms C f w) ∈ ⨆ ψ ∈ linearFormOfValuesSpan P B, ψ.range) : GradedMapSpaceCondition π d ι g (linearFormOfValuesSpan P B) := by
  have cv := fun i => (h1 i).1
  refine ⟨fun o => h5 (LinearMap.ext fun w => eq_of_linearFormGerms_eq rb ge cv fun f => ?_), ?_, fun ψ m => ⟨comp_mem_linearFormOfValuesSpan hd m, gradedMapCondition_of_mem_linearFormOfValuesSpan rb ge hπ mv h1 h2 ev m⟩, fun X cx γ => ?_⟩
  · simpa [o] using linearFormGerms_mem_iSup_range sp (h6 ▸ ⟨w, rfl⟩ : ε w ∈ ⨆ T ∈ B, T.range) f
  · obtain ⟨i₀⟩ : Nonempty (Fin r) := not_isEmpty_iff.1 fun _ => h5 (LinearMap.ext fun _ => funext isEmptyElim)
    choose t ht using fun i => (cv i).1
    have cx := (xt p Ω' _ (cv i₀)).2.1 (Finset.univ.biUnion t)
    exact ⟨_, cx, fun ψ m v i => j1_le ge (cv i) cx (le_sup_of_le_right (ht i ▸ adjoin.mono _ _ _ (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem t (Finset.mem_univ i))))) (linearFormOfValuesSpan_apply_mem_germSpan rb cv m v i)⟩
  choose E e1 e2 e3 using fun i => tf p Ω' _ (cv i) X cx
  obtain ⟨R, mR, eR⟩ := actsOnGermsByMatrix_of_symmetry rb ge cv (h2 γ) (b := fun i => ⟨(a γ i, (π γ).toRingEquiv), (h2 γ i).1⟩) fun _ => ⟨rfl, rfl⟩
  obtain ⟨M, m1, m2⟩ := (mA.mul mR).mul (matrix_entries_pi_comp_proj id e1)
  refine ⟨fun i j => ⟨M i j, m1 i j⟩, fun ψ m v i => ?_, fun x hx j => ?_⟩
  · rw [← m2, a1 ψ m, linearFormOfValuesSpan_apply_comm (A := R) (fun f T m v => by rw [ev γ T m, eR]) m]
    exact congrArg (fun x => A (R x) i) (funext fun j => (e3 j _ (linearFormOfValuesSpan_apply_mem_germSpan rb cv m v j)).symm)
  · obtain ⟨w, hw⟩ := exists_linearFormGerms_eq_smul cv (x := fun i => E i ((Pi.single j x : Fin r → _) i)) fun i => e2 i _ (by
      rw [Pi.single_apply]; split_ifs; exacts [hx, zero_mem _])
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero : (1 : ℂ_[p]) ≠ 0)
    convert a2 f (ρ γ w) using 1
    rw [eR, hw, hf, one_smul]
    refine funext fun i => Eq.trans ?_ (m2 (Pi.single j x) i).symm
    rw [Finset.sum_eq_single j (fun b _ n => by rw [Pi.single_eq_of_ne n, map_zero]) (by simp), Pi.single_eq_same]
end
set_option maxHeartbeats 400000 in
theorem exists_equivariant_of_fix_subfields [IsAlgClosed F] (rb : AbsoluteGenusZero.CompleteCurveMapsFreeValues) (ge : AbsoluteGenusZero.N.GermsNatural) (xt : AbsoluteGenusZero.N.CurveAutomorphismExtensionFacts) (cy : Cv Z ∅) (cv : ∀ i, Cv (C i) ∅) {j : H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => Z} (hJ : ∀ h, J h = (j h 0).1)
    {ψ : V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω'} {T : H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C} (hT : ∀ h (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]), ∃ v, ι v = f ∘ J h ∧ linearFormGerms C f (T h) = ψ v) (pr : GradedMapCondition ι Set.univ ψ) :
    ∃ (K₀ : Finset Z) (K₁ : ∀ i, Finset (C i)), ∀ g (s : Fin 1 → RingAut F) ρ s' ρ', AbsoluteGenusZero.IsCurvePermutingAction (fun _ => Z) g 1 s ρ → AbsoluteGenusZero.IsCurvePermutingAction C g 1 s' ρ' → (∀ z ∈ K₀, s 0 z = z) → (∀ i, ∀ z ∈ K₁ i, s' i z = z) →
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
theorem exists_injective_gradedMapCondition (rb : AbsoluteGenusZero.CompleteCurveMapsFreeValues) (ge : AbsoluteGenusZero.N.GermsNatural) (tf : AbsoluteGenusZero.N.AveragingOperatorExists) (xt : AbsoluteGenusZero.N.CurveAutomorphismExtensionFacts) (cc : IsCyclicCovering Z π d m) (ii : Function.Injective ι) {θ : ℂ_[p]} (hθ : IsPrimitiveRoot θ (p ^ (m + 1))) (si : CyclicCoveringSecondCondition d g) (ag : CyclicCoveringThirdCondition π d ι g) {ε B}
    (mo : AbsoluteGenusZero.IsCurveMotiveRealization C (fun γ => π γ) η (Subfield.closure {θ}) ε B) (tp : Algebra.adjoin ℂ_[p] (Set.range η) = ⊤) {P : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H} (Ji : Function.Injective J)
    (mJ : ∀ (γ : F ≃ₐ[L] F) h, CarriesFunctionTo γ (J h) (J (η γ h))) (hP : ∀ v, J (P v) = fun x => ∑ i ∈ Finset.range (p ^ (m + 1)), ι (g (d ^ i) v) x • θ⁻¹ ^ i) (sp : Submodule.span ℂ_[p] (Set.range P) = ⊤)
    (eP : ∀ γ v, P (g γ v) = η γ (P v)) (mv : ∀ (γ : F ≃ₐ[L] F) v v', CarriesFunctionTo γ (ι v) (ι v') → v' = g γ v) (hd : ∀ h, η d h = θ • h) :
    ∃ T ∈ Submodule.span ℂ_[p] B, Function.Injective T ∧ ∃ ψ, GradedMapCondition ι Set.univ ψ ∧ ∀ h (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]), ∃ v, ι v = f ∘ J h ∧ linearFormGerms C f (T h) = ψ v := by
  obtain ⟨σ, a, ρ, h1, h2, h3, h4, h5, h6⟩ := mo
  have cv := fun i => (h1 i).1
  have ev : ∀ e, ∀ T ∈ B, ∀ v, T (P (g e v)) = ρ e (T (P v)) := fun e T m v => (congrArg T (eP e v)).trans (LinearMap.congr_fun ((h2 e).2.2 T m) (P v))
  have hR := fun γ => actsOnGermsByMatrix_of_symmetry rb ge cv (h2 γ).1 (b := fun i => ⟨(a γ i, (π γ).toRingEquiv), ((h2 γ).1 i).1⟩) fun _ => ⟨rfl, rfl⟩
  obtain ⟨A, mA, eA, a2⟩ := exists_matrix_id_on_images rb cv sp hθ (D := ρ d) (by have : actsOnGermsByMatrix C (π d) _ := hR d; rwa [cc.2.2.2.2.1] at this) h3 h6
  have a1 : ∀ ψ ∈ linearFormOfValuesSpan P B, ∀ v, ψ v = A (ψ v) := fun ψ => linearFormOfValuesSpan_apply_comm (D := 1) fun f T m v => by
    obtain ⟨w, e⟩ : T (P v) ∈ ε.range := h6.ge (Submodule.mem_iSup_of_mem T (Submodule.mem_iSup_of_mem m ⟨_, rfl⟩))
    refine (congrArg (linearFormGerms C f) ?_).trans (eA f (T (P v)) ((ev d T m v).symm.trans ((congrArg T ((eP d v).trans (hd _))).trans (T.map_smul _ _))))
    exact e.symm.trans ((LinearMap.congr_fun h4 w).symm.trans (congrArg ε e))
  obtain ⟨ψ, mψ, n0, pr⟩ := ag Ω' r _ (gradedMapSpaceCondition_linearFormOfValuesSpan rb ge tf xt cc.2.2.2.1 mv h1 (fun e => (h2 e).1) ev sp (fun v => (eP d v).trans (hd _)) h5 h6 mA a1 a2)
  choose R _ eR using hR
  have eψ := fun γ => linearFormOfValuesSpan_apply_comm (D := g γ) (A := R γ) (fun f T m v => (congrArg (linearFormGerms C f) (ev γ T m v)).trans (eR γ f _)) mψ
  have iψ : ψ.ker = ⊥ := (si.1 _ fun γ x m => LinearMap.mem_ker.2 (by rw [eψ, LinearMap.mem_ker.1 m, map_zero])).resolve_right fun o => n0 (LinearMap.ker_eq_top.1 o)
  obtain ⟨T, hT⟩ := exists_scalar_extension_linearFormGerms_eq rb ge cv ii (D := fun i v => g (d ^ i) v) hP sp (linearFormOfValuesSpan_apply_mem_germSpan rb cv mψ)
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
theorem ne_zero_of_injective_of_range_eq_iSup {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {B : Set (M →ₗ[K] N)} {ε : End K N} {T : M →ₗ[K] N} (b : Function.Injective T) (h5 : ε ≠ 0)
    (h6 : ε.range = ⨆ S ∈ B, S.range) : T ≠ 0 := fun o => h5 (LinearMap.range_eq_bot.1 (h6.trans (iSup₂_eq_bot.2 fun S _ => LinearMap.range_eq_bot.2 (LinearMap.ext fun x =>
      (congrArg S (b (a₂ := 0) (by rw [o]; rfl))).trans S.map_zero))))
set_option maxHeartbeats 800000 in
theorem exists_equivariant_of_fix_finsets [IsAlgClosed F] (cc : IsCyclicCovering Z π d m) (nw : CyclicCoveringCondition d m ι g) {θ : ℂ_[p]} {τ : (F ≃ₐ[L] F) → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => Z)} {j : H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => Z}
    (ji : Function.Injective j) (jr : j.range = (τ d).eigenspace θ) (hθ : IsPrimitiveRoot θ (p ^ (m + 1)))
    (sy : ∀ γ, AbsoluteGenusZero.IsCurvePermutingAction (fun _ : Fin 1 => Z) (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, j (η γ l) = τ γ (j l)) (si : CyclicCoveringSecondCondition d g) (ag : CyclicCoveringThirdCondition π d ι g) {ε B}
    (mo : AbsoluteGenusZero.IsCurveMotiveRealization C (fun γ => π γ) η (Subfield.closure {θ}) ε B) (tp : Algebra.adjoin ℂ_[p] (Set.range η) = ⊤) : ∃ A ∈ Submodule.span ℂ_[p] B, A ≠ 0 ∧ ∃ (J : Finset F) (J' : Finset Ω'), ∀ g s ρ s' ρ',
      AbsoluteGenusZero.IsCurvePermutingAction (fun _ : Fin 1 => Z) g 1 s ρ → AbsoluteGenusZero.IsCurvePermutingAction C g 1 s' ρ' → (∀ z ∈ J, s 0 z = z) → (∀ i, ∀ z ∈ J', z ∈ C i → s' i z = z) → ∀ l l', j l' = ρ (j l) → A l' = ρ' (A l) := by
  obtain ⟨P, J, hJ, Ji, mJ, hP, sp, eP⟩ := exists_equivariant_projector_span_eq_top completeCurveMapsFreeValues_holds cc nw ji jr hθ sy
  have mv : ∀ (γ : F ≃ₐ[L] F) v v', CarriesFunctionTo γ (ι v) (ι v') → v' = g γ v := fun γ v v' h => nw.1 (j1_mv γ.toRingEquiv (fun z => (((sy γ).1 0).2.1 z).2) h (nw.2.1 γ v))
  have hd : ∀ h, η d h = θ • h := fun h => ji (((sy d).2 h).trans ((End.mem_eigenspace_iff.1 (jr.le ⟨h, rfl⟩)).trans (map_smul j θ h).symm))
  obtain ⟨T, a, b, ψ, pr, hT⟩ := exists_injective_gradedMapCondition completeCurveMapsFreeValues_holds ge_holds (averagingOperatorExists_of_germsNatural ge_holds) AbsoluteGenusZero.N.liftingStatement_holds cc nw.1 hθ si ag mo tp Ji mJ hP sp eP mv hd
  obtain ⟨_, _, _, h1, -, -, -, h5, h6⟩ := mo
  obtain ⟨K₀, K₁, k⟩ := exists_equivariant_of_fix_subfields completeCurveMapsFreeValues_holds ge_holds AbsoluteGenusZero.N.liftingStatement_holds cc.2.2.1 (fun i => (h1 i).1) hJ hT pr
  refine ⟨T, a, ne_zero_of_injective_of_range_eq_iSup b h5 h6, K₀.image Subtype.val, Finset.univ.biUnion fun i => (K₁ i).image Subtype.val, fun G s q s' q' s1 s2 f1 f2 => ?_⟩
  exact k G s q s' q' s1 s2 (fun z o => f1 _ (Finset.mem_image_of_mem _ o)) fun i z o => f2 i _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ o⟩) z.2
set_option maxHeartbeats 800000 in
theorem j1_of (j0 : J0) : J1 := by
  intro p _ F _ _ _ L Z π d m cc V _ _ ι g nw Y θ τ η hY hθ sy si ag Ω' _ _ _ r C ε B mo
  have tp := (j0 p F L Z π d m cc V ι g nw Y θ τ η hY hθ sy).2 si
  obtain rfl : Y = fun _ => Z := funext fun i => by rw [Subsingleton.elim i 0, hY]
  exact exists_equivariant_of_fix_finsets (j := ((τ d).eigenspace θ).subtype) cc nw (Submodule.injective_subtype _) (Submodule.range_subtype _) hθ sy si ag mo tp
end ProPGrothendieck.CurveTowers.N
