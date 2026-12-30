import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingCohomology
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingEigenspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part08.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part08.Part05

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
open Module TensorProduct
open Polynomial (cyclotomic)
open ProPGrothendieck (Ge Cv)
open ProPGrothendieck.AbsoluteGenusZero (CurveHomProduct IsCurvePermutingAction IsCurveMotiveRealization CurveCorrespondenceOperators completeCurveMapsFreeValues_holds)
open ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)

attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction

namespace Scalars
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {θ : ℂ_[p]}

theorem exists_dual_powers (irreducible : Irreducible (cyclotomic N ℚ_[p]))
    (hθ : IsPrimitiveRoot θ N) : ∃ f : Fin N.totient → ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p],
      ∀ s t : Fin N.totient, f s (θ ^ t.1) = if t = s then 1 else 0 := by
  have : NeZero N := ⟨ne_zero_of_irreducible_cyclotomic irreducible⟩
  have independent := linearIndependent_pow (K := ℚ_[p]) θ
  rw [← hθ.minpoly_eq_cyclotomic_of_irreducible irreducible, Polynomial.natDegree_cyclotomic]
    at independent
  obtain ⟨f, hf⟩ := (Finsupp.linearCombination ℚ_[p] fun t : Fin N.totient => θ ^ t.1)
    |>.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 independent)
  refine ⟨fun s => Finsupp.lapply s ∘ₗ f, fun s t => ?_⟩
  simpa [Finsupp.single_apply] using
    DFunLike.congr_fun (LinearMap.congr_fun hf (Finsupp.single t 1)) s

variable {V H : Type} [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup H] [Module ℂ_[p] H]

theorem partsBounded [FiniteDimensional ℚ_[p] V] (e : ℂ_[p] ⊗[ℚ_[p]] V ≃ₗ[ℂ_[p]] H)
    {A : End ℚ_[p] V} {B : End ℂ_[p] H} (h : ∀ x, e (A.baseChange ℂ_[p] x) = B (e x)) (hN : N ≠ 0)
    (dvd : p ∣ N) (hθ : IsPrimitiveRoot θ N) {n : ℕ}
    (bound : ∀ i : ℕ, ¬ p ∣ i → finrank ℂ_[p] (B.eigenspace (θ ^ i)) ≤ n) : PartsBounded A N n := by
  have : NeZero N := ⟨hN⟩
  refine fun M hM faithful =>
    finrank_cyclotomicPart_le e h (hθ.pow hN.bot_lt (Nat.div_mul_cancel hM).symm) fun μ hμ => ?_
  obtain ⟨i, -, rfl⟩ := hθ.eq_pow_of_pow_eq_one ((hμ.pow_eq_one_iff_dvd N).2 hM)
  refine bound i fun ⟨k, hk⟩ => faithful (hμ.dvd_of_pow_eq_one _ ?_)
  rw [← pow_mul, hk, mul_right_comm, Nat.mul_div_cancel' dvd, pow_mul, hθ.pow_eq_one, one_pow]

variable {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] {r : ℕ}
  {C : Fin r → IntermediateField (PadicAlgCl p) Ω} {P : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H}
  {ε : End ℂ_[p] (CurveHomProduct p C)} {B : Set (H →ₗ[ℂ_[p]] CurveHomProduct p C)}

set_option maxHeartbeats 800000 in
theorem exists_rational_correspondence (curves : ∀ i, Cv (C i) ∅)
    (spans : Submodule.span ℂ_[p] (Set.range P) = ⊤)
    (irreducible : Irreducible (cyclotomic N ℚ_[p])) (hθ : IsPrimitiveRoot θ N)
    {D : End ℂ_[p] (CurveHomProduct p C)} (hD : actsOnGermsByMatrix C id D)
    (coefficients : ε ∈ Submodule.span (Subfield.closure {θ}) (CurveCorrespondenceOperators p C))
    (image : ε.range = ⨆ T ∈ B, T.range) :
    ∃ A, j1M id A ∧ (∀ f w, D w = θ • w → linearFormGerms C f (ε w) = A (linearFormGerms C f w)) ∧
      ∀ f w, A (linearFormGerms C f w) ∈ ⨆ ψ ∈ linearFormOfValuesSpan P B, ψ.range := by
  obtain ⟨dual, hdual⟩ := exists_dual_powers irreducible hθ
  obtain ⟨α, hα, hε⟩ := exists_correspondence_parts_sum_pow_smul curves
    (fun _ => exists_rat_sum_pow_of_mem_cyclotomic_closure hθ (ne_zero_of_irreducible_cyclotomic irreducible).bot_lt) coefficients
  obtain ⟨A, rational, hA⟩ : actsOnGermsByMatrix C id (∑ t, α t * D ^ t.1) := by
    simpa only [Rat.cast_one, one_smul] using
      actsOnGermsByMatrix_sum_smul Finset.univ (fun _ => 1) fun t => (hα t).pw hD t.1
  refine ⟨A, rational, fun f w hw => ?_, fun f w => ?_⟩
  · exact (congrArg _ ((LinearMap.congr_fun hε w).trans (sum_pow_smul_apply_of_eigenvector α D θ w hw))).trans (hA f w)
  rw [← hA, LinearMap.sum_apply, map_sum]
  refine sum_mem fun s _ => ?_
  choose M _ hM using hα
  obtain ⟨w', hw'⟩ := exists_linearFormGerms_eq_smul curves (linearFormGerms_mem_germSpanOfClasses completeCurveMapsFreeValues_holds curves f ((D ^ s.1) w))
  have term (t : Fin N.totient) : linearFormGerms C (dual s) ((θ ^ t.1 • α t) w') =
      M t (dual s (θ ^ t.1) • linearFormGerms C f ((D ^ s.1) w)) := by
    rw [LinearMap.smul_apply, linearFormGerms_smul, hM, hw', LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one]
  have mem := linearFormGerms_mem_iSup_range spans (image.le ⟨w', rfl⟩) (dual s)
  rwa [hε, LinearMap.sum_apply, map_sum,
    Fintype.sum_eq_single s fun t ne => by rw [term, hdual, if_neg ne, zero_smul, map_zero],
    term, hdual, if_pos rfl, one_smul, ← hM] at mem

variable {F : Type} [Field F] [Algebra (PadicAlgCl p) F] {L : Subfield F}
  {Y : IntermediateField (PadicAlgCl p) F} {π : (F ≃ₐ[L] F) →* padicAbsGaloisGroup p} {d : F ≃ₐ[L] F}
  {η : (F ≃ₐ[L] F) →* End ℂ_[p] H}

structure IsAverage (d : F ≃ₐ[L] F) (N : ℕ) (θ : ℂ_[p]) (g : (F ≃ₐ[L] F) →* End ℚ_[p] V)
    (ι : V →ₗ[ℚ_[p]] Ge Y → ℚ_[p]) (η : (F ≃ₐ[L] F) →* End ℂ_[p] H) (J : H →ₗ[ℂ_[p]] Ge Y → ℂ_[p])
    (P : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H) : Prop where
  source_injective : Function.Injective ι
  source_action : ∀ (γ : F ≃ₐ[L] F) v v', CarriesFunctionTo γ (ι v) (ι v') → v' = g γ v
  injective : Function.Injective J
  action : ∀ (γ : F ≃ₐ[L] F) l, CarriesFunctionTo γ (J l) (J (η γ l))
  deck : ∀ l, η d l = θ • l
  average : ∀ v, J (P v) = fun u => ∑ i ∈ Finset.range N, ι (g (d ^ i) v) u • θ⁻¹ ^ i
  spans : Submodule.span ℂ_[p] (Set.range P) = ⊤
  equivariant : ∀ γ v, P (g γ v) = η γ (P v)
  adjoin_eq_top : Algebra.adjoin ℂ_[p] (Set.range η) = ⊤

set_option maxHeartbeats 800000 in
theorem IsAverage.exists_extension {g : (F ≃ₐ[L] F) →* End ℚ_[p] V} {ι : V →ₗ[ℚ_[p]] Ge Y → ℚ_[p]}
    {J : H →ₗ[ℂ_[p]] Ge Y → ℂ_[p]} (h : IsAverage d N θ g ι η J P) (cover : IsCyclicCover Y π d N)
    (irreducible : Irreducible (cyclotomic N ℚ_[p])) (hθ : IsPrimitiveRoot θ N)
    (simple : IsSimple g d) (rigid : ProPGrothendieck.CurveTowers.N.CyclicCoveringThirdCondition π d ι g)
    (motive : IsCurveMotiveRealization C (fun γ => π γ) η (Subfield.closure {θ}) ε B) :
    ∃ T ∈ Submodule.span ℂ_[p] B, Function.Injective T ∧ ∃ ψ, ProPGrothendieck.CurveTowers.N.GradedMapCondition ι Set.univ ψ ∧
      ∀ l (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]), ∃ v, ι v = f ∘ J l ∧ linearFormGerms C f (T l) = ψ v := by
  obtain ⟨σ, a, ρ, smooth, action, coefficients, idempotent, ne_zero, image⟩ := motive
  have curves := fun i => (smooth i).1
  have deck (v) : P (g d v) = θ • P v := (h.equivariant d v).trans (h.deck _)
  have equivariant (γ) (T) (hT : T ∈ B) (v) : T (P (g γ v)) = ρ γ (T (P v)) :=
    (congrArg T (h.equivariant γ v)).trans (LinearMap.congr_fun ((action γ).2.2 T hT) (P v))
  have rational (γ) : actsOnGermsByMatrix C (π γ) (ρ γ) := actsOnGermsByMatrix_of_symmetry completeCurveMapsFreeValues_holds ge_holds curves (action γ).1
    (b := fun i => ⟨(a γ i, (π γ).toRingEquiv), ((action γ).1 i).1⟩) fun _ => ⟨rfl, rfl⟩
  obtain ⟨A, hA, agrees, mem⟩ := exists_rational_correspondence curves h.spans irreducible hθ
    (D := ρ d) (by have := rational d; rwa [cover.deck] at this) coefficients image
  have fixed : ∀ ψ ∈ linearFormOfValuesSpan P B, ∀ v, ψ v = A (ψ v) := fun ψ => linearFormOfValuesSpan_apply_comm (D := 1) fun f T hT v => by
    obtain ⟨w, hw⟩ : T (P v) ∈ ε.range :=
      image.ge (Submodule.mem_iSup_of_mem T (Submodule.mem_iSup_of_mem hT ⟨_, rfl⟩))
    refine (congrArg (linearFormGerms C f) ?_).trans (agrees f (T (P v))
      ((equivariant d T hT v).symm.trans ((congrArg T (deck v)).trans (T.map_smul _ _))))
    exact hw.symm.trans ((LinearMap.congr_fun idempotent w).symm.trans (congrArg ε hw))
  obtain ⟨ψ, hψ, ψ_ne_zero, commutes⟩ := rigid Ω r _ (ProPGrothendieck.CurveTowers.N.gradedMapSpaceCondition_linearFormOfValuesSpan completeCurveMapsFreeValues_holds ge_holds
    (averagingOperatorExists_of_germsNatural ge_holds) liftingStatement_holds cover.map_constant h.source_action smooth (fun γ => (action γ).1)
    equivariant h.spans deck ne_zero image hA fixed mem)
  choose R _ hR using rational
  have ψ_equivariant (γ) := linearFormOfValuesSpan_apply_comm (D := g γ) (A := R γ)
    (fun f T hT v => (congrArg (linearFormGerms C f) (equivariant γ T hT v)).trans (hR γ f _)) hψ
  have kernel : ψ.ker = ⊥ := (simple.1 _ fun γ v hv => LinearMap.mem_ker.2 (by
    rw [ψ_equivariant, LinearMap.mem_ker.1 hv, map_zero])).resolve_right
    fun top => ψ_ne_zero (LinearMap.ker_eq_top.1 top)
  obtain ⟨T, hT⟩ := ProPGrothendieck.CurveTowers.N.exists_scalar_extension_linearFormGerms_eq completeCurveMapsFreeValues_holds ge_holds curves h.source_injective
    (D := fun i v => g (d ^ i) v) h.average h.spans (linearFormOfValuesSpan_apply_mem_germSpan completeCurveMapsFreeValues_holds curves hψ)
  have T_equivariant (γ l) : T (η γ l) = ρ γ (T l) := eq_of_linearFormGerms_eq completeCurveMapsFreeValues_holds ge_holds curves fun f => by
    obtain ⟨v, hv, value⟩ := hT l f
    obtain ⟨v', hv', value'⟩ := hT (η γ l) f
    rw [value', hR, value, h.source_action γ v v' fun u u' hu =>
      (congrFun hv' u').trans ((congrArg f (h.action γ l u u' hu)).trans (congrFun hv u).symm),
      ψ_equivariant]
  have T_fixed (l) : ε (T l) = T l := eq_of_linearFormGerms_eq completeCurveMapsFreeValues_holds ge_holds curves fun f => by
    obtain ⟨v, -, value⟩ := hT l f
    rw [agrees f (T l)
      ((T_equivariant d l).symm.trans ((congrArg T (h.deck l)).trans (T.map_smul _ _))), value,
      ← fixed ψ hψ]
  refine ⟨T, equivariant_mem_span_of_range_le η ρ h.adjoin_eq_top (fun γ => (action γ).2.2)
    (fun γ => LinearMap.ext (T_equivariant γ)) fun l => image.le ⟨T l, T_fixed l⟩,
    (injective_iff_map_eq_zero T).2 fun l hl => h.injective (funext fun u => ?_), ψ, commutes, hT⟩
  rw [map_zero]
  refine (forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun f => ?_
  obtain ⟨v, hv, value⟩ := hT l f
  rw [hl, map_zero] at value
  rw [LinearMap.ker_eq_bot'.1 kernel v value.symm, map_zero] at hv
  exact (congrFun hv u).symm

variable [IsAlgClosed F]

set_option maxHeartbeats 800000 in
theorem exists_isAverage (rigidity : CohomologyRigidity) (odd : p ≠ 2)
    (cover : IsCyclicCover Y π d N) (irreducible : Irreducible (cyclotomic N ℚ_[p]))
    (hθ : IsPrimitiveRoot θ N) {W : Type} [AddCommGroup W] [Module ℂ_[p] W]
    {J : W →ₗ[ℂ_[p]] Ge Y → ℂ_[p]} (J_injective : Function.Injective J)
    (J_range : J.range = Submodule.span ℂ_[p] (ProPGrothendieck.AbsoluteGenusZero.PadicComplexHoms p (ProPGrothendieck.MaxProPUnramifiedKernel Y ∅ p : Set (Ge Y))))
    {τ : (F ≃ₐ[L] F) → End ℂ_[p] W} (hτ : ∀ (γ : F ≃ₐ[L] F) w, CarriesFunctionTo γ (J w) (J (τ γ w)))
    {j : H →ₗ[ℂ_[p]] W} (injective : Function.Injective j) (range : j.range = (τ d).eigenspace θ)
    (hη : ∀ γ l, j (η γ l) = τ γ (j l)) {n : ℕ}
    (bound : ∀ i : ℕ, ¬ p ∣ i → finrank ℂ_[p] ((τ d).eigenspace (θ ^ i)) ≤ n)
    (tails : Tails (inertialOver p L) Y d.toRingEquiv N n) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[p] V) (g : (F ≃ₐ[L] F) →* End ℚ_[p] V)
      (ι : V →ₗ[ℚ_[p]] Ge Y → ℚ_[p]) (P : _),
      IsAverage d N θ g ι η (J ∘ₗ j) P ∧ IsSimple g d ∧ ProPGrothendieck.CurveTowers.N.CyclicCoveringThirdCondition π d ι g := by
  have := finiteDimensional_cohomology cover.curve
  obtain ⟨T, hT, central⟩ := exists_action cover
  obtain ⟨e, value, natural⟩ := exists_baseChange cover.curve J_injective J_range
  have he (γ : F ≃ₐ[L] F) := natural γ.toRingEquiv (T γ) (τ γ) (cover.map_mem γ) (hT γ) (hτ γ)
  obtain ⟨g, hg⟩ := exists_restrict_cyclotomicPart T central N
  let ι := (PadicH1OfSubfield p Y).subtype ∘ₗ (cyclotomicPart (T d) N).subtype
  have ι_injective : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have moves (γ : F ≃ₐ[L] F) (v) : CarriesFunctionTo γ (ι v) (ι (g γ v)) := by
    have := hT γ v.1
    rwa [← hg] at this
  obtain ⟨simple, rigid⟩ := rigidity p F L Y π d N n (T d) odd cover irreducible (hT d)
    (partsBounded e (he d) cover.ne_zero tails.1 hθ bound) tails _ ι g ι_injective
    (by rw [LinearMap.range_comp, Submodule.range_subtype]) moves
  obtain ⟨P, average, spans, equivariant, top⟩ :=
    exists_average e he central irreducible hθ injective range hη hg simple.1 simple.2
  have values (v u) : J (j (P v)) u = ∑ i ∈ Finset.range N, ι (g (d ^ i) v) u • θ⁻¹ ^ i := by
    have sum := congrFun ((congrArg J (average v)).trans (map_sum J _ _)) u
    refine (sum.trans (Finset.sum_apply u _ _)).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact value (θ⁻¹ ^ i) (g (d ^ i) v).1 u
  refine ⟨cyclotomicPart (T d) N, inferInstance, inferInstance, g, ι, P, ?_, simple, rigid⟩
  exact
    { source_injective := ι_injective
      source_action γ v v' h := ι_injective (j1_mv γ.toRingEquiv (cover.map_mem γ) h (moves γ v))
      injective := J_injective.comp injective
      action γ l := by rw [LinearMap.comp_apply, LinearMap.comp_apply, hη]; exact hτ γ _
      deck l := injective ((hη d l).trans
        ((End.mem_eigenspace_iff.1 (range.le ⟨l, rfl⟩)).trans (j.map_smul θ l).symm))
      average v := funext (values v)
      spans := spans
      equivariant := equivariant
      adjoin_eq_top := top }

variable (η) in
def HasCommutingMaps {Z : Fin 1 → IntermediateField (PadicAlgCl p) F} (j : H →ₗ[ℂ_[p]] CurveHomProduct p Z)
    (π : (F ≃ₐ[L] F) → PadicAlgCl p → PadicAlgCl p) (θ : ℂ_[p]) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] (r : ℕ)
    (C : Fin r → IntermediateField (PadicAlgCl p) Ω) ε B, IsCurveMotiveRealization C π η (Subfield.closure {θ}) ε B →
    ∃ A ∈ Submodule.span ℂ_[p] B, A ≠ 0 ∧ ∃ (S : Finset F) (S' : Finset Ω), ∀ σ s ρ s' ρ',
      IsCurvePermutingAction Z σ 1 s ρ → IsCurvePermutingAction C σ 1 s' ρ' → (∀ z ∈ S, s 0 z = z) →
      (∀ i, ∀ z ∈ S', z ∈ C i → s' i z = z) → ∀ l l', j l' = ρ (j l) → A l' = ρ' (A l)

theorem IsAverage.hasCommutingMaps {g : (F ≃ₐ[L] F) →* End ℚ_[p] V} {ι : V →ₗ[ℚ_[p]] Ge Y → ℚ_[p]}
    {J : H →ₗ[ℂ_[p]] Ge Y → ℂ_[p]} (h : IsAverage d N θ g ι η J P)
    {j : H →ₗ[ℂ_[p]] CurveHomProduct p fun _ : Fin 1 => Y} (hJ : ∀ l, J l = (j l 0).1)
    (cover : IsCyclicCover Y π d N) (irreducible : Irreducible (cyclotomic N ℚ_[p]))
    (hθ : IsPrimitiveRoot θ N) (simple : IsSimple g d) (rigid : ProPGrothendieck.CurveTowers.N.CyclicCoveringThirdCondition π d ι g) :
    HasCommutingMaps η j (fun γ => π γ) θ := by
  classical
  intro Ω _ _ _ r C ε B motive
  obtain ⟨A, mem, injective, ψ, commutes, extension⟩ :=
    h.exists_extension cover irreducible hθ simple rigid motive
  obtain ⟨_, _, _, smooth, -, -, -, ne_zero, image⟩ := motive
  obtain ⟨S, S', hS⟩ := ProPGrothendieck.CurveTowers.N.exists_equivariant_of_fix_subfields completeCurveMapsFreeValues_holds ge_holds liftingStatement_holds cover.curve
    (fun i => (smooth i).1) hJ extension commutes
  refine ⟨A, mem, ProPGrothendieck.CurveTowers.N.ne_zero_of_injective_of_range_eq_iSup injective ne_zero image, S.image Subtype.val,
    Finset.univ.biUnion fun i => (S' i).image Subtype.val, fun σ s ρ s' ρ' hρ hρ' hs hs' => ?_⟩
  exact hS σ s ρ s' ρ' hρ hρ' (fun z hz => hs _ (Finset.mem_image_of_mem _ hz)) fun i z hz =>
    hs' i _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩) z.2

theorem rigid_eigenspace (rigidity : CohomologyRigidity) (odd : p ≠ 2)
    {Z : Fin 1 → IntermediateField (PadicAlgCl p) F} (cover : IsCyclicCover (Z 0) π d N)
    (irreducible : Irreducible (cyclotomic N ℚ_[p])) (hθ : IsPrimitiveRoot θ N)
    {τ : (F ≃ₐ[L] F) → End ℂ_[p] (CurveHomProduct p Z)} (j : H →ₗ[ℂ_[p]] CurveHomProduct p Z)
    (injective : Function.Injective j) (range : j.range = (τ d).eigenspace θ)
    (action : ∀ γ, IsCurvePermutingAction Z (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, j (η γ l) = τ γ (j l)) {n : ℕ}
    (bound : ∀ i : ℕ, ¬ p ∣ i → finrank ℂ_[p] ((τ d).eigenspace (θ ^ i)) ≤ n)
    (tails : Tails (inertialOver p L) (Z 0) d.toRingEquiv N n) :
    Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ ∧ HasCommutingMaps η j (fun γ => π γ) θ := by
  obtain ⟨Y, rfl⟩ : ∃ Y, Z = fun _ => Y := ⟨Z 0, funext fun i => congrArg Z (Subsingleton.elim i 0)⟩
  obtain ⟨J, hJ⟩ : ∃ J : (CurveHomProduct p fun _ : Fin 1 => Y) →ₗ[ℂ_[p]] Ge Y → ℂ_[p], ∀ w, J w = (w 0).1 :=
    ⟨Submodule.subtype _ ∘ₗ LinearMap.proj 0, fun _ => rfl⟩
  have J_injective : Function.Injective J := fun w w' h =>
    funext fun i => Subtype.ext (by rwa [Subsingleton.elim i 0, ← hJ, ← hJ])
  have J_range : J.range = Submodule.span ℂ_[p] (ProPGrothendieck.AbsoluteGenusZero.PadicComplexHoms p (ProPGrothendieck.MaxProPUnramifiedKernel Y ∅ p : Set (Ge Y))) :=
    le_antisymm (fun _ ⟨w, h⟩ => h ▸ hJ w ▸ (w 0).2) fun l h => ⟨fun _ => ⟨l, h⟩, hJ _⟩
  have hτ (γ : F ≃ₐ[L] F) (w) : CarriesFunctionTo γ (J w) (J (τ γ w)) := by
    rw [hJ, hJ]
    exact ((action γ).1 0).2.2 w
  obtain ⟨V, _, _, g, ι, P, average, simple, rigid⟩ :=
    exists_isAverage (Y := Y) (W := CurveHomProduct p fun _ : Fin 1 => Y) (J := J) (τ := τ) (j := j) (η := η)
      rigidity odd cover irreducible hθ J_injective J_range hτ injective range
      (fun γ => (action γ).2) bound tails
  exact ⟨average.adjoin_eq_top,
    average.hasCommutingMaps (fun l => hJ (j l)) cover irreducible hθ simple rigid⟩

end Scalars

set_option maxHeartbeats 800000 in
theorem cyclicRigidity_of_cohomology (rigidity : CohomologyRigidity) : CyclicRigidity := by
  intro p _ F _ _ _ L B₀ Y y ζ d N n θ π τ η odd irreducible form hY curve ne_zero root hζ hθ deck hd
    action _ bound tails
  have hπ (γ : F ≃ₐ[L] F) (c) : γ (algebraMap _ F c) = algebraMap _ F (π γ c) := ((action γ).1 0).1 c
  have constants (c : ℚ_[p]) : algebraMap (PadicAlgCl p) F (algebraMap _ _ c) ∈ L :=
    form.ge (Subfield.subset_closure (Set.mem_union_right _ (Set.mem_range_self c)))
  refine (ProPGrothendieck.CurveTowers.N.lc_pi constants π hπ).elim fun π' h => ?_
  subst h
  have cover : IsCyclicCover (Y 0) π' d N := Scalars.isCyclicCover
    (ne_zero_of_irreducible_cyclotomic irreducible) ⟨B₀, form⟩ curve hπ
    (AlgEquiv.ext (congrFun deck)) hY ne_zero root hζ hd
  have := Scalars.rigid_eigenspace (H := (τ d).eigenspace θ) (Z := Y) (τ := τ) (η := η) rigidity odd
    cover irreducible hθ ((τ d).eigenspace θ).subtype Subtype.val_injective
    (Submodule.range_subtype _) action bound tails
  exact this

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
