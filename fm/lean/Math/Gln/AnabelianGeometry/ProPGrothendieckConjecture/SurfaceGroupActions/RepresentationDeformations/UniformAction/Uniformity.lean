import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.WeightEigenfunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.TensorProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.TraceFormulaOpenSubgroup

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]}

theorem semilinearAction_combination {H : Subgroup (padicInertiaSubgroup p)} (s : H →* X.E) (h : TransformsBy ρ φ) (t : H) (c : ι → ℂ_[p]) :
    sa s t (cb φ c) = cb φ (bc (ρ (s t)) *ᵥ fun i => t.1 • c i) := by
  funext q
  rw [combination_mulVec_of_transformsBy h]
  simp only [sa, cb, Algebra.smul_def]
  show (t.1 : padicAbsGaloisGroup p) • _ = ∑ x, _ * (t.1 : padicAbsGaloisGroup p) • c x
  simp only [padicAbsGalois_smul_def, map_sum, map_mul]
  simp only [← padicAbsGalois_smul_def, padicAbsGalois_smul_algebraMap]

omit [DecidableEq ι] in
theorem exists_linearEquiv_combination {O : Subgroup X.Q} (o : IsOpen (O : Set X.Q)) (inj : Function.Injective (cb φ)) (ho : ∀ f, (∃ c, f = cb φ c) ↔ IsZeroExtendedHom O f) :
    ∃ e : (ι → ℂ_[p]) ≃ₗ[ℂ_[p]] SenOperatorFreeProP.ContinuousPadicComplexHoms p O, ∀ c (x : O), (e c).1 x = cb φ c x := by
  classical
  have hc := fun c => (ho _).1 ⟨c, rfl⟩
  let l : (ι → ℂ_[p]) →ₗ[ℂ_[p]] SenOperatorFreeProP.ContinuousPadicComplexHoms p O :=
    { toFun := fun c => ⟨fun x => cb φ c x, (hc c).1.comp continuous_subtype_val, fun x y => (hc c).2.2 _ x.2 _ y.2⟩
      map_add' := fun a b => Subtype.ext (funext fun x => congrFun ((ntL φ).map_add a b) x)
      map_smul' := fun a b => Subtype.ext (funext fun x => congrFun ((ntL φ).map_smul a b) x) }
  refine ⟨LinearEquiv.ofBijective l ⟨fun a b e => inj (funext fun x => ?_), fun f => ?_⟩, fun _ _ => rfl⟩
  · by_cases hx : x ∈ O
    · exact congrFun (congrArg Subtype.val e) ⟨x, hx⟩
    · rw [(hc a).2.1 x hx, (hc b).2.1 x hx]
  let g : X.F := fun x => if h : x ∈ O then f.1 ⟨x, h⟩ else 0
  suffices hg : IsZeroExtendedHom O g by
    obtain ⟨c, e⟩ := (ho g).2 hg
    refine ⟨c, Subtype.ext (funext fun x => ?_)⟩
    show cb φ c x = _
    rw [← e]
    exact dif_pos x.2
  refine ⟨?_, fun x hx => dif_neg hx, fun x hx y hy => ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ O
    · refine ContinuousOn.continuousAt (s := O) ?_ (o.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      refine f.2.1.congr fun y => ?_
      exact (dif_pos (show y.1 ∈ O from y.2) : g y = _).symm
    · refine (continuousAt_const (y := (0 : ℂ_[p]))).congr ?_
      filter_upwards [(O.isClosed_of_isOpen o).isOpen_compl.mem_nhds hx] with y hy
      exact (dif_neg (show y ∉ O from hy) : g y = 0).symm
  · simp only [g, dif_pos hx, dif_pos hy, dif_pos (O.mul_mem hx hy)]
    exact f.2.2 ⟨x, hx⟩ ⟨y, hy⟩

theorem trace_aeval_mul_eq_eval_zero_add_eval_one (ha : LayerCohomology) (eg : SenEigenvectors) {H : Subgroup (padicInertiaSubgroup p)} {s : H →* X.E} {Θ : Fam p X.E} (pt : IsInertiaSectionWithSenOperators s Θ) (uu : PowerTraceConditionOutside Θ)
    {O : Subgroup X.Q} (st : IsOpenActionStableSubgroup O) : IsOpen (O : Set X.Q) ∧ O.Normal ∧ FiniteDimensional ℂ_[p] (SenOperatorFreeProP.ContinuousPadicComplexHoms p O) ∧
    ∃ Th, SenOperatorFreeProP.ThSpec p (X.κ.comp s) O Th ∧ ∀ d ∉ O, ∀ c, SenOperatorFreeProP.CSpecC p O d c → ∀ P : Polynomial ℂ_[p],
      LinearMap.trace ℂ_[p] (SenOperatorFreeProP.ContinuousPadicComplexHoms p O) (Polynomial.aeval Th P * c) = P.eval 0 + P.eval 1 := by
  obtain ⟨on, n, ρ, φ, tf, hm⟩ := (ha.1 p X O).2 st
  obtain ⟨-, -, -, -, t2, inj, ho, -⟩ := ha.2 p X _ ρ φ O tf hm
  obtain ⟨e, he⟩ := exists_linearEquiv_combination st.1 inj ho
  let E : Matrix (Fin n) (Fin n) ℂ_[p] ≃ₐ[ℂ_[p]] Module.End ℂ_[p] (SenOperatorFreeProP.ContinuousPadicComplexHoms p O) := toLinAlgEquiv'.trans (e.conjAlgEquiv ℂ_[p])
  have hE : ∀ A c, E A (e c) = e (A *ᵥ c) := fun A c => by simp [E]
  have tE : ∀ A, LinearMap.trace ℂ_[p] _ (E A) = A.trace := fun A => by
    rw [← trace_toLin'_eq, ← LinearMap.trace_conj' (toLin' A) e]
    rfl
  refine ⟨st.1, on, e.finiteDimensional, E (-Θ _ ρ), fun U k f uo _ uk ue => ?_, fun d hd c hc P => ?_⟩
  · obtain ⟨c, rfl⟩ := e.surjective f
    rw [show ((e c : SenOperatorFreeProP.ContinuousPadicComplexHoms p O) : O → ℂ_[p]) = fun v : O => cb φ c v from funext (he c)] at ue
    have u := (weight_eigenfunction_eq_character_zpow_smul s O U k _ ((ho _).1 ⟨c, rfl⟩) uk).1 ue
    have := eg p H _ (ρ.comp s) _ (-k) c X.odd pt.1 (tf.1.comp pt.2.1) (pt.2.2.2.2 _ ρ tf.1) (by
      filter_upwards [(uo.preimage continuous_subtype_val).mem_nhds (show (1 : H) ∈ _ from U.one_mem)] with t ht
      apply inj
      rw [MonoidHom.comp_apply, ← semilinearAction_combination s tf, u t ht]
      exact ((ntL φ).map_smul _ _).symm)
    rw [hE, neg_mulVec, this, ← map_smul, Int.cast_neg, neg_smul, neg_neg]
  have cE : c = E (bc (ρ (X.j d⁻¹))) := LinearMap.ext fun f => Subtype.ext (funext fun x => by
    obtain ⟨a, rfl⟩ := e.surjective f
    rw [hE, he, combination_mulVec_of_transformsBy tf, ← map_inv, inv_inv, (X.inn 1 d).2.1, hc (e a) x ⟨_, on.conj_mem _ x.2 d⟩ rfl, he]
    rfl)
  have di : d⁻¹ ∉ O := fun h => hd (O.inv_mem_iff.1 h)
  rw [cE, Polynomial.aeval_algHom_apply, ← map_mul, tE, trace_mul_comm]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, mul_add, trace_add, hP, hQ, Polynomial.eval_add, Polynomial.eval_add]
    ring
  | monomial j a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, mul_smul_comm, trace_smul, Polynomial.eval_monomial, Polynomial.eval_monomial, smul_eq_mul,
      ← mul_add, ← neg_one_smul ℂ_[p] (Θ _ ρ), smul_pow, mul_smul_comm, trace_smul, smul_eq_mul]
    congr 1
    rcases j.eq_zero_or_pos with rfl | hj
    · rw [pow_zero, pow_zero, pow_zero, pow_zero, one_mul, mul_one, ← AddMonoidHom.map_trace, t2 _ di, map_ofNat]
      norm_num
    · rw [uu _ ρ φ O tf hm _ di j hj, ← mul_pow, zero_pow hj.ne']
      simp

theorem uniformSenWeights_of_senEigenvectors : LayerCohomology → InvariantHomomorphismsExtend → AV → SenEigenvectors → UniformSenWeights := fun ha _ _ eg p _ X _ s _ pt uu g =>
  exists_uniform_of_traceFormula g (X.con.2.2.comp (pt.2.1.prodMap continuous_id)) pt.1
    (fun V hV => let ⟨O, h, st, ne⟩ := (ha.1 p X V).1 hV; ⟨O, h, trace_aeval_mul_eq_eval_zero_add_eval_one ha eg pt uu st, ne⟩)
    (trace_aeval_mul_eq_eval_zero_add_eval_one (s := s) ha eg pt uu ⟨by simp, fun _ _ _ => Subgroup.mem_top _⟩)
end ProPGrothendieck.SurfaceGroupOuterActions.C
