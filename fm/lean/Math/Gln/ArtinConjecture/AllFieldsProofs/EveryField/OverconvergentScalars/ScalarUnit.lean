import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.ReferenceFunction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.IdentityPrinciple
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundaryValues
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.OverconvergentUnitScalar
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec Filter Topology
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.EF.An
open ArtinAllFields.EF.An.ClassicalWeights (mn hwf NormToPadicComplex)
open _root_.ArtinAllFields.EF.Op (mu IsCont)
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}

theorem mem_span_pow {z : Z2 p} {e : ℕ} (h : ‖(z : PadicAlgCl p)‖ ≤ (p : ℝ)⁻¹ ^ e) : z ∈ Ideal.span {(p : Z2 p)} ^ e := by
  have hp : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hn : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
  have m : (z : PadicAlgCl p) / (p : PadicAlgCl p) ^ e ∈ Z2 p := by
    refine ⟨div_mem z.2.1 (pow_mem (natCast_mem _ _) _), ?_⟩
    rw [norm_div, norm_pow, hn]
    exact div_le_one_of_le₀ h (by positivity)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨⟨_, m⟩, Subtype.ext (by push_cast; field_simp)⟩

theorem cont_of_continuous {X : Type} [TopologicalSpace X] {f : X → Z2 p} (c : HasCompactSupport f) (h : Continuous fun x => inc (f x)) :
    IsCont (Ideal.span {(p : Z2 p)}) f := by
  refine ArtinAllFields.EF.Op.IsCont.of_near c fun e x => ?_
  have pos : (0 : ℝ) < (p : ℝ)⁻¹ ^ e := pow_pos (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) e
  filter_upwards [(h.tendsto x).eventually (Metric.closedBall_mem_nhds _ pos)] with y hy
  refine mem_span_pow ?_
  rw [← GroupRingFactorisation.norm_inc, map_sub, ← dist_eq_norm]
  exact hy

theorem continuous_fieldNorm : Continuous (NormToPadicComplex (p := p) (K := K)) := by
  have e : (NormToPadicComplex (p := p) (K := K) : K → ℂ_[p]) = fun z => ∏ σ, embIn ℂ_[p] σ z := funext ClassicalWeights.Nm_eq_prod_embIn
  rw [e]
  exact continuous_finsetProd _ fun σ _ => (AddMonoidHomClass.isometry_of_norm _ fun z => FarTwistSite.norm_embIn σ z).continuous

theorem isCont_span_p_referenceFunction (w : Fin N → ℤ) : IsCont (Ideal.span {(p : Z2 p)}) (ref (Z2 p) w : GL (Fin N) K → Z2 p) := by
  classical
  have cl : IsClopen (iwahoriSubgroup₈ K N : Set (GL (Fin N) K)) := ⟨(iwahoriSubgroup₈ K N).isClosed_of_isOpen isOpen_iwahori₇, isOpen_iwahori₇⟩
  refine cont_of_continuous (.intro isCompact_iwahori₅ fun x n => if_neg n) ?_
  have e : (fun x : GL (Fin N) K => inc (ref (Z2 p) w x)) = (iwahoriSubgroup₈ K N : Set (GL (Fin N) K)).indicator fun x => NormToPadicComplex (hwf (fun i => w i + i) x⁻¹.1) := by
    funext x
    by_cases h : x ∈ iwahoriSubgroup₈ K N
    · rw [Set.indicator_of_mem (by exact h), ref, if_pos h]
      simp only [Algebra.algebraMap_self_apply, hwf, map_prod, ClassicalWeights.det_submatrix_eq_leadingMinor, ClassicalWeights.inc_cycPow (ClassicalWeights.norm_leadingMinor_of_mem_iwahori ((iwahoriSubgroup₈ K N).inv_mem h) _), Nat.cast_succ, add_assoc]
    · rw [Set.indicator_of_notMem (by exact h), ref, if_neg h, map_zero]
  rw [e]
  refine continuous_indicator (by simp [cl.frontier_eq]) ?_
  rw [cl.1.closure_eq]
  refine continuous_fieldNorm.comp_continuousOn ?_
  simp only [hwf, ClassicalWeights.det_submatrix_eq_leadingMinor]
  refine continuousOn_finsetProd _ fun i _ => ContinuousOn.zpow₀ ?_ _ fun x hx => .inl ?_
  · refine Continuous.continuousOn ?_
    refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
    by_cases hb : b.1 < i.1 + 1
    · simp only [Matrix.of_apply, if_pos hb]
      exact Units.continuous_coe_inv.matrix_elem a b
    · simp only [Matrix.of_apply, if_neg hb]
      exact continuous_const
  · exact norm_ne_zero_iff.1 ((ClassicalWeights.norm_leadingMinor_of_mem_iwahori ((iwahoriSubgroup₈ K N).inv_mem hx) _).trans_ne one_ne_zero)

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

theorem referenceFunction_eq_algebraMap_comp (w : Fin N → ℤ) : (ref Λ w : GL (Fin N) K → Λ) = algebraMap (Z2 p) Λ ∘ ref (Z2 p) w := by
  funext x
  simp only [ref, Function.comp_apply, Algebra.algebraMap_self_apply, apply_ite (algebraMap (Z2 p) Λ), map_zero]

theorem isCont_maximalIdeal_referenceFunction (w : Fin N → ℤ) : IsCont (IsLocalRing.maximalIdeal Λ) (ref Λ w : GL (Fin N) K → Λ) := by
  rw [referenceFunction_eq_algebraMap_comp]
  refine MeasureScalarRules.cont_map (isCont_span_p_referenceFunction w) _ ?_
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  have := PComplete.out (p := p) (A := Λ)
  have := IsAdicComplete.le_jacobson_bot (Ideal.span {(p : Λ)})
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at this
  exact this (Ideal.mem_span_singleton_self _)

theorem isUnit_referenceFunction_one (w : Fin N → ℤ) : IsUnit (ref Λ w (1 : GL (Fin N) K)) := by
  rw [ref, if_pos (iwahoriSubgroup₈ K N).one_mem, inv_one]
  exact .map _ (IsUnit.prod_univ_iff.2 fun i => ClassicalWeights.isUnit_cycPow (by rw [ClassicalWeights.det_submatrix_eq_leadingMinor, ClassicalWeights.norm_leadingMinor_of_mem_iwahori (iwahoriSubgroup₈ K N).one_mem]) _)

variable [Fact (7 ≤ p)] {G C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Site K E}
  [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A}

variable (F s S) in
theorem exists_unit_mu (w : Fin N → ℤ) : ∃ α, IsUnit (mu F s S Λ (algebraMap Λ _ ∘ ref Λ w) α) := by
  refine mu_unit (isCont_maximalIdeal_referenceFunction w) (fun x h => ?_) (isUnit_referenceFunction_one w)
  by_contra n
  exact h (if_neg fun m => n (mem_iwahori_iff₆.1 m).1)

theorem cross {b b' : ℤ} {l l' θ : E.𝔸 Λ} {c c' : Pt K → A} {w : Fin N → ℤ} (hι : IsPoint ι) (h : IsScal C F S s b ι l c (ref Λ w))
    (h' : IsScal C F S s b' ι l' c' (ref Λ w)) (o : (l * θ).IsOver) :
    ∀ᶠ y in farOn C 𝔈 S s (max b b'), c y.1 * E.val ι (l * θ) y.2 = c' y.1 * E.val ι (l' * θ) y.2 := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨v, -, ov, rfl, e⟩ := ((h.mono (le_max_left b b')).iff hι (exists_unit_mu F s S w)).1 (h'.mono (le_max_right b b'))
  filter_upwards [e, MeasureScalarRules.of_near (E.val_mul hι ov o)] with y e k
  rw [e, mul_assoc, ← k, mul_assoc v]

theorem holOn_algebraMap {H : Type} [CommGroup H] [TopologicalSpace H] [NormOneClass A] {X : Set (Chars H C)} {g : Chars H C → C} (h : HolOn X g) :
    HolOn X fun χ => algebraMap C A (g χ) := by
  intro U le af ε pos
  obtain ⟨a, ha⟩ := h U le af ε pos
  refine ⟨a.mapRange (algebraMap C A) (map_zero _), fun χ m => ?_⟩
  refine le_trans (le_of_eq ?_) (ha χ m)
  simp [Chars.poly, Finsupp.sum_mapRange_index, map_finsuppSum, ← norm_algebraMap' A, map_sub, Algebra.smul_def]

end ArtinAllFieldsProofs.OverconvergentUnitScalar
