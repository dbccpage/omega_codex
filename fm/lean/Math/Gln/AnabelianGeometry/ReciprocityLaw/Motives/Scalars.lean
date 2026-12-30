import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part03
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Semilinear

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
open Module Filter Function ProPGrothendieck ProPGrothendieck.FreeCase ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.MotivicMarkedExtensions.ProPCurves ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I

variable {p : ℕ} [Fact p.Prime] {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
  [CharZero k] [IsAlgClosed F] {r : ℕ} {C : Fin r → IntermediateField k F}

set_option maxHeartbeats 1600000 in
theorem exists_baseChange (cv : ∀ i, Cv (C i) ∅) (m : Nonempty (k →+* PadicAlgCl p)) :
    ∃ L : End ℚ_[p] (∀ i, PadicH1OfSubfield p (C i)) →+* End ℂ_[p] (CurveHomProduct p C),
      (∀ (c : ℚ_[p]) M, L (c • M) = algebraMap ℚ_[p] ℂ_[p] c • L M) ∧
      (∀ M, LinearMap.trace _ _ (L M) = algebraMap ℚ_[p] ℂ_[p] (LinearMap.trace _ _ M)) ∧
      (∀ M ∈ CorrespondenceEndomorphisms p C, L M ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C) ∧
      ∀ M i (a : F → F), (∀ v, CarriesFunctionTo a (v i).1 (M v i).1) → ∀ l, CarriesFunctionTo a (l i).1 (L M l i).1 := by
  classical
  have coords := fun i => g_dn (p := p) (cv i) completeCurveMapsFreeValues_holds m
  let u : (∀ i, PadicH1OfSubfield p (C i)) →ₗ[ℚ_[p]] CurveHomProduct p C := .pi fun i => up _ ∘ₗ .proj i
  have : ∀ i, FiniteDimensional ℚ_[p] (PadicH1OfSubfield p (C i)) := fun i =>
    let ⟨_, _, x, _, h, _⟩ := coords i
    .of_injective (LinearMap.funLeft _ _ x ∘ₗ Submodule.subtype _)
      ((injective_iff_map_eq_zero _).2 fun v o => h v (congrFun o))
  let b := finBasis ℚ_[p] (∀ i, PadicH1OfSubfield p (C i))
  have spans : Submodule.span ℂ_[p] (Set.range u) = ⊤ :=
    top_unique fun v _ => Finset.univ_sum_single v ▸ Submodule.sum_mem _ fun i _ => by
      obtain ⟨_, _, x, l, -, h⟩ := coords i
      rw [show Pi.single i (v i) = ∑ j, (v i).1 (x j) • u (Pi.single i (l j)) from
        funext fun n => (eq_or_ne n i).elim
          (by rintro rfl; exact Subtype.ext (by simpa [u, up] using (h _ (hasTopPowerWeightCofinally_of_mem_span _)).1))
          fun o => by simp [u, o]]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have independent : LinearIndependent ℂ_[p] (u ∘ b) :=
    linearIndependent_of_dual_contraction (b.linearIndependent.map' (.pi fun i => Submodule.subtype _ ∘ₗ .proj i)
      (LinearMap.ker_eq_bot.2 fun v w e => funext fun i => Subtype.ext (congrFun e i)))
      (w := u ∘ b) (fun f => .pi fun i => dn _ f ∘ₗ .proj i) fun f c i => funext fun j => contraction_smul_base_change ..
  obtain ⟨L, hL, smul, trace⟩ := exists_ringHom_end b (.mk independent (by
    rw [← Submodule.span_span_of_tower ℚ_[p], Set.range_comp, ← Submodule.map_span, b.span_eq,
      Submodule.map_top, LinearMap.coe_range, spans])) u (Basis.mk_apply _ _)
  refine ⟨L, smul, trace, fun M ⟨c, t⟩ => ?_, fun M i a h l x y hxy => ?_⟩
  · obtain ⟨B, hB⟩ := exists_end_of_correspondence (p := p) cv c
    have := (cv c.j).2.2.2.1
    have : CompactSpace (Ge (C c.j)) := compactSpace_geometricGroup₂
    have := c.N.toSubgroup.quotient_finite_of_isOpen c.N.isOpen
    have := c.N.toSubgroup.finiteIndex_of_finite_quotient
    suffices L M = B by rw [this]; exact ⟨c.i, c.j, c.a, c.N, c.f, c.h, hB⟩
    refine LinearMap.ext_on_range spans fun v => (hL M v).trans (funext fun i => ?_)
    obtain rfl | o := eq_or_ne i c.j
    · exact eq_of_eqOn_finiteIndex c.N.toSubgroup fun y o => (congrArg (· • (1 : ℂ_[p])) ((t v).2 ⟨y, o⟩)).trans
        ((finsum_smul' (Set.toFinite _) _).trans ((hB (u v)).2 ⟨y, o⟩).symm)
    · exact ((congrArg (up _) ((t v).1 i o)).trans (map_zero _)).trans ((hB _).1 i o).symm
  · let ev (x : Ge (C i)) : Dual ℂ_[p] (CurveHomProduct p C) := .proj x ∘ₗ Submodule.subtype _ ∘ₗ .proj i
    have : ev y ∘ₗ L M = ev x := LinearMap.ext_on_range spans fun v =>
      (congrArg (ev y) (hL M v)).trans (congrArg (· • (1 : ℂ_[p])) (h v x y hxy))
    exact LinearMap.congr_fun this l

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
