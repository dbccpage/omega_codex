import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.PolarDivisorSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.FiniteOrderValues

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Module Submodule Topology
open scoped Classical
set_option maxHeartbeats 800000 in
theorem jl_of_pe (pe : RisingFamiliesPersist) : PolarDivisorsLayerProperty := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 Y m _ _ _ M n pM tv _ U le op O h
  obtain ⟨⟨_, pP⟩, -⟩ := (pe p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 M).2 n pM
  have lay := fun U l o => sup_eq_iff_not_mem_polar_divisors (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) p Q g a b G₀ h1 h2 h3 h4 h5 U (M U) o (pM.1.2 U l o).1.1 (pP.1.2 U l o).1.1 (tv U l o).2
  obtain ⟨v, W, W', u⟩ := lay U le op
  obtain ⟨v', T, T', t⟩ := lay O (h.2.1.trans le) h.1
  have r1 := (pM.1.2 U le op).2 O h
  have r2 := (pP.1.2 U le op).2 O h
  have ne := not_mem_finiteOrderCharacters_of_ker_principal p Q g a b G₀ h1 h2 h3 h4 h5 U op
  have o : IsOpen (O.subgroupOf U : Set U) := h.1.preimage continuous_subtype_val
  have := v.1
  have := v'.1
  have i0 : (O.subgroupOf U).index ≠ 0 := have := Subgroup.quotient_finite_of_isOpen _ o; Subgroup.index_ne_zero_of_finite
  have : (Subgroup.inclusion h.2.1).range.FiniteIndex := ⟨by rwa [Subgroup.inclusion_range]⟩
  have cj : Continuous (Subgroup.inclusion h.2.1) := continuous_subtype_val.subtype_mk _
  let j : ContinuousCharacterPoint p U → ContinuousCharacterPoint p O := fun Ψ => ⟨Ψ.1.comp (Subgroup.inclusion h.2.1), Ψ.2.comp cj⟩
  have j1 : ∀ (Φ : ContinuousCharacterPoint p U) f, RingHom.ker (vl Φ) = Ideal.span {f} → (j Φ).1 ≠ 1 := fun Φ f e k => ne Φ f e (mem_ch_of_isOpen_le_ker o fun y m => (DFunLike.congr_fun k ⟨y, m⟩ :))
  choose ρ hρ using fun f : Br p O => show ∃ f' : Br p U, ∀ Ψ, vl Ψ f' = vl (j Ψ) f from let ⟨φ, m, k⟩ := exists_boundedFunction_eq_value f
    ⟨bq ((boundedRingNoetherianFactorial_holds p U v).2.2.2.2.2 O _ (·.comp (Subgroup.inclusion h.2.1)) 1 (.const 1) cj (fun _ _ => (mul_one _).symm) φ m), fun Ψ => k (j Ψ)⟩
  obtain ⟨Γ, g0, g1, g2⟩ := exists_point_ker_vl_eq_bot v
  have bl : ∀ ψ, TwistedCoboundaries ψ ≤ M O ψ := fun χ => (pM.1.2 O (h.2.1.trans le) h.1).1.1 ▸ le_sup_left
  have up1 : ∀ {N : Fa p U} {ζ : Pt p U} {c}, ζ.comp (Subgroup.inclusion h.2.1) = 1 → c ∈ N (Γ.1 * ζ) → c ∘ Subgroup.inclusion h.2.1 ∈ up h.2.1 N Γ.1 := fun e m => mem_iSup_of_mem _ (mem_iSup_of_mem e ⟨_, m, rfl⟩)
  refine ⟨fun S s => ?_, fun S s => ?_⟩
  · obtain ⟨f, -, -, rfl, -⟩ := exists_generic_point_of_divisor v' s.1
    refine Th_iff_exists_ne_zero_function.2 ⟨ρ f, Br_ne_zero_iff_exists_value_ne_zero.2 ⟨Γ, fun z => ((t (j Γ)).2 (j1 Γ _ g0)).1.1 (fun c m => ?_) _ s ⟨_, (hρ f Γ).symm.trans z, rfl⟩⟩, fun Ψ z m => z ((hρ f Ψ).trans (Subtype.val_injective.mem_set_image (a := j Ψ) |>.1 m :))⟩
    have cm : ∀ y z : U, y * z * y⁻¹ * z⁻¹ ∈ O.subgroupOf U := fun y z => h.2.2 (Subgroup.commutator_mem_commutator y.2 z.2)
    have : (O.subgroupOf U).Normal := ⟨fun y m q => by simpa using mul_mem (cm q y) m⟩
    let : CommGroup (U ⧸ O.subgroupOf U) := ⟨QuotientGroup.mk_surjective.forall₂.2 fun y z => commutatorElement_eq_one_iff_mul_comm.1 ((QuotientGroup.eq_one_iff _).2 (cm y z))⟩
    have := Nat.finite_of_card_ne_zero i0
    let ψ (i : U ⧸ O.subgroupOf U →* ℂ_[p]ˣ) : U →* ℂ_[p] := ((Units.coeHom _).comp i).comp (QuotientGroup.mk' _)
    have kψ : ∀ i, O.subgroupOf U ≤ (ψ i).ker := fun i y m => by simp [ψ, (QuotientGroup.eq_one_iff y).2 m]
    obtain ⟨_, or⟩ := sum_characters_orthogonality (p := p) (A := U ⧸ O.subgroupOf U)
    obtain ⟨d, k, r, w⟩ := sh_holds U ℂ_[p] (O.subgroupOf U) _ Γ.1 ψ (.mk0 _ (Nat.cast_ne_zero.2 i0)) o Γ.2 rfl i0 kψ
      (fun y => ⟨fun m => (or y).1 ((QuotientGroup.eq_one_iff y).2 m), fun m => (or y).2 (mt (QuotientGroup.eq_one_iff y).1 m)⟩) (fun y => c ⟨y, y.2⟩)
      (mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun y z => (mem_Zc_iff_continuous_cocycle.1 m).2 ⟨y, y.2⟩ ⟨z, z.2⟩⟩)
    rw [show c = ∑ i, d i ∘ Subgroup.inclusion h.2.1 + r • fun y => (j Γ).1 y - 1 from funext fun y => (w ⟨⟨y, h.2.1 y.2⟩, y.2⟩).trans (by rw [Pi.add_apply, Finset.sum_apply]; rfl)]
    refine add_mem (sum_mem fun i _ => ?_) (mem_sup_left (bl _ (smul_mem _ _ (subset_span rfl))))
    have z := mem_ch_of_isOpen_le_ker o (kψ i)
    have e : (ψ i).comp (Subgroup.inclusion h.2.1) = 1 := MonoidHom.ext fun y => kψ i y.2
    have gn : ∀ R, HoldsOffThinSet R → R (Γ.1 * ψ i) := fun R q => g2 _ (th_comp_of_twisted_pullback v (ω := (· * ψ i)) z continuous_id (fun _ _ => rfl)
      (fun χ c => ⟨χ * ψ i⁻¹, c.mul (mem_ch_of_isOpen_le_ker o (kψ _)).continuous, MonoidHom.ext fun y => by simp [ψ]⟩) q)
    obtain ⟨x, x1, x', x2, q⟩ := Submodule.mem_sup.1 (((u ⟨Γ.1 * ψ i, Γ.2.mul z.continuous⟩).2 fun q => j1 Γ _ g0 (MonoidHom.ext fun y => show Γ.1 (Subgroup.inclusion h.2.1 y) = 1 by
      simpa [show ψ i (Subgroup.inclusion h.2.1 y) = 1 from kψ i y.2] using DFunLike.congr_fun q (Subgroup.inclusion h.2.1 y))).1.2 (fun S s => gn _ s.1.2.2.1) (k i))
    rw [← q]
    exact add_mem_sup (g2 _ r1 (up1 e x1)) (g2 _ r2 (up1 e x2))
  obtain ⟨f, Φ, e, -, -, k, l⟩ := exists_generic_point_of_divisor v s.1
  by_contra! nn
  obtain ⟨t1, t2⟩ := ((t (j Φ)).2 (j1 Φ _ e)).2 (((t (j Φ)).2 (j1 Φ _ e)).1.2 fun S' s' m => by
    obtain ⟨ψ, m1, m2⟩ := nn S' s'
    obtain ⟨f', -, -, rfl, -⟩ := exists_generic_point_of_divisor v' s'.1
    have c : Continuous ψ := s.1.1.elim fun _ a => (a.2.le m1).1
    exact k (ρ f') ⟨ψ, c⟩ m1 (fun z => m2 ⟨j ⟨ψ, c⟩, (hρ _ _).symm.trans z, rfl⟩) ((hρ _ _).trans (Subtype.val_injective.mem_set_image.1 m :)))
  have cl : ∀ (N : Fa p U) (N' : Fa p O) W T, (∀ Ψ : ContinuousCharacterPoint p U, N Ψ.1 = vs (vl Ψ) W ∧ N Ψ.1 ≤ ContinuousTwistedCocycles Ψ.1) → (∀ Ψ : ContinuousCharacterPoint p O, N' Ψ.1 = vs (vl Ψ) T ∧ N' Ψ.1 ≤ ContinuousTwistedCocycles Ψ.1) → up h.2.1 N Γ.1 ≤ N' (j Γ).1 →
      finrank ℂ_[p] (N' (j Γ).1) ≤ finrank ℂ_[p] (N' (j Φ).1) → ∀ c ∈ N Φ.1, c ∘ Subgroup.inclusion h.2.1 ∈ N' (j Φ).1 := fun N N' W T w y r q c m => by
    have := (t (j Φ)).1.2.2.2
    have := (t (j Γ)).1.2.2.2
    have a : ∀ Ψ, ∀ s ∈ T, vl Ψ ∘ ρ ∘ s ∈ N' (j Ψ).1 := fun Ψ s m => (funext fun y => hρ (s y) Ψ : vl Ψ ∘ ρ ∘ s = vl (j Ψ) ∘ s) ▸ (y _).1.ge (comp_mem_valueSpan _ m)
    have : Module.Finite ℂ_[p] (span ℂ_[p] ((vl Φ ∘ ·) '' ((ρ ∘ ·) '' (T : Set (O → Br p O)) ∪ (· ∘ Subgroup.inclusion h.2.1) '' (W : Set (U → Br p U))))) := finiteDimensional_of_le (S₂ := ContinuousTwistedCocycles (j Φ).1) (span_le.2 (by
      rintro _ ⟨_, ⟨s, m, rfl⟩ | ⟨s, m, rfl⟩, rfl⟩
      · exact (y _).2 (a Φ s m)
      have := mem_Zc_iff_continuous_cocycle.1 ((w Φ).2 ((w Φ).1.ge (comp_mem_valueSpan _ m)))
      exact mem_Zc_iff_continuous_cocycle.2 ⟨this.1.comp cj, fun y z => this.2 (Subgroup.inclusion h.2.1 y) (Subgroup.inclusion h.2.1 z)⟩))
    obtain ⟨d, d0, z⟩ := exists_finrank_span_le_near_point (vl Φ) ((ρ ∘ ·) '' (T : Set (O → Br p O)) ∪ (· ∘ Subgroup.inclusion h.2.1) '' (W : Set (U → Br p U)))
    rw [eq_of_le_of_finrank_le ((y (j Φ)).1.trans_le (span_mono ?_)) ((z _ (g1 d (Br_ne_zero_iff_exists_value_ne_zero.2 ⟨Φ, d0⟩)) _ (finiteDimensional_of_le (y (j Γ)).2) ?_).trans q)]
    · refine (mem_comap (f := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subgroup.inclusion h.2.1))).1 (span_le.2 ?_ ((w Φ).1.le m))
      rintro _ ⟨s, m, rfl⟩
      exact subset_span ⟨_, .inr ⟨s, m, rfl⟩, rfl⟩
    · rintro _ ⟨s, m, rfl⟩
      exact ⟨_, .inl ⟨s, m, rfl⟩, funext fun y => hρ (s y) Φ⟩
    rintro _ (⟨s, m, rfl⟩ | ⟨s, m, rfl⟩)
    exacts [a Γ s m, r (up1 (ζ := 1) rfl (c := vl Γ ∘ s) ((mul_one Γ.1).symm ▸ (w Γ).1.ge (comp_mem_valueSpan _ m)))]
  have bu : TwistedCoboundaries Φ.1 ≤ M U Φ.1 ⊓ pp (M U) Φ.1 := le_inf ((pM.1.2 U le op).1.1 ▸ le_sup_left) le_sup_left
  refine l _ s.2 (le_antisymm (fun c m => ?_) bu)
  obtain ⟨r, q⟩ := mem_span_singleton.1 (t1.le ⟨cl _ _ W T (fun Ψ => ⟨(u Ψ).1.1, le_sup_left.trans (u Ψ).1.2.2.1⟩) (fun Ψ => ⟨(t Ψ).1.1, le_sup_left.trans (t Ψ).1.2.2.1⟩) (g2 _ r1) (t2 _).1 c m.1,
    cl _ _ W' T' (fun Ψ => ⟨(u Ψ).1.2.1, le_sup_right.trans (u Ψ).1.2.2.1⟩) (fun Ψ => ⟨(t Ψ).1.2.1, le_sup_right.trans (t Ψ).1.2.2.1⟩) (g2 _ r2) (t2 _).2 c m.2⟩)
  have y : (r • fun y => Φ.1 y - 1) ∈ TwistedCoboundaries Φ.1 := smul_mem _ _ (subset_span rfl)
  simpa using add_mem (mem_coboundaries_of_comp_eq_zero_of_finiteIndex (Subgroup.inclusion h.2.1) _ ((u Φ).1.2.2.1 (mem_sup_left (sub_mem m.1 (bu y).1))) (sub_eq_zero.2 q.symm)) y
theorem jl_of_bf_un_ul_pe_sw_yk_yi (h : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) : PolarDivisorsLayerProperty := jl_of_pe h.2.2.2.1
end ProPGrothendieck.VirtuallySolubleAction
