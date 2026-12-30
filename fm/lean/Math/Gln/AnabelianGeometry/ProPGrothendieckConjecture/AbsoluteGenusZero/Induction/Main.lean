import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Induction.InducedRepresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LargerConstantsAction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.OuterActionHomomorphism

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero.N TensorProduct
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem in_nu {p : ℕ} [Fact p.Prime] {K K' Ω : Type} [Field K] [Field K'] [Field Ω] [Algebra K Ω] [Algebra K' Ω] {L : IntermediateField K Ω} {L' : IntermediateField K' Ω}
    (h : ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K' V → IsPlaceTrivialOnConstants K V) (r : Ge L' →* Ge L) (hc : Continuous r) (hr : ∀ s x, (r s).1 x = s.1 x) {l} (m : l ∈ PadicH1OfSubfield p L) : l ∘ r ∈ PadicH1OfSubfield p L' := by
  obtain ⟨q1, q2, q3⟩ := h1_mem.1 m
  refine h1_mem.2 ⟨q1.comp hc, fun x y => (congrArg l (r.map_mul x y)).trans (q2 _ _), fun u o => q3 _ (Subgroup.mem_sInf.2 fun U ⟨h1, h2, ⟨e, h3⟩, h4⟩ =>
    Subgroup.mem_sInf.1 o (U.comap r) ⟨h1.comap r, h2.preimage hc, ?_, fun V a _ s b => h4 V (h V a) id _ fun x y => hr s x ▸ b x y⟩)⟩
  obtain ⟨i, -, k⟩ := (Nat.dvd_prime_pow Fact.out).1 (h3 ▸ U.relIndex_dvd_index_of_normal r.range)
  exact ⟨i, (U.index_comap r).trans k⟩
theorem finiteDimensional_hq_and_exists_baseChange_equiv {p : ℕ} [Fact p.Prime] {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] [IsAlgClosed F] {C : IntermediateField Ω F} (ι : Ω →+* PadicAlgCl p) (cv : Cv C ∅) :
    FiniteDimensional ℚ_[p] (PadicH1OfSubfield p C) ∧ ∃ J : ℂ_[p] ⊗[ℚ_[p]] PadicH1OfSubfield p C ≃ₗ[ℂ_[p]] CompleteCurveHomSpan p C, ∀ t, (J t).1 = functionsBaseChange ℂ_[p] (PadicH1OfSubfield p C).subtype t := by
  classical
  have := ι.charZero
  obtain ⟨n, x, -, b, c⟩ := completeCurveMapsFreeValues_holds p Ω F C ⟨ι⟩ cv
  have : FiniteDimensional ℚ_[p] (PadicH1OfSubfield p C) := .of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] x ∘ₗ (PadicH1OfSubfield p C).subtype) b.1
  choose m h using fun i => b.2 (Pi.single i 1)
  replace h : ∀ i j, (m i).1 (x j) = (Pi.single i 1 : _ → ℚ_[p]) j := fun i => congrFun (h i)
  exact ⟨this, exists_linearEquiv_span_padicComplexHoms _ fun l o => ⟨∑ i, l (x i) ⊗ₜ m i, c.injOn (tensor_to_functions_mem_padicComplexHoms (functionsBaseChange_tmul _) (·.2) _) o (funext fun j => by
    rw [← LinearMap.toAddMonoidHom_coe, map_sum]
    simp [functionsBaseChange_tmul, h, Pi.single_apply, -Fintype.sum_sum_type])⟩⟩
theorem in_fld {p : ℕ} [Fact p.Prime] {k Ω F V : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] [IsAlgClosed Ω] [Field F] [Algebra k F] [IsAlgClosed F] [Algebra Ω F] [AddCommGroup V] [Module ℚ_[p] V]
    (ι : Ω →+* PadicAlgCl p) (θ : Ω →ₐ[k] F) (hθ : ∀ y, algebraMap Ω F y = θ y) {M : IntermediateField k F} (cm : Cv M ∅) (T' : PadicH1OfSubfield p M →ₗ[ℚ_[p]] V) (su : Function.Surjective T') :
    ∃ (t : Finset F) (S : CompleteCurveHomSpan p (adjoin Ω (t : Set F)) →ₗ[ℂ_[p]] ℂ_[p] ⊗[ℚ_[p]] V), Cv (adjoin Ω (t : Set F)) ∅ ∧ Function.Surjective S ∧ ∀ g : Ω ≃ₐ[k] Ω, ∃ (s : F ≃ₐ[M] F) (α : ConstantPreservingAutomorphisms Ω F), α.1.2 = g.toRingEquiv ∧
      (∀ z ∈ (t : Set F), α.1.1 z = z) ∧ (∀ y, θ (g y) = s (θ y)) ∧ ∀ A : End ℚ_[p] V, (∀ l l' : PadicH1OfSubfield p M, (∀ u v : Ge M, v.1 = s⁻¹ * u.1 * s⁻¹⁻¹ → l'.1 u = l.1 v) → T' l' = A (T' l)) →
        ∀ l l', CarriesFunctionTo α.1.1 l.1 l'.1 → S l' = A.baseChange ℂ_[p] (S l) := by
  obtain ⟨⟨t, ht⟩, hd, hb, ha, -⟩ := cm
  have : IsScalarTower k Ω F := IsScalarTower.of_algebraMap_eq fun a => ((hθ _).trans (θ.commutes a)).symm
  have := (ι.comp (algebraMap k Ω)).charZero
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 (hd ▸ one_ne_zero : Algebra.trdeg k M ≠ 0)).transcendental
  have cv : Cv (adjoin Ω (t : Set F)) ∅ := isCurve_adjoin_of_trdeg_eq_one (by rw [← hd, trdeg_eq_of_isAlgebraic_intermediate, ← trdeg_add_eq k Ω (A := F), trdeg_eq_zero (R := k) (A := Ω), zero_add]) t.finite_toSet (SurfaceActionWeightCriterion.mem_adjoin_baseChange_of_mem ht x.1 x.2)
    fun ⟨y, e⟩ => hx (isAlgebraic_iff.2 (e ▸ (Algebra.IsAlgebraic.isAlgebraic y).algebraMap))
  have := cv.2.2.2.1
  obtain ⟨r₁, r₂, c₁, c₂, e₁, e₂⟩ := geometric_group_eq_of_algebraic_constants (k' := Ω) ht
  obtain ⟨_, J, hJ⟩ := finiteDimensional_hq_and_exists_baseChange_equiv ι cv
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : PadicH1OfSubfield p (adjoin Ω (t : Set F)) →ₗ[ℚ_[p]] PadicH1OfSubfield p M, ∀ l, (Λ l).1 = l.1 ∘ r₂ :=
    ⟨(LinearMap.funLeft ℚ_[p] ℚ_[p] r₂).restrict fun l => in_nu (fun V => (NodalFibres.pl_base_change_iff V).2) r₂ c₂ e₂, fun _ => rfl⟩
  have sΛ : Function.Surjective Λ := fun l => ⟨⟨_, in_nu (fun V => (NodalFibres.pl_base_change_iff V).1) r₁ c₁ e₁ l.2⟩, Subtype.ext ((hΛ _).trans (funext fun u => congrArg l.1 (Subtype.ext (AlgEquiv.ext fun z => (e₁ _ z).trans (e₂ u z)))))⟩
  obtain ⟨R, r1, r2, -⟩ := MarkedLine.exists_surjective_restriction_to_constants θ M hb
  refine ⟨t, (T' ∘ₗ Λ).baseChange ℂ_[p] ∘ₗ J.symm.toLinearMap, cv, (LinearMap.lTensor_surjective ℂ_[p] (g := T' ∘ₗ Λ) (su.comp sΛ)).comp J.symm.surjective, r2.forall.2 fun s => ?_⟩
  have st : ∀ z ∈ (t : Set F), s z = z := fun z m => s.commutes ⟨z, ht ▸ subset_adjoin _ _ m⟩
  let α : ConstantPreservingAutomorphisms Ω F := ⟨(s.toRingEquiv, (R s).toRingEquiv), fun y => by rw [hθ, hθ]; exact (r1 s y).symm⟩
  have ka : ∀ z ∈ adjoin Ω (t : Set F), α.1.1 z ∈ adjoin Ω (t : Set F) := fun z => in_adj α fun z m => (st z m).symm ▸ m
  refine ⟨s, α, rfl, st, r1 s, fun A ev l l' mv => ?_⟩
  obtain ⟨r, τ, t1, t2, t3, t4⟩ := in_mv (p := p) cv cv α ka
  obtain ⟨y, rfl⟩ := J.surjective l
  obtain ⟨B, hB⟩ : ∃ B : End ℚ_[p] (PadicH1OfSubfield p (adjoin Ω (t : Set F))), ∀ m, (B m).1 = m.1 ∘ r := ⟨(LinearMap.funLeft ℚ_[p] ℚ_[p] r).restrict t3, fun _ => rfl⟩
  have w : (T' ∘ₗ Λ) ∘ₗ B = A ∘ₗ T' ∘ₗ Λ := LinearMap.ext fun m => ev (Λ m) (Λ (B m)) fun v v' e => by
    rw [hΛ, hΛ, hB]
    exact congrArg m.1 (Subtype.ext (AlgEquiv.ext fun z => s.injective ((t2 _ z).trans (by rw [e₂, e₂, e]; exact (s.apply_symm_apply _).symm))))
  rw [show l' = J (B.baseChange ℂ_[p] y) from Subtype.ext (by rw [transport_unique ka mv (t4 _), t1, hJ, hJ, functionsBaseChange_baseChange_comp _ (D := r) hB])]
  have := DFunLike.congr_fun (congrArg (LinearMap.baseChange ℂ_[p]) w) y
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp _ A] at this
  exact (congrArg _ (J.symm_apply_apply _)).trans (this.trans (congrArg (fun z => A.baseChange ℂ_[p] ((T' ∘ₗ Λ).baseChange ℂ_[p] z)) (J.symm_apply_apply y).symm))
theorem in_holds : InductionOverConjugateCurves := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X _ aa O ψ Γ H η a b c d h0
  obtain ⟨o, N, _, c, A, ρ, T, Q, rfl, -, h, qt, -⟩ := exists_intertwining_retraction X O ψ Γ H η a b c d h0
  obtain ⟨U, k, F, _, iA, _, M, θ, T', fd, cm, su, ev⟩ := (aa N).1
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : IsAlgClosure k Ω := ⟨‹_›, inferInstance⟩
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 (Γ.isClosed_of_isOpen o).isCompact
  obtain ⟨ι, -⟩ := exists_embedding_padicAlgCl_finite_subextension p K Ω
  let iB : Algebra Ω F := θ.toRingHom.toAlgebra
  obtain ⟨t, S, cv, sS, hS⟩ := @in_fld p _ k Ω F _ _ _ _ _ _ _ iA _ iB _ _ ι θ (fun _ => rfl) M cm T' su
  have pc : Continuous fun e : Γ => X.π e := X.π.continuous.comp continuous_subtype_val
  refine ⟨F, _, iB, ‹_›, in_ind ((MulSemiringAction.toRingAut _ Ω).comp (X.π.toMonoidHom.comp Γ.subtype)) η (fun y => (pc.tendsto' 1 1 (map_one X.π)).eventually (eventually_algEquiv_apply_eq₂ 1 y))
    ((U.toSubgroup ⊓ k.fixingSubgroup.comap X.π.toMonoidHom).subgroupOf Γ) ((U.isOpen.inter (k.fixingSubgroup_isOpen.preimage X.π.continuous)).preimage continuous_subtype_val) t.finite_toSet cv
    (Q ∘ₗ S) (fun z => h0 (eq_bot_iff.2 fun l m => ?_)) fun u => ?_⟩
  · obtain ⟨y, e⟩ := sS (T ⟨l, m⟩)
    exact congrArg Subtype.val ((DFunLike.congr_fun qt _).symm.trans ((congrArg Q e.symm).trans (DFunLike.congr_fun z y)))
  obtain ⟨s, α, i, j, hs, w⟩ := hS (k.fixingSubgroupEquiv ⟨_, u.2.2⟩)
  replace hs : ∀ y, θ (X.π u y) = s (θ y) := hs
  refine ⟨α, i, j, fun l l' mv => (congrArg Q (w (A u.1⁻¹) (fun l l' e => Subtype.ext ((ev s⁻¹ (X.π u.1⁻¹.1) _ (fun y => s.eq_symm_apply.2 (by rw [← hs]; simp))
    ⟨_, (inv_mem u.2).1, rfl, (h u.1⁻¹).1⟩ l l' e).trans ((h _).2.1 _).symm)) l l' mv)).trans ?_⟩
  rw [← (h _).2.2.1, inv_inv]
  exact DFunLike.congr_fun (h u.1).2.2.2 _
end ProPGrothendieck.AbsoluteGenusZero
