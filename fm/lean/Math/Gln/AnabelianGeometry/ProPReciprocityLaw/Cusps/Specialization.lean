import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.ModelCover
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Converse.Specialization

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps.Specialization
open Filter Topology IntermediateField AnabelianReciprocityLaw Forms.Rigidity AnabelianReciprocityLaw.Prym AnabelianReciprocityLaw.Degeneration AnabelianReciprocityLaw.Layers.Places Descent
open Descent.Converse hiding eq_one_of_isInertial exists_frattini eventually_smul_eq commute_of_isInertial
  eventually_exists_commute eventually_isUnramifiedAt
open scoped Pointwise

attribute [local instance] Levels.compactSpace_openSubgroup

variable {p : ℕ} {K k ι : Type} [Field K] [Field k] {l : Filter ι} {X : Extension K} (Y : PuncturedCover p X k)

theorem eq_one_of_isInertial (hP : IsProPGroup p X.Δ) {V : ValuationSubring Y.E} (hp : V.valuation p = 1)
    (hV : ∀ z, ∃ c, V.valuation z = V.valuation (algebraMap k Y.E c)) {γ : X.Δ} (h : IsInertial V (γ • ·)) :
    γ = 1 := by
  have key (y : Y.E) (hy : V.valuation (γ • y - y) = 1) : False := by
    have (m : ℕ) : V.valuation (γ ^ m • y - y - m • (γ • y - y)) < 1 := by
      induction m with
      | zero => simp
      | succ m ih =>
        convert V.valuation.map_add_lt (h.valuation_lt_one ih)
          (valuation_mul_lt_one (h _ (V.mem_of_valuation_le_one _ hy.le)) (natCast_mem V m)) using 2
        simp only [smul_sub, smul_comm γ m, pow_succ', mul_smul]
        ring
    obtain ⟨N, hN⟩ := (Y.eventually_mem_level y).exists
    obtain ⟨n, hn⟩ := (isPGroup_quotient_iff _).1 (hP (geometricPart N)) γ
    simpa [Y.mem_level.1 hN _ hn, hp, hy] using this (p ^ n)
  refine (faithfulSMul_iff (α := Y.E)).1 inferInstance γ fun y => by_contra fun ne => ?_
  obtain ⟨c, hc⟩ := hV (γ • y - y)⁻¹
  refine key (c • y) ?_
  rw [smul_comm, ← smul_sub, Algebra.smul_def, map_mul, ← hc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 ne), map_one]

theorem exists_frattini [Fact p.Prime] (hX : IsProHyperbolic p X) :
    ∃ N : OpenNormalSubgroup X.Δ, ∀ D : Subgroup X.Δ, IsClosed (D : Set X.Δ) →
    (∀ γ, ∃ d ∈ D, d⁻¹ * γ ∈ N) → ∀ γ, γ ∈ D := by
  have finite := hX.finite_hom (Multiplicative (ZMod p))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (finite.isOpen_biInter fun _ hχ => hχ {1}) (by simp)
  refine ⟨N, fun D closed h γ => closed.closure_subset (dense_of_forall_mk (fun M x => ?_) γ)⟩
  suffices D.map (QuotientGroup.mk' M.toSubgroup) = ⊤ from this.ge (Subgroup.mem_top _)
  refine frattini_nongenerating ((Subgroup.eq_top_iff' _).2 (QuotientGroup.forall_mk.2 fun γ => ?_))
  obtain ⟨d, hd, e⟩ := h γ
  rw [← mul_inv_cancel_left d γ, QuotientGroup.mk_mul]
  exact Subgroup.mul_mem_sup ⟨d, hd, rfl⟩ <| Forms.Moduli.Burnside.mem_frattini (hX.isProPGroup M) fun χ =>
    Set.mem_iInter₂.1 (hN e) (χ.comp (QuotientGroup.mk' _)) ((isLocallyConstant_mk M).comp χ)

theorem eventually_smul_eq [Fact p.Prime] (hX : IsProHyperbolic p X) [IsAlgClosed k] [CharZero k]
    {V : ι → ValuationSubring Y.E} (h : IsGeneric k l V) :
    ∀ᶠ i in l, ∀ γ : X.Δ, γ • V i = V i := by
  obtain ⟨N, hN⟩ := exists_frattini hX
  let j := (Y.level N.toSubgroup).val
  filter_upwards [eventually_all.2 fun q : X.Δ ⧸ N.toSubgroup => (h.comap j).eventually_le
    (h.comap ((MulSemiringAction.toAlgHom k Y.E q.out).comp j)) (by simp)] with i hi
  refine hN _ (Line.isClosed_stabilizer Y.isOpen (V i)) fun γ => ?_
  obtain ⟨n, hn⟩ := Line.exists_mapsTo (Γ := N.toSubgroup) (V := V i)
    (V' := (V i).comap (MulSemiringAction.toRingHom X.Δ Y.E (γ : X.Δ ⧸ N.toSubgroup).out))
    (fun y => (Y.isOpen y).preimage continuous_subtype_val) fun y hy => @hi γ ⟨y, hy⟩
  exact ⟨(γ : X.Δ ⧸ N.toSubgroup).out * n, Line.smul_eq_of_mapsTo Y.isOpen fun y hy => by
    rw [mul_smul]; exact hn y hy, QuotientGroup.eq.1 (by simp)⟩

theorem commute_of_isInertial {M : PuncturedModel p X K} {E : Type} [Field E] [MulSemiringAction X.Δ E]
    [Algebra E M.C.Ω] (h : M.IsCover E) {W : ValuationSubring M.C.Ω}
    (inert : ∀ γ : X.Δ, γ • W.comap (algebraMap E M.C.Ω) = W.comap (algebraMap E M.C.Ω))
    (unramified : ∀ γ : X.Δ, IsInertial (W.comap (algebraMap E M.C.Ω)) (γ • ·) → γ = 1)
    {s : Gal(M.C.Ω/M.C.F)} (hs : IsInertial W s) (γ : X.Δ) : MulAut.conjNormal (M.f s) γ = γ := by
  obtain ⟨ε, hε⟩ : ∃ ε : E → E, ∀ y, algebraMap E _ (ε y) = s (algebraMap E _ y) :=
    h.exists_restrict.elim fun ρ hρ => ⟨ρ s, hρ s⟩
  have inertial : IsInertial (W.comap (algebraMap E M.C.Ω)) ε := fun y hy => by
    simpa [valuation_comap_lt_one_iff, hε] using hs _ hy
  generalize W.comap (algebraMap E M.C.Ω) = V at inert unramified inertial
  refine inv_mul_eq_one.1 (unramified _ fun y hy => ?_)
  have := (Line.smul_valuation_lt_one (MulAut.conjNormal (M.f s) γ)⁻¹).2
    (inertial _ ((smul_valuationSubring_eq_iff.1 (inert γ) y).1 hy))
  rw [inert, h.apply_smul hε, smul_sub, inv_smul_smul, ← mul_smul] at this
  simpa only [sub_sub_sub_cancel_left] using V.valuation.map_sub_lt (inertial y hy) this

theorem eventually_exists_commute [CharZero K] [Fact p.Prime] (M : PuncturedModel p X K)
    (hX : IsProHyperbolic p X) {O : ι → ValuationSubring (AlgebraicClosure K)} (hO : ∀ c, ∀ᶠ i in l, c ∈ O i) :
    ∀ᶠ i in l, ∀ σ : GaloisGroup K, IsInertial (O i) σ → ∃ e, X.proj e = σ ∧ ∀ x ∈ X.Δ, e * x * e⁻¹ = x := by
  let θ : AlgebraicClosure K →ₐ[K] M.C.Ω := ⟨M.θ, M.θ_algebraMap⟩
  obtain ⟨Y, _, cover, const⟩ := M.exists_cover hX θ
  let _ := θ.toAlgebra
  have := IsScalarTower.of_algHom θ
  have hΩ := Models.trdeg_eq_one M.C
  obtain ⟨t, ht⟩ : Algebra.Transcendental K M.C.Ω := trdeg_ne_zero_iff.1 (hΩ ▸ one_ne_zero)
  have algebraic := (trdeg_eq_one_iff_isAlgebraic ht).1 hΩ
  rw [← trdeg_add_eq K (AlgebraicClosure K), trdeg_eq_zero, zero_add] at hΩ
  obtain ⟨W, generic, values, lift⟩ := exists_gauss hΩ (ht.extendScalars _) hO
  have below := generic.comap ⟨algebraMap Y.E M.C.Ω, const⟩
  obtain ⟨S, hS⟩ := M.C.fg
  filter_upwards [eventually_smul_eq Y hX below, eventually_valuation_eq_one below.mem (NeZero.ne (p : Y.E)),
    S.eventually_all.2 fun z _ => eventually_apply_eq generic.mem (algebraic.isAlgebraic z)]
    with i inert tame fixed σ hσ
  obtain ⟨τ, inertial, var, above⟩ := lift i σ.toRingEquiv hσ
  have fixes (T : Set M.C.Ω) (h : ∀ z ∈ T, τ z = z) : ∀ z ∈ adjoin K T, τ z = z :=
    (forall_mem_adjoin_smul_eq_self_iff K (AlgEquiv.ofRingEquiv (R := K) (f := τ) fun c => by
      simpa [← IsScalarTower.algebraMap_apply] using above (algebraMap K _ c))).2 h
  let s : Gal(M.C.Ω/M.C.F) := .ofRingEquiv (f := τ) fun a =>
    fixes S (fun z hz => fixed z hz ⟨τ, fun b => fixes {t} (by simpa) b b.2⟩ inertial) a (hS.ge a.2)
  refine ⟨M.f s, AlgEquiv.ext fun c => M.θ.injective ((M.proj_apply s c).trans (above c)), fun x hx =>
    congrArg Subtype.val (commute_of_isInertial cover inert
      (fun γ => eq_one_of_isInertial Y hX.isProPGroup tame fun y => ?_) (s := s) inertial ⟨x, hx⟩)⟩
  obtain ⟨c, hc⟩ := values i (algebraMap Y.E _ y)
  exact ⟨c, (Universal.isEquiv_comap _ (W i) (algebraMap Y.E _) (ValuationSubring.valuation_le_one_iff _)).eq_iff.2
    (hc.trans (congrArg _ (const c).symm))⟩

open NumberField in
theorem eventually_isUnramifiedAt [NumberField K] [Fact p.Prime] (M : PuncturedModel p X K)
    (hX : IsProHyperbolic p X) : ∀ᶠ v in cofinite, IsUnramifiedAt X v := by
  choose O inertial mem using fun i : {i : AnabelianReciprocityLaw.Place K × X.E // IsInertia i.1 (X.proj i.2)} =>
    exists_isInertial_of_isInertia i.2
  have := IsLocalization.isAlgebraic K (nonZeroDivisors (𝓞 K))
  have := eventually_exists_commute (l := cofinite.comap (·.1.1)) (O := O) M hX fun c => by
    obtain ⟨a, a0, ha⟩ := ((Algebra.IsAlgebraic.trans (𝓞 K) K _).isAlgebraic c).exists_integral_multiple
    exact ((Ideal.finite_factors (I := Ideal.span {a}) (by simpa using a0)).eventually_cofinite_notMem.comap _).mono
      fun i hi => mem i a (by simpa using hi) c (Algebra.smul_def a c ▸ isIntegral_trans (R := ℤ) _ ha)
  filter_upwards [eventually_comap.1 this] with v hv e he
  obtain ⟨c, above, hc⟩ := hv ⟨(v, e), he⟩ rfl _ (inertial _)
  refine ⟨e * c⁻¹, show X.proj _ = 1 by simp [above], fun x hx => ?_⟩
  conv_rhs => rw [← hc x hx]
  group

end MainClauses.AnabelianReciprocity.ProP.Cusps.Specialization
