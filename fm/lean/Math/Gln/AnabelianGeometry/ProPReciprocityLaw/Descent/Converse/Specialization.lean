import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Burnside
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SpecialiseGauss
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Converse.BertiniNoether
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Genus
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.ModelCover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent.Converse
open Filter Topology IntermediateField AnabelianReciprocityLaw Forms.Rigidity AnabelianReciprocityLaw.Prym AnabelianReciprocityLaw.Degeneration AnabelianReciprocityLaw.Layers.Places
open scoped Pointwise

attribute [local instance] Levels.compactSpace_openSubgroup

variable {p g : ℕ} {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {l : Filter ι}

def IsInertial (W : ValuationSubring Ω) (τ : Ω → Ω) : Prop := ∀ z ∈ W, W.valuation (τ z - z) < 1

theorem IsInertial.valuation_lt_one {W : ValuationSubring Ω} {τ : Ω → Ω} (h : IsInertial W τ) {z : Ω}
    (hz : W.valuation z < 1) : W.valuation (τ z) < 1 := by
  simpa using W.valuation.map_add_lt (h z (W.mem_of_valuation_le_one z hz.le)) hz

theorem exists_isInertial (B : IntermediateField k Ω) [Normal B Ω] (W : ValuationSubring Ω) (τ : Ω ≃+* Ω)
    (h : ∀ z ∈ B, z ∈ W → W.valuation (τ z - z) < 1) : ∃ τ' : Ω ≃+* Ω, IsInertial W τ' ∧ ∀ z ∈ B, τ' z = τ z := by
  let W' := W.comap τ.toRingHom
  have same (z : B) : z.1 ∈ W ↔ τ z ∈ W := by
    refine ⟨fun hz => by simpa using add_mem (W.mem_of_valuation_le_one _ (h z z.2 hz).le) hz,
      not_imp_not.1 fun hz => ?_⟩
    have lt : W.valuation z.1⁻¹ < 1 := (valuation_lt_one_iff _ _).2 (.inr (by simpa))
    have := W.valuation.map_add_lt (h _ (inv_mem z.2) (W.mem_of_valuation_le_one _ lt.le)) lt
    rw [sub_add_cancel, valuation_lt_one_iff] at this
    simpa [show z ≠ 0 by rintro rfl; exact hz W.zero_mem] using this
  let j : W' →+* W := (τ.toRingHom.comp W'.subtype).codRestrict W fun z => z.2
  have : IsLocalHom j := .of_surjective j fun z => ⟨⟨τ.symm z, by simp [W']⟩, Subtype.ext (τ.apply_symm_apply z)⟩
  have congr (a b : W) : IsLocalRing.residue W a = IsLocalRing.residue W b ↔ W.valuation (a - b) < 1 :=
    Ideal.Quotient.eq.trans (W.valuation_lt_one_iff _)
  obtain ⟨s, _, hs⟩ := SectionsAndComplements.FunctionField₂.exists_conj_residue (F := B) (w := W) (w' := W') same (IsLocalRing.residue W)
    ((IsLocalRing.residue W).comp j) fun z hz => ((congr _ _).2 (h z z.2 hz)).symm
  exact ⟨s.toRingEquiv.trans τ, fun z hz => (congr _ _).1 (hs ⟨z, hz⟩), fun z hz => congrArg τ (s.commutes ⟨z, hz⟩)⟩

theorem eventually_apply_eq {W : ι → ValuationSubring Ω} (h : ∀ z, ∀ᶠ i in l, z ∈ W i) {z : Ω}
    (hz : IsAlgebraic k z) : ∀ᶠ i in l, ∀ τ : Ω →ₐ[k] Ω, IsInertial (W i) τ → τ z = z := by
  obtain ⟨f, hf⟩ := hz
  filter_upwards [h z, (f.rootSet_finite Ω).eventually_all.2 fun r _ => h (r - z)⁻¹] with i hz far τ hτ
  exact sub_eq_zero.1 <| ((valuation_lt_one_iff _ _).1 (hτ z hz)).resolve_right <|
    not_not.2 (far _ (Polynomial.rootSet_mapsTo τ (Polynomial.mem_rootSet.2 hf)))

theorem exists_gauss [IsAlgClosed k] [IsAlgClosed Ω] (hΩ : Algebra.trdeg k Ω = 1) {t : Ω} (ht : Transcendental k t)
    {O : ι → ValuationSubring k} (hO : ∀ c, ∀ᶠ i in l, c ∈ O i) :
    ∃ W : ι → ValuationSubring Ω, IsGeneric k l W ∧
      (∀ i z, ∃ c, (W i).valuation z = (W i).valuation (algebraMap k Ω c)) ∧
      ∀ i (σ : k ≃+* k), IsInertial (O i) σ → ∃ τ : Ω ≃+* Ω, IsInertial (W i) τ ∧ τ t = t ∧
        ∀ c, τ (algebraMap k Ω c) = algebraMap k Ω (σ c) := by
  have basis : IsTranscendenceBasis k fun _ : Unit => t :=
    (algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [hΩ])
  choose W hW using fun i => Specialise.exists_isGauss basis.1 (O i)
  choose S hS using Specialise.exists_finset_values basis
  refine ⟨W, .of_isGauss hΩ (fun z => ?_) fun i => .of_le ((W i).valuation_le_one ⟨t, (hW i).var_mem ()⟩) fun c => ?_,
    fun i z => (hS z _ _ (hW i)).imp fun _ => And.right, fun i σ hσ => ?_⟩
  · filter_upwards [(S z).eventually_all.2 fun c _ => hO c] with i hi
    obtain ⟨c, hc, e⟩ := hS z _ _ (hW i)
    rw [← (W i).valuation_le_one_iff, e, (W i).valuation_le_one_iff, (hW i).const_mem]
    exact hi c hc
  · simpa [eq_comm] using (hW i).coeff_le (.X () - .C c) (.single () 1)
  obtain ⟨τ, const, var⟩ := Specialise.exists_extension basis σ
  have := (trdeg_eq_one_iff_isAlgebraic ht).1 hΩ
  have : Normal k⟮t⟯ Ω := ⟨fun _ => IsAlgClosed.splits _⟩
  obtain ⟨τ', h, e⟩ := exists_isInertial k⟮t⟯ (W i) τ fun z hz => (hW i).inertia τ (fun c hc => by
    have := hσ c hc
    rw [← (SetLike.ext (hW i).const_mem : (W i).comap (algebraMap k Ω) = O i), valuation_comap_lt_one_iff] at this
    simpa [const] using this) var (by simpa using hz)
  exact ⟨τ', h, (e t (mem_adjoin_simple_self k t)).trans (var ()),
    fun c => (e _ (IntermediateField.algebraMap_mem _ c)).trans (const c)⟩

section cover
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P] (Y : UniversalCover p k P)

theorem eq_one_of_isInertial (hP : IsProPGroup p P) {V : ValuationSubring Y.E} (hp : V.valuation p = 1)
    (hV : ∀ z, ∃ c, V.valuation z = V.valuation (algebraMap k Y.E c)) {γ : P} (h : IsInertial V (γ • ·)) :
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
    obtain ⟨N, hN⟩ := Y.exists_mem_level y
    obtain ⟨n, hn⟩ := (isPGroup_quotient_iff _).1 (hP N) γ
    simpa [Y.mem_level.1 hN _ hn, hp, hy] using this (p ^ n)
  refine (faithfulSMul_iff (α := Y.E)).1 inferInstance γ fun y => by_contra fun ne => ?_
  obtain ⟨c, hc⟩ := hV (γ • y - y)⁻¹
  refine key (c • y) ?_
  rw [smul_comm, ← smul_sub, Algebra.smul_def, map_mul, ← hc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 ne), map_one]

variable [Fact p.Prime] (hP : IsProSurfaceGroup p g P)
include hP

theorem exists_frattini : ∃ N : OpenNormalSubgroup P, ∀ D : Subgroup P, IsClosed (D : Set P) →
    (∀ γ, ∃ d ∈ D, d⁻¹ * γ ∈ N) → ∀ γ, γ ∈ D := by
  have finite : {χ : P →* Multiplicative (ZMod p) | IsLocallyConstant χ}.Finite := (Genus.bundled hP).finite_hom _
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (finite.isOpen_biInter fun _ hχ => hχ {1}) (by simp)
  refine ⟨N, fun D closed h γ => closed.closure_subset (dense_of_forall_mk (fun M x => ?_) γ)⟩
  suffices D.map (QuotientGroup.mk' M.toSubgroup) = ⊤ from this.ge (Subgroup.mem_top _)
  refine frattini_nongenerating ((Subgroup.eq_top_iff' _).2 (QuotientGroup.forall_mk.2 fun γ => ?_))
  obtain ⟨d, hd, e⟩ := h γ
  rw [← mul_inv_cancel_left d γ, QuotientGroup.mk_mul]
  exact Subgroup.mul_mem_sup ⟨d, hd, rfl⟩ <| Forms.Moduli.Burnside.mem_frattini (hP.1 M) fun χ =>
    Set.mem_iInter₂.1 (hN e) (χ.comp (QuotientGroup.mk' _)) ((isLocallyConstant_mk M).comp χ)

theorem eventually_smul_eq [IsAlgClosed k] [CharZero k] {V : ι → ValuationSubring Y.E} (h : IsGeneric k l V) :
    ∀ᶠ i in l, ∀ γ : P, γ • V i = V i := by
  obtain ⟨N, hN⟩ := exists_frattini hP
  let j := (Y.level N.toSubgroup).val
  filter_upwards [eventually_all.2 fun q : P ⧸ N.toSubgroup => (h.comap j).eventually_le
    (h.comap ((MulSemiringAction.toAlgHom k Y.E q.out).comp j)) (by simp)] with i hi
  refine hN _ (Line.isClosed_stabilizer Y.isOpen (V i)) fun γ => ?_
  obtain ⟨n, hn⟩ := Line.exists_mapsTo (Γ := N.toSubgroup) (V := V i)
    (V' := (V i).comap (MulSemiringAction.toRingHom P Y.E (γ : P ⧸ N.toSubgroup).out))
    (fun y => (Y.isOpen y).preimage continuous_subtype_val) fun y hy => @hi γ ⟨y, hy⟩
  exact ⟨(γ : P ⧸ N.toSubgroup).out * n, Line.smul_eq_of_mapsTo Y.isOpen fun y hy => by
    rw [mul_smul]; exact hn y hy, QuotientGroup.eq.1 (by simp)⟩

end cover

variable {K : Type} [Field K]

theorem commute_of_isInertial {X : Extension K} {M : ProModel p X K} {E : Type} [Field E] [MulSemiringAction X.Δ E]
    [Algebra E M.C.Ω] (h : M.IsCover E) {W : ValuationSubring M.C.Ω}
    (inert : ∀ γ : X.Δ, γ • W.comap (algebraMap E M.C.Ω) = W.comap (algebraMap E M.C.Ω))
    (unramified : ∀ γ : X.Δ, IsInertial (W.comap (algebraMap E M.C.Ω)) (γ • ·) → γ = 1)
    {s : Gal(M.C.Ω/M.C.F)} (hs : IsInertial W s) (γ : X.Δ) : MulAut.conjNormal (M.f s) γ = γ := by
  choose ε hε using fun y : E => h.mem_range (s (algebraMap E _ y)) fun t ht e => by
    let u : M.C.geometric := ⟨_, M.C.normal_geometric.conj_mem' t ht s⟩
    have := h.map_smul u y
    rw [show M.geometricHom u = 1 from Subtype.ext (by simp [u, ProModel.geometricHom, e]), one_smul] at this
    exact (s.eq_symm_apply.1 this).symm
  have inertial : IsInertial (W.comap (algebraMap E M.C.Ω)) ε := fun y hy => by
    simpa [valuation_comap_lt_one_iff, hε] using hs _ hy
  generalize W.comap (algebraMap E M.C.Ω) = V at inert unramified inertial
  refine inv_mul_eq_one.1 (unramified _ fun y hy => ?_)
  have := (Line.smul_valuation_lt_one (MulAut.conjNormal (M.f s) γ)⁻¹).2
    (inertial _ ((smul_valuationSubring_eq_iff.1 (inert γ) y).1 hy))
  rw [inert, h.apply_smul hε, smul_sub, inv_smul_smul, ← mul_smul] at this
  simpa only [sub_sub_sub_cancel_left] using V.valuation.map_sub_lt (inertial y hy) this

theorem eventually_exists_commute [CharZero K] [Fact p.Prime] {X : Extension K} (M : ProModel p X K)
    (hΔ : IsProSurfaceGroup p g X.Δ) {O : ι → ValuationSubring (AlgebraicClosure K)} (hO : ∀ c, ∀ᶠ i in l, c ∈ O i) :
    ∀ᶠ i in l, ∀ σ : GaloisGroup K, IsInertial (O i) σ → ∃ e, X.proj e = σ ∧ ∀ x ∈ X.Δ, e * x * e⁻¹ = x := by
  have := Models.compactSpace_Δ X
  let θ : AlgebraicClosure K →ₐ[K] M.C.Ω := ⟨M.θ, M.θ_algebraMap⟩
  obtain ⟨Y, _, cover, const⟩ := M.exists_universalCover hΔ.1 θ
  let _ := θ.toAlgebra
  have := IsScalarTower.of_algHom θ
  have hΩ := Models.trdeg_eq_one M.C
  obtain ⟨t, ht⟩ : Algebra.Transcendental K M.C.Ω := trdeg_ne_zero_iff.1 (hΩ ▸ one_ne_zero)
  have algebraic := (trdeg_eq_one_iff_isAlgebraic ht).1 hΩ
  rw [← trdeg_add_eq K (AlgebraicClosure K), trdeg_eq_zero, zero_add] at hΩ
  obtain ⟨W, generic, values, lift⟩ := exists_gauss hΩ (ht.extendScalars _) hO
  have below := generic.comap ⟨algebraMap Y.E M.C.Ω, const⟩
  obtain ⟨S, hS⟩ := M.C.fg
  filter_upwards [eventually_smul_eq Y hΔ below, eventually_valuation_eq_one below.mem (NeZero.ne (p : Y.E)),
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
      (fun γ => eq_one_of_isInertial Y hΔ.1 tame fun y => ?_) (s := s) inertial ⟨x, hx⟩)⟩
  obtain ⟨c, hc⟩ := values i (algebraMap Y.E _ y)
  exact ⟨c, (Universal.isEquiv_comap _ (W i) (algebraMap Y.E _) (ValuationSubring.valuation_le_one_iff _)).eq_iff.2
    (hc.trans (congrArg _ (const c).symm))⟩

open NumberField

theorem exists_fraction [CharZero k] [Algebra.IsAlgebraic ℚ k] {O : ValuationSubring k} {𝔓 : Ideal (𝓞 k)}
    [𝔓.IsPrime] (hO : ∀ a, O.valuation (algebraMap _ k a) < 1 ↔ a ∈ 𝔓) {y : k} (hy : y ∈ O) :
    ∃ a b : 𝓞 k, b ∉ 𝔓 ∧ y * b = a := by
  obtain ⟨L, _, _, i, y, rfl⟩ : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* k) (z : L), i z = y :=
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) y)
    ⟨ℚ⟮y⟯, inferInstance, ⟨⟩, algebraMap _ _, AdjoinSimple.gen ℚ y, rfl⟩
  let j := RingOfIntegers.mapRingHom i
  have map {a b : 𝓞 L} (h : y * b = a) : i y * j b = j a := (map_mul i _ _).symm.trans (congrArg i h)
  by_cases bot : 𝔓.comap j = ⊥
  · obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) y
    exact ⟨j a, j b, by simp [← Ideal.mem_comap, bot], map h⟩
  obtain ⟨a, b, h | h⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq ⟨_, inferInstance, bot⟩ y
  · exact ⟨j a, j b, b.2, map h⟩
  refine ⟨j b, j a, fun ha => b.2 ((hO (j b)).1 ?_), map h⟩
  rw [← RingOfIntegers.coe_eq_algebraMap, ← map h, mul_comm]
  exact valuation_mul_lt_one ((hO _).2 ha) hy

variable [NumberField K]

theorem exists_isInertial_of_isInertia {v : AnabelianReciprocityLaw.Place K} {σ : GaloisGroup K} (hσ : IsInertia v σ) :
    ∃ O : ValuationSubring (AlgebraicClosure K), IsInertial O σ ∧
      ∀ a ∉ v.asIdeal, ∀ c : AlgebraicClosure K, IsIntegral ℤ (algebraMap _ _ a * c) → c ∈ O := by
  obtain ⟨𝔓, _, hv, hσ⟩ := hσ
  obtain ⟨O, hO⟩ := Line.exists_valuationSubring (algebraMap _ (AlgebraicClosure K)) 𝔓 (by simp)
  have unit (a) (ha : a ∉ 𝔓) : O.valuation a = 1 := (O.valuation_le_one ⟨_, (hO a).1⟩).eq_of_not_lt (mt (hO a).2.1 ha)
  have near (a : 𝓞 (AlgebraicClosure K)) : O.valuation (σ a - a) < 1 := (hO _).2.2 (hσ a)
  refine ⟨O, fun y hy => ?_, fun a ha c hc => O.mem_of_valuation_le_one c ?_⟩
  · have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
    obtain ⟨a, b, hb, e⟩ := exists_fraction (fun a => (hO a).2) hy
    have := O.valuation.map_sub_lt (near a) (valuation_mul_lt_one (near b) hy)
    rwa [show σ a - a - (σ b - b) * y = σ b * (σ y - y) by rw [← e, map_mul]; ring, map_mul,
      O.valuation.map_eq_of_sub_lt ((near b).trans_eq (unit b hb).symm), unit b hb, one_mul] at this
  have one : O.valuation (algebraMap _ _ a) = 1 := unit (algebraMap _ _ a) fun h => ha (hv.over.ge h)
  have le : O.valuation (algebraMap _ _ a * c) ≤ 1 := O.valuation_le_one ⟨_, (hO ⟨_, hc⟩).1⟩
  rwa [map_mul, one, one_mul] at le

theorem eventually_isUnramifiedAt [Fact p.Prime] {X : Extension K} (M : ProModel p X K)
    (hΔ : IsProSurfaceGroup p g X.Δ) : ∀ᶠ v in cofinite, IsUnramifiedAt X v := by
  choose O inertial mem using fun i : {i : AnabelianReciprocityLaw.Place K × X.E // IsInertia i.1 (X.proj i.2)} =>
    exists_isInertial_of_isInertia i.2
  have := IsLocalization.isAlgebraic K (nonZeroDivisors (𝓞 K))
  have := eventually_exists_commute (l := cofinite.comap (·.1.1)) (O := O) M hΔ fun c => by
    obtain ⟨a, a0, ha⟩ := ((Algebra.IsAlgebraic.trans (𝓞 K) K _).isAlgebraic c).exists_integral_multiple
    exact ((Ideal.finite_factors (I := Ideal.span {a}) (by simpa using a0)).eventually_cofinite_notMem.comap _).mono
      fun i hi => mem i a (by simpa using hi) c (Algebra.smul_def a c ▸ isIntegral_trans (R := ℤ) _ ha)
  filter_upwards [eventually_comap.1 this] with v hv e he
  obtain ⟨c, above, hc⟩ := hv ⟨(v, e), he⟩ rfl _ (inertial _)
  refine ⟨e * c⁻¹, show X.proj _ = 1 by simp [above], fun x hx => ?_⟩
  conv_rhs => rw [← hc x hx]
  group

end MainClauses.AnabelianReciprocity.ProP.Descent.Converse
