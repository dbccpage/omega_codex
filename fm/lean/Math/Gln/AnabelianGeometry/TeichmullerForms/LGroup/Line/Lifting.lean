import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology
open scoped unitInterval

section points
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω]

def Point.base (p : Point k Ω) : (k → ℂ) × ℂ := (p.const, p.coord)

theorem Point.base_eq {p : Point k Ω} {j : k →+* ℂ} {z : ℂ} :
    p.base = (⇑j, z) ↔ p.const = j ∧ p.coord = z := by simp [base]

@[fun_prop] theorem Point.continuous_base : Continuous (base (k := k) (Ω := Ω)) :=
  (continuous_pi fun _ => continuous_hom _).prodMk continuous_coord

instance instT2SpacePoint : T2Space (Point k Ω) :=
  .of_injective_continuous (fun _ _ h => Point.ext (congrFun h)) (continuous_pi Point.continuous_hom)

theorem Point.exists_bound (f : integralClosure k[X] Ω) : ∃ (s : Finset ℕ) (a : ℕ → k[X]),
    ∀ p : Point k Ω, ‖p.hom f‖ ≤ ∑ i ∈ s, ‖(a i).eval₂ p.const p.coord‖ + 1 := by
  obtain ⟨m, hm, hf⟩ := integralClosure.isIntegral f
  refine ⟨.range m.natDegree, m.coeff, fun p => ?_⟩
  have h := hm.map (p.hom.comp (algebraMap k[X] _))
  have := IsRoot.norm_lt_cauchyBound (a := p.hom f) h.ne_zero (by rw [IsRoot, eval_map, ← hom_eval₂, hf, map_zero])
  simp only [cauchyBound, h.leadingCoeff, nnnorm_one, div_one, hm.natDegree_map, coeff_map,
    RingHom.comp_apply, hom_algebraMap] at this
  simp only [← coe_nnnorm]
  norm_cast
  exact this.le.trans (add_le_add (Finset.sup_le fun i hi => Finset.single_le_sum
    (f := fun i => ‖(m.coeff i).eval₂ p.const p.coord‖₊) (by simp) hi) le_rfl)

theorem Point.isProperMap_base : IsProperMap (base (k := k) (Ω := Ω)) := by
  refine isProperMap_iff_ultrafilter_of_t2.2 ⟨continuous_base, fun U y hy => ?_⟩
  have (f : integralClosure k[X] Ω) : ∃ z, Tendsto (fun p : Point k Ω => p.hom f) U (𝓝 z) := by
    obtain ⟨s, a, h⟩ := exists_bound f
    let B (y : (k → ℂ) × ℂ) := ∑ i ∈ s, ‖∑ n ∈ (a i).support, y.1 ((a i).coeff n) * y.2 ^ n‖ + 1
    have hB : Continuous B := by fun_prop
    refine ((isCompact_closedBall (0 : ℂ) (B y + 1)).ultrafilter_le_nhds' (U.map (·.hom f)) ?_).imp
      fun _ h => h.2
    exact (((hB.tendsto y).comp hy).eventually_le_const (lt_add_one _)).mono fun p hp =>
      mem_closedBall_zero_iff.2 ((h p).trans (by simp only [eval₂_eq_sum]; exact hp))
  choose z hz using this
  replace hz := tendsto_pi_nhds.2 hz
  refine ⟨⟨{ monoidHomOfTendsto z _ hz, addMonoidHomOfTendsto z _ hz with }⟩, ?_⟩
  rw [nhds_induced]
  exact hz.le_comap

end points

namespace Lifting

theorem exists_extension {A L : Type} (B : Type) [CommRing A] [CommRing B] [Algebra A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] [Field L] [IsAlgClosed L] (φ : A →+* L) :
    ∃ ψ : B →+* L, ∀ a, ψ (algebraMap A B a) = φ a := by
  have := RingHom.ker_isPrime φ
  obtain ⟨P, _, _⟩ : Nonempty ((RingHom.ker φ).primesOver B) := inferInstance
  let _ := φ.kerLift.toAlgebra
  have : Module.IsTorsionFree (A ⧸ RingHom.ker φ) L := Module.isTorsionFree_iff_algebraMap_injective.2 φ.kerLift_injective
  have : Module.IsTorsionFree (A ⧸ RingHom.ker φ) (B ⧸ P) := Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  let ψ : (B ⧸ P) →ₐ[A ⧸ RingHom.ker φ] L := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk P), fun a => ψ.commutes (Ideal.Quotient.mk _ a)⟩

theorem exists_apply_eq_of_invariants {G B D : Type} [Group G] [CommRing B] [MulSemiringAction G B]
    [CommRing D] [IsDomain D] (p q : B →+* D) (h : ∀ b, (∀ γ : G, γ • b = b) → p b = q b) (b : B)
    (hb : (MulAction.orbit G b).Finite) : ∃ γ : G, q b = p (γ • b) := by
  have := hb.fintype
  let P : B[X] := ∏ x : MulAction.orbit G b, (X - C x.1)
  have hP (γ : G) : γ • P = P :=
    Finset.smul_prod'.trans (Fintype.prod_equiv (MulAction.toPerm γ) _ _ fun x => by simp [smul_sub])
  have : P.map p = P.map q := Polynomial.ext fun n => by
    simpa using h (P.coeff n) fun γ => by rw [← coeff_smul, hP]
  have := congr(eval (q b) $this = 0)
  simp only [P, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at this
  obtain ⟨⟨_, γ, rfl⟩, -, hγ⟩ := this.mpr ⟨⟨b, MulAction.mem_orbit_self b⟩, by simp⟩
  exact ⟨γ, by simpa [sub_eq_zero] using hγ⟩

theorem eq_of_isClosed {Y K G : Type} [TopologicalSpace Y] [PreconnectedSpace Y] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace G] [TotallyDisconnectedSpace G] {μ : K → G} (hμ : Continuous μ)
    (R : Y → K → Prop) (hR : IsClosed {x : Y × K | R x.1 x.2}) (total : ∀ y, ∃ γ, R y γ)
    (unique : ∀ y γ δ, R y γ → R y δ → μ γ = μ δ) (y y' γ γ') (h : R y γ) (h' : R y' γ') : μ γ = μ γ' := by
  choose s hs using total
  rw [unique _ _ _ h (hs y), unique _ _ _ h' (hs y')]
  refine TotallyDisconnectedSpace.eq_of_continuous (fun y => μ (s y)) (continuous_iff_isClosed.2 fun T hT => ?_) _ _
  convert isClosedMap_fst_of_compactSpace _ (hR.inter (hT.preimage hμ.snd'))
  exact Set.ext fun y => ⟨fun h => ⟨(y, s y), ⟨hs y, h⟩, rfl⟩, by
    rintro ⟨x, ⟨h, hT⟩, rfl⟩; exact Set.mem_of_eq_of_mem (unique _ _ _ (hs _) h) (s := T) hT⟩

end Lifting

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω]

@[simp] theorem Point.smul_base (γ : Ω ≃ₐ[RatFunc k] Ω) (p : Point k Ω) : (γ • p).base = p.base := by
  simp [base]

variable (Ω) in
theorem exists_point (j : k →+* ℂ) (z : ℂ) : ∃ p : Point k Ω, p.const = j ∧ p.coord = z := by
  have : FaithfulSMul k[X] Ω := .of_field_isFractionRing k[X] Ω (RatFunc k) Ω
  obtain ⟨ψ, h⟩ := Lifting.exists_extension (integralClosure k[X] Ω) (eval₂RingHom j z)
  exact ⟨⟨ψ⟩, RingHom.ext fun c => (h _).trans (eval₂_C ..), (h _).trans (eval₂_X ..)⟩

variable [IsAlgClosure (RatFunc k) Ω]

theorem isLocallyConstant_smul (f : integralClosure k[X] Ω) :
    IsLocallyConstant fun γ : Ω ≃ₐ[RatFunc k] Ω => γ • f :=
  (IsLocallyConstant.iff_exists_open _).2 fun γ =>
    ⟨_, (stabilizer_isOpen_of_isIntegral (K := RatFunc k) f.1).preimage (continuous_const_mul γ⁻¹),
      by simp, fun δ h => Subtype.ext (γ.symm_apply_eq.1 h)⟩

instance instContinuousSMulAlgEquivRatFuncPoint : ContinuousSMul (Ω ≃ₐ[RatFunc k] Ω) (Point k Ω) :=
  ⟨Point.continuous_iff.2 fun f => continuous_iff_continuousAt.2 fun x =>
    (Point.continuous_hom (x.1⁻¹ • f)).snd'.continuousAt.congr <|
      (((isLocallyConstant_smul f).comp_continuous continuous_fst.inv).eventually_eq x).mono
        fun y h => congrArg y.2.hom h.symm⟩

variable [CharZero k]

theorem exists_smul_of_eq {L : Type} [Field L] (p q : integralClosure k[X] Ω →+* L)
    (h : ∀ f : k[X], p (algebraMap _ _ f) = q (algebraMap _ _ f)) :
    ∃ γ : Ω ≃ₐ[RatFunc k] Ω, ∀ f, q f = p (γ • f) := by
  classical
  have : IsGalois (RatFunc k) Ω := {}
  have agree (f : integralClosure k[X] Ω) (hf : ∀ γ : Ω ≃ₐ[RatFunc k] Ω, γ • f = f) : p f = q f := by
    obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := RatFunc k) f.1).2
      fun γ => congrArg Subtype.val (hf γ)
    obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := k[X]) (x := x)).1
      (.tower_bot (algebraMap (RatFunc k) Ω).injective (hx ▸ f.2))
    obtain rfl : algebraMap _ _ y = f := Subtype.ext ((IsScalarTower.algebraMap_apply k[X] _ Ω y).trans hx)
    exact h y
  refine (CompactSpace.iInter_nonempty (t := fun f => {γ : Ω ≃ₐ[RatFunc k] Ω | q f = p (γ • f)})
    (fun f => ⟨isLocallyConstant_smul f {g | q f ≠ p g}⟩) fun s => ?_).imp fun _ => Set.mem_iInter.1
  obtain ⟨F, hF⟩ : ∃ F : (integralClosure k[X] Ω)[X], ∀ f ∈ s, ∃ n, F.coeff n = f := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      obtain ⟨F, hF⟩ := ih
      exact ⟨C a + X * F, (Finset.forall_mem_insert ..).2
        ⟨⟨0, by simp⟩, fun f hf => (hF f hf).imp' (· + 1) fun n => by simp⟩⟩
  have : IsLocallyConstant fun γ : Ω ≃ₐ[RatFunc k] Ω => γ • F :=
    F.induction_on' (fun _ _ h h' => by simp only [smul_add]; exact h.add h')
      fun n f => by simp only [smul_monomial]; exact (isLocallyConstant_smul f).comp _
  obtain ⟨γ, hγ⟩ := Lifting.exists_apply_eq_of_invariants (G := Ω ≃ₐ[RatFunc k] Ω) (mapRingHom p) (mapRingHom q)
    (fun b hb => Polynomial.ext fun n => by simpa using agree (b.coeff n) fun γ => by rw [← coeff_smul, hb])
    F this.range_finite
  refine ⟨γ, Set.mem_iInter₂.2 fun f hf => ?_⟩
  obtain ⟨n, rfl⟩ := hF f hf
  simpa using congr(coeff $hγ n)

theorem Point.exists_smul_eq {p q : Point k Ω} (hj : p.const = q.const) (hz : p.coord = q.coord) :
    ∃ γ : Ω ≃ₐ[RatFunc k] Ω, γ • p = q :=
  (exists_smul_of_eq p.hom q.hom (by simp [hom_algebraMap, hj, hz])).imp' (·⁻¹)
    fun _ h => Point.ext fun f => (h f).symm

theorem Point.exists_smul_of_base_eq {p q : Point k Ω} (h : p.base = q.base) :
    ∃ γ : Ω ≃ₐ[RatFunc k] Ω, γ • p = q := (base_eq.1 h).elim exists_smul_eq

namespace Lifting

theorem exists_continuous_limit {ι : Type} (U : Ultrafilter ι) (P : ι → I → Point k Ω) (b : I → (k → ℂ) × ℂ)
    (hb : ∀ u, Tendsto (fun x : ι × I => (P x.1 x.2).base) (U.1 ×ˢ 𝓝 u) (𝓝 (b u)))
    (hP : ∀ E ∈ 𝓝ˢ (Set.diagonal (Point k Ω)), ∀ᶠ i in U, ∀ u, ∀ᶠ v in 𝓝 u, (P i u, P i v) ∈ E) :
    ∃ Q : I → Point k Ω, Continuous Q ∧ ∀ u, (Q u).base = b u ∧ Tendsto (P · u) U (𝓝 (Q u)) := by
  have (u : I) : ∃ q : Point k Ω, q.base = b u ∧ Tendsto (P · u) U (𝓝 q) :=
    Point.isProperMap_base.ultrafilter_le_nhds_of_tendsto (𝒰 := U.map (P · u))
      ((hb u).comp (tendsto_id.prodMk tendsto_const_nhds))
  choose Q hQ using this
  refine ⟨Q, Point.continuous_iff.2 fun f => Metric.continuous_iff'.2 fun u ε hε => ?_, hQ⟩
  let d (x : Point k Ω) := dist (x.hom f) ((Q u).hom f)
  have hd : Continuous d := by fun_prop
  have hT := ((isLocallyConstant_smul f).comp fun g => dist ((Q u).hom g) ((Q u).hom f)).range_finite
  obtain ⟨ρ, hρ, hρT⟩ := (Set.Ioo_infinite hε).exists_notMem_finite hT
  obtain ⟨δ, hδ, hδT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hT.isClosed.compl_mem_nhds hρT)
  have gap := Point.isProperMap_base.isClosedMap.eventually_nhds_fiber (b u)
    (p := fun x : Point k Ω => δ < dist (d x) ρ) fun x hx => by
      obtain ⟨γ, rfl⟩ := Point.exists_smul_of_base_eq ((hQ u).1.trans (Eq.symm hx))
      exact ((hd.dist continuous_const).tendsto _).eventually_const_lt (not_le.1 fun h => hδT h ⟨γ⁻¹, rfl⟩)
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 ((hb u).eventually gap)
  obtain ⟨s, t, hu, hV, hVB⟩ := exists_Icc_mem_subset_of_mem_nhds hB
  filter_upwards [hV] with v hv
  refine (le_of_tendsto ((hd.tendsto _).comp (hQ v).2) ?_).trans_lt hρ.2
  filter_upwards [hA, ((hd.tendsto _).comp (hQ u).2).eventually_le_const (u := ρ) (by simpa [d] using hρ.1),
    hP {x | dist (d x.1) (d x.2) < δ} ((isOpen_lt (by fun_prop) continuous_const).mem_nhdsSet.2
      (by simp [Set.diagonal_subset_iff, hδ]))] with i hi hiu jump
  refine (isPreconnected_Icc.induction₂ (fun v w => d (P i v) ≤ ρ ↔ d (P i w) ≤ ρ) (fun w hw => ?_)
    (fun _ _ _ _ _ _ => .trans) (fun _ _ _ _ => .symm) hu hv).1 hiu
  filter_upwards [nhdsWithin_le_nhds (jump w)] with w' hw'
  have := hAB hi (hVB hw) _ rfl
  simp only [Real.dist_eq] at this hw'
  grind

variable {R : I → Point k Ω} (hR : Continuous fun u => (R u).base) {E : Set (Point k Ω × Point k Ω)}
  (hE : E ∈ 𝓝ˢ (Set.diagonal (Point k Ω)))
include hR hE

theorem exists_local_lift (u : I) : ∃ V : Set I, IsOpen V ∧ u ∈ V ∧ ∃ Q : I → Point k Ω,
    (∀ v, (Q v).base = (R v).base) ∧ ∀ γ : Ω ≃ₐ[RatFunc k] Ω, ∀ v ∈ V, ∀ w ∈ V, (γ • Q v, γ • Q w) ∈ E := by
  have : ∀ᶠ x in 𝓝 (R u, R u), ∀ γ ∈ (.univ : Set (Ω ≃ₐ[RatFunc k] Ω)), (γ • x.1, γ • x.2) ∈ E :=
    isCompact_univ.eventually_forall_of_forall_eventually fun γ _ =>
      ContinuousAt.eventually_mem (by fun_prop) (mem_nhdsSet_iff_forall.1 hE _ rfl)
  obtain ⟨W, hW, hu, hWE⟩ := exists_nhds_square this
  have := Point.isProperMap_base.isClosedMap.eventually_nhds_fiber (R u).base
    (p := fun x : Point k Ω => ∃ γ : Ω ≃ₐ[RatFunc k] Ω, γ • x ∈ W) fun x hx => by
      obtain ⟨γ, hγ⟩ := Point.exists_smul_of_base_eq (p := x) (q := R u) hx
      exact ((continuous_const_smul γ).tendsto' x _ hγ |>.eventually (hW.mem_nhds hu)).mono fun _ h => ⟨γ, h⟩
  obtain ⟨V, h, hV, huV⟩ := eventually_nhds_iff.1 ((hR.tendsto u).eventually this)
  choose! δ hδ using fun v hv => h v hv (R v) rfl
  exact ⟨V, hV, huV, fun v => δ v • R v, by simp,
    fun γ v hv w hw => hWE (Set.mk_mem_prod (hδ v hv) (hδ w hw)) γ trivial⟩

theorem exists_approximate_lift : ∃ P : I → Point k Ω, (P 0 = R 0 ∧ ∀ u, (P u).base = (R u).base) ∧
    ∀ u, ∀ᶠ v in 𝓝 u, (P u, P v) ∈ E := by
  choose V hV huV Q hQ small using exists_local_lift hR hE
  obtain ⟨t, h₀, -, ⟨N, hN⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hV fun u _ => Set.mem_iUnion.2 ⟨u, huV u⟩
  suffices ∀ n, ∃ P : I → Point k Ω, (P 0 = R 0 ∧ ∀ u, (P u).base = (R u).base) ∧
      ∀ u ≤ t n, ∀ᶠ v in 𝓝 u, v ≤ t n → (P u, P v) ∈ E by
    simpa only [hN N le_rfl, unitInterval.le_one', forall_const] using this N
  intro n
  induction n with
  | zero => exact ⟨R, by simp, fun u hu => .of_forall fun v hv => subset_of_mem_nhdsSet hE (by simp_all)⟩
  | succ n ih =>
    obtain ⟨P, ⟨hP₀, hP⟩, jump⟩ := ih
    obtain ⟨i, hi⟩ := ht n
    obtain ⟨γ, hγ⟩ := Point.exists_smul_of_base_eq ((hQ i (t n)).trans (hP _).symm)
    refine ⟨fun u => if u ≤ t n then P u else γ • Q i u, by simp [hP₀, apply_ite, hP, hQ], fun u hu => ?_⟩
    rcases lt_trichotomy u (t n) with h | rfl | h
    · filter_upwards [jump u h.le, eventually_le_nhds h] with v hv hvt _
      simpa [h.le, hvt] using hv
    · filter_upwards [jump _ le_rfl] with v hv hv'
      by_cases hvt : v ≤ t n
      · simpa [hvt] using hv
      · simpa [hvt, hγ] using small i γ _ (hi ⟨le_rfl, hu⟩) v (hi ⟨le_of_not_ge hvt, hv'⟩)
    · filter_upwards [eventually_gt_nhds h] with v hv hv'
      simpa [h.not_ge, hv.not_ge] using small i γ u (hi ⟨h.le, hu⟩) v (hi ⟨hv.le, hv'⟩)

end Lifting

theorem exists_follows {js : I → k →+* ℂ} {ℓ : I → ℂ} (hj : ∀ x, Continuous (js · x)) (hℓ : Continuous ℓ)
    (p : Point k Ω) (hp : p.const = js 0 ∧ p.coord = ℓ 0) : ∃ q, Follows js ℓ p q := by
  choose s hs using fun u => exists_point Ω (js u) (ℓ u)
  simp only [← Point.base_eq] at hs hp
  obtain ⟨γ, rfl⟩ := Point.exists_smul_of_base_eq ((hs 0).trans hp.symm)
  have hc : Continuous fun u => (s u).base := by simp only [hs]; exact (continuous_pi hj).prodMk hℓ
  let T (E : Set (Point k Ω × Point k Ω)) : Set (I → Point k Ω) :=
    {P | (P 0 = s 0 ∧ ∀ u, (P u).base = (s u).base) ∧ ∀ u, ∀ᶠ v in 𝓝 u, (P u, P v) ∈ E}
  obtain ⟨U, hU⟩ := exists_ultrafilter_iff.2 <| (lift'_neBot_iff (f := 𝓝ˢ (Set.diagonal _)) (h := T)
    fun _ _ h _ hP => ⟨hP.1, fun u => (hP.2 u).mono fun _ hv => h hv⟩).2 fun _ => Lifting.exists_approximate_lift hc
  replace hU : ∀ E ∈ 𝓝ˢ (Set.diagonal _), ∀ᶠ P in U.1, P ∈ T E := le_lift'.1 hU
  obtain ⟨Q, hQ, h⟩ := Lifting.exists_continuous_limit U id (fun u => (s u).base)
    (fun u => ((hc.tendsto u).comp tendsto_snd).congr' (((hU _ univ_mem).prod_inl _).mono
      fun x h => (h.1.2 x.2).symm)) fun E hE => (hU E hE).mono fun _ h => h.2
  exact ⟨_, .smul γ ⟨⟨⟨Q, hQ⟩, tendsto_nhds_unique_of_eventuallyEq (h 0).2 tendsto_const_nhds
    ((hU _ univ_mem).mono fun _ h => h.1.1), rfl⟩, fun u => Point.base_eq.1 ((h u).1.trans (hs u))⟩⟩

theorem exists_follows_limit {Y : Type} [TopologicalSpace Y] {U : Ultrafilter Y} {y₀ : Y} (hU : U ≤ 𝓝 y₀)
    (H : Y → I → ℂ) (hH : Continuous ↿H) (p q : Y → Point k Ω) (hp : Continuous p)
    (h : ∀ᶠ y in U, Follows (fun _ => (p y).const) (H y) (p y) (q y)) :
    ∃ q₀, Tendsto q U (𝓝 q₀) ∧ Follows (fun _ => (p y₀).const) (H y₀) (p y₀) q₀ := by
  have : ∀ᶠ y in U, ∃ P : C(I, Point k Ω), P 0 = p y ∧ P 1 = q y ∧ ∀ u, (P u).base = (⇑(p y).const, H y u) :=
    h.mono fun y ⟨P, hP⟩ => ⟨P.1, P.source, P.target, fun u => Point.base_eq.2 (hP u)⟩
  obtain ⟨P, hP⟩ := this.choice
  have hc : Continuous fun x : Y × I => (⇑(p x.1).const, H x.1 x.2) :=
    (Point.continuous_base.comp hp).fst.fst'.prodMk hH
  obtain ⟨Q, hQ, h⟩ := Lifting.exists_continuous_limit U (P ·) (fun u => ((p y₀).const, H y₀ u))
    (fun u => ((hc.tendsto (y₀, u)).mono_left ((prod_mono_left _ hU).trans nhds_prod_eq.ge)).congr'
      ((hP.prod_inl _).mono fun x h => (h.2.2 x.2).symm))
    fun E hE => .of_forall fun y u => ContinuousAt.eventually_mem (by fun_prop) (mem_nhdsSet_iff_forall.1 hE _ rfl)
  exact ⟨Q 1, (h 1).2.congr' (hP.mono fun _ h => h.2.1), ⟨⟨Q, hQ⟩, tendsto_nhds_unique_of_eventuallyEq (h 0).2
    ((hp.tendsto _).mono_left hU) (hP.mono fun _ h => h.1), rfl⟩, fun u => Point.base_eq.1 (h u).1⟩

variable {r : ℕ} {G : Type} [Group G] [TopologicalSpace G] [TotallyDisconnectedSpace G] {S : Fin r → k}
  {μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* G}

theorem UnramifiedOff.unique (hμ : UnramifiedOff S μ) {js : I → k →+* ℂ} {ℓ : I → ℂ}
    (hS : ∀ s, ℓ s ∉ Set.range (js s ∘ S)) {p q : Point k Ω} {γ δ : Ω ≃ₐ[RatFunc k] Ω}
    (h : Follows js ℓ p q) (h' : Follows js ℓ (γ • p) (δ • q)) : μ γ = μ δ := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  refine Lifting.eq_of_isClosed (map_continuous μ) (fun s γ => γ • P s = Q s)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun s => Point.exists_smul_eq (by simp [hP, hQ]) (by simp [hP, hQ]))
    (fun s α β hα hβ => ?_) 0 1 _ _ (by simp) (by simp)
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  exact hμ (P s) (by simpa only [hP] using hS s) _ (by rw [mul_smul, hβ, ← hα, inv_smul_smul])

theorem UnramifiedOff.square (hμ : UnramifiedOff S μ) {js : I → k →+* ℂ} (H : I → I → ℂ) (hH : Continuous ↿H)
    (hS : ∀ s u, H s u ∉ Set.range (js s ∘ S)) {p q p' q' : Point k Ω} {γ : Ω ≃ₐ[RatFunc k] Ω}
    (left : Follows js (H · 0) p p') (right : Follows js (H · 1) q q')
    (bottom : Follows (fun _ => js 0) (H 0) p q) (top : Follows (fun _ => js 1) (H 1) p' (γ • q')) :
    μ γ = 1 := by
  obtain ⟨L, hL⟩ := left
  obtain ⟨R, hR⟩ := right
  rw [← map_one μ]
  refine Lifting.eq_of_isClosed (map_continuous μ) (fun s γ => Follows (fun _ => js s) (H s) (L s) (γ • R s))
    (isClosed_iff_ultrafilter.2 fun x U hU h => ?_) (fun s => ?_) (fun s α β hα hβ => ?_) 1 0 _ _
    (by simpa using top) (by simpa using bottom)
  · obtain ⟨q₀, hq, h⟩ := exists_follows_limit hU (fun x => H x.1) (by fun_prop) (fun x => L x.1)
      (fun x => x.2 • R x.1) (by fun_prop) (by simp only [hL]; exact h)
    rwa [tendsto_nhds_unique hq ((Continuous.tendsto (by fun_prop) x).mono_left hU), (hL _).1] at h
  · obtain ⟨x, hx⟩ := exists_follows (js := fun _ => js s) (ℓ := H s) (by fun_prop) (by fun_prop) (L s) (hL s)
    obtain ⟨δ, rfl⟩ := Point.exists_smul_eq ((hR s).1.trans hx.target.1.symm) ((hR s).2.trans hx.target.2.symm)
    exact ⟨δ, hx⟩
  · simpa [eq_mul_inv_iff_mul_eq] using hμ.unique (γ := 1) (δ := β * α⁻¹) (hS s) hα (by simpa [mul_smul] using hβ)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
