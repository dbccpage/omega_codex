import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Classical
theorem uncountable_padic_algebraic_closure (p : ℕ) [Fact p.Prime] : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1
  (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
theorem isLocallyConstant_algEquiv_apply₂ {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (z : L) : IsLocallyConstant fun s : L ≃ₐ[K] L => s z := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun e => ⟨(fun a => e⁻¹ * a) ⁻¹' (MulAction.stabilizer (L ≃ₐ[K] L) z), (stabilizer_isOpen_of_isIntegral z).preimage (by fun_prop), by simp, fun a ha => ?_⟩
  have : e ((e⁻¹ * a) z) = e z := congrArg _ ha
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
theorem finite_conjugates_of_isAlgebraic {R L : Type} [CommRing R] [IsDomain R] [Field L] [Algebra R L] [FaithfulSMul R L] {z : L} (hz : IsAlgebraic R z) :
    {w | ∃ s : L →+* L, (∀ c, s (algebraMap R L c) = algebraMap R L c) ∧ s z = w}.Finite := by
  obtain ⟨f, f0, hf⟩ := hz
  refine (f.rootSet_finite L).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨f0, ?_⟩
  have := Polynomial.aeval_algHom_apply (⟨s, hs⟩ : L →ₐ[R] L) z f
  rw [hf, map_zero] at this
  exact this
theorem finiteIndex_of_finite_range {G I : Type} [Group G] (H : Subgroup G) (f : G → I) (hf : (Set.range f).Finite) (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) : H.FiniteIndex := by
  have := hf.to_subtype
  have : Finite (G ⧸ H) := Finite.of_injective (fun q => (⟨f q.out, _, rfl⟩ : Set.range f)) fun a b e => by
    rw [← a.out_eq', ← b.out_eq']
    exact QuotientGroup.eq.2 (h _ _ (congrArg Subtype.val e))
  exact Subgroup.finiteIndex_of_finite_quotient
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω} {s s' u : Ω → Ω} {σ σ' υ : k → k} {x y z : RationalPoints₂ k t}
theorem mv_comp₂ (hs : ∀ a ∈ CoordinateIntegralClosure k t, s a ∈ CoordinateIntegralClosure k t) (h : MovesPointTo₃ s σ x y) (h' : MovesPointTo₃ s' σ' y z) (hu : ∀ a, u a = s' (s a)) (hυ : ∀ c, υ c = σ' (σ c)) : MovesPointTo₃ u υ x z :=
  fun a b e => by rw [h' ⟨s a, hs _ a.2⟩ b (e.trans (hu _)), h a _ rfl, hυ]
theorem mv_symm₂ (h : MovesPointTo₃ s σ x y) (hu : ∀ a, s (s' a) = a) (hυ : ∀ c, σ' (σ c) = c) : MovesPointTo₃ s' σ' y x :=
  fun a b e => by rw [h b a (by rw [e, hu]), hυ]
theorem exists_extension_fixing_coordinates [IsAlgClosed Ω] (ht : IsTranscendenceBasis k t) (σ : k ≃+* k) :
    ∃ s : Ω ≃+* Ω, (∀ i, s (t i) = t i) ∧ ∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis t ht
  let a := ht.1.aevalEquiv
  let e := (a.symm.toRingEquiv.trans (MvPolynomial.mapEquiv _ σ)).trans a.toRingEquiv
  have h : ∀ f, IsAlgClosure.equivOfEquiv Ω Ω e (MvPolynomial.aeval t f) = MvPolynomial.aeval t (MvPolynomial.map (σ : k →+* k) f) := fun f => by
    rw [← ht.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← ht.1.algebraMap_aevalEquiv]
    simp [e, a]
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun i => ?_, fun c => ?_⟩
  · simpa using h (.X i)
  · simpa using h (.C c)
end
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y}
theorem isOpen_map_pr_inf_of_lo {A : Subgroup Z.E} (h : Z.Lo A) (V : Subgroup Z.E) (hV : IsOpen (V : Set Z.E)) : IsOpen ((V ⊓ A).map Z.pr : Set (padicAbsGaloisGroup p)) := by
  have hc : IsClosed ((V ⊓ A : Subgroup Z.E) : Set Z.E) := (V.isClosed_of_isOpen hV).inter h.1
  have e1 : (V ⊓ A).map Z.pr = (V.subgroupOf A).map (Z.pr.comp A.subtype) := by
    rw [← Subgroup.map_map, Subgroup.subgroupOf_map_subtype]
  have e2 : (Z.pr.comp A.subtype).range = A.map Z.pr := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have : Finite (Z.E ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (padicAbsGaloisGroup p ⧸ A.map Z.pr) := (A.map Z.pr).quotient_finite_of_isOpen h.2.2.1
  have : (A.map Z.pr).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : ((V ⊓ A).map Z.pr).FiniteIndex := by
    constructor
    rw [e1, Subgroup.index_map, e2]
    have : (V.subgroupOf A ⊔ (Z.pr.comp A.subtype).ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  apply Subgroup.isOpen_of_isClosed_of_finiteIndex
  exact (hc.isCompact.image Z.con.2.2).isClosed
variable (W : HigherBaseExtension Z)
theorem action_fixes_coordinate (e : Z.E) (i) : W.π e (W.t i) = W.t i := by
  obtain ⟨c, hc⟩ : W.t i ∈ (algebraMap W.F W.Ω).fieldRange := W.gen ▸ Subfield.subset_closure (.inl (.inl ⟨i, rfl⟩))
  rw [← hc]; exact (W.π e).commutes c
theorem exists_lift_of_semilinear_fixing (s : W.Ω ≃+* W.Ω) (σ : padicAbsGaloisGroup p) (h1 : ∀ i, s (W.t i) = W.t i) (h2 : ∀ z ∈ W.S, s z = z)
    (h3 : ∀ c, s (algebraMap (Qb p) _ c) = algebraMap _ _ (σ c)) : ∃ e, (∀ z, W.π e z = s z) ∧ Z.pr e = σ := by
  have hF : ∀ c : W.F, s (algebraMap _ _ c) = algebraMap _ _ c := fun c => by
    have : algebraMap _ W.Ω c ∈ (algebraMap W.F W.Ω).fieldRange := ⟨c, rfl⟩
    rw [W.gen] at this
    refine (Subfield.closure_le (t := (s : W.Ω →+* W.Ω).eqLocusField (RingHom.id _))).2 ?_ this
    rintro z ((⟨i, rfl⟩ | hz) | ⟨c, rfl⟩)
    · exact h1 i
    · exact h2 z hz
    · exact (h3 _).trans (by simp)
  obtain ⟨e, he⟩ := W.con.2.1 (AlgEquiv.ofRingEquiv (f := s) hF)
  refine ⟨e, fun z => by rw [he]; rfl, AlgEquiv.ext fun c => (algebraMap (Qb p) W.Ω).injective ?_⟩
  rw [← W.pr, he, ← h3]; rfl
theorem finite_semilinear_orbit (z : W.Ω) : {w | ∃ s : W.Ω ≃+* W.Ω, ∃ σ : padicAbsGaloisGroup p, (∀ i, s (W.t i) = W.t i) ∧ (∀ c, s (algebraMap (Qb p) _ c) = algebraMap _ _ (σ c)) ∧ s z = w}.Finite := by
  let _ : Algebra ℚ_[p] W.Ω := ((algebraMap (Qb p) W.Ω).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) W.Ω := .of_algebraMap_eq fun _ => rfl
  have tb := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ_[p] (Qb p)).2 W.tb
  refine (finite_conjugates_of_isAlgebraic (tb.isAlgebraic.1 z)).subset ?_
  rintro _ ⟨s, σ, h1, h2, rfl⟩
  refine ⟨s, fun ⟨c, hc⟩ => ?_, rfl⟩
  change s c = c
  induction hc using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h1 i
  | algebraMap r => exact (h2 _).trans (by rw [σ.commutes]; rfl)
  | add x y _ _ a b => rw [map_add, a, b]
  | mul x y _ _ a b => rw [map_mul, a, b]
theorem isClosed_de (x) : IsClosed (W.De x : Set Z.E) := by
  have : (W.De x : Set Z.E) = ⋂ (a : CoordinateIntegralClosure (Qb p) W.t) (b : CoordinateIntegralClosure (Qb p) W.t), (fun e => (W.π e a.1, Z.pr e (x a))) ⁻¹' {q | b.1 = q.1 → x b = q.2} := by
    ext e
    simp only [SetLike.mem_coe, W.de, Set.mem_iInter]
    rfl
  rw [this]
  refine isClosed_iInter fun a => isClosed_iInter fun b => ⟨?_⟩
  exact (((isLocallyConstant_algEquiv_apply₂ a.1).comp_continuous W.con.1).prodMk ((isLocallyConstant_algEquiv_apply₂ (x a)).comp_continuous Z.con.2.2)) _ᶜ
theorem decompositionGroupConj_of_rationalPointProperties : RationalPointProperties → DecompositionGroupConj := by
  intro hP p _ Y Z W x
  have := uncountable_padic_algebraic_closure p
  obtain ⟨P1, P2, P3, -⟩ := hP (Qb p) W.d W.Ω W.t W.tb
  have hA : ∀ e, ∀ a ∈ CoordinateIntegralClosure (Qb p) W.t, W.π e a ∈ CoordinateIntegralClosure (Qb p) W.t := fun e => (P2 (W.π e) (Z.pr e) (action_fixes_coordinate W e) (W.pr e)).1
  have mul : ∀ e e' x y z, MovesPointTo₃ (W.π e) (Z.pr e) x y → MovesPointTo₃ (W.π e') (Z.pr e') y z → MovesPointTo₃ (W.π (e' * e)) (Z.pr (e' * e)) (t := W.t) x z :=
    fun e e' x y z h h' => mv_comp₂ (hA e) h h' (by simp) (by simp)
  have inv : ∀ e x y, MovesPointTo₃ (W.π e) (Z.pr e) x y → MovesPointTo₃ (W.π e⁻¹) (Z.pr e⁻¹) (t := W.t) y x :=
    fun e x y h => mv_symm₂ h (by simp) (by simp)
  refine ⟨⟨isClosed_de W x, ?_, ?_, W.unr x⟩, fun e y h => ?_⟩
  · rintro _ ⟨q, rfl⟩
    have : Z.j q ∈ W.π.ker := W.con.2.2 ▸ ⟨q, rfl⟩
    rw [W.de, MonoidHom.mem_ker.1 this, (Z.inn 1 q).2]
    intro a b e
    rw [Subtype.ext e]; rfl
  · choose pt hpt using P1
    have : ∀ σ : padicAbsGaloisGroup p, ∃ s : W.Ω ≃+* W.Ω, (∀ i, s (W.t i) = W.t i) ∧ (∀ c, s (algebraMap (Qb p) _ c) = algebraMap _ _ (σ c)) ∧ MovesPointTo₃ s σ x (pt (σ ∘ tx x)) := fun σ => by
      obtain ⟨s, h1, h2⟩ := exists_extension_fixing_coordinates W.tb σ.toRingEquiv
      obtain ⟨h3, h4⟩ := P2 s _ h1 h2
      obtain ⟨y, hy, -⟩ := h4 x
      obtain ⟨s', h5, h6⟩ := P3 y (pt (σ ∘ tx x)) (by rw [hpt]; exact funext fun i => hy _ _ (h1 i).symm)
      exact ⟨s.trans s'.toRingEquiv, fun i => by simp [h1, h5], fun c => by simp [h2], mv_comp₂ h3 hy h6 (fun _ => rfl) fun _ => rfl⟩
    choose s h1 h2 h3 using this
    have : ((W.De x).map Z.pr).FiniteIndex := by
      refine finiteIndex_of_finite_range _ (fun σ => (σ ∘ tx x, fun z : W.S => s σ z)) ?_ fun a b e => ?_
      · refine ((Set.Finite.pi' fun i => finite_conjugates_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) (tx x i))).prod (Set.Finite.pi' fun z : W.S => finite_semilinear_orbit W z)).subset ?_
        rintro _ ⟨σ, rfl⟩
        exact ⟨fun i => ⟨σ, σ.commutes, rfl⟩, fun z => ⟨_, σ, h1 σ, h2 σ, rfl⟩⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        obtain ⟨g, g1, g2⟩ := exists_lift_of_semilinear_fixing W ((s b).trans (s a).symm) (a⁻¹ * b) (fun i => by simp [RingEquiv.symm_apply_eq, h1])
          (fun z hz => by simpa [RingEquiv.symm_apply_eq] using (congrFun e2 ⟨z, hz⟩).symm) fun c => by simp [RingEquiv.symm_apply_eq, h2]
        refine ⟨g, (W.de x g).2 ?_, g2⟩
        have := mv_symm₂ (s' := (s a).symm) (σ' := a.symm) (h3 a) (by simp) (by simp)
        rw [e1] at this
        exact mv_comp₂ (P2 _ b.toRingEquiv (h1 b) (h2 b)).1 (h3 b) this g1 fun c => by rw [g2]; rfl
    apply Subgroup.isOpen_of_isClosed_of_finiteIndex
    exact ((isClosed_de W x).isCompact.image Z.con.2.2).isClosed
  · ext a
    rw [Subgroup.mem_map_equiv, W.de, W.de, MulAut.conj_symm_apply]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [mul_assoc]; exact mul _ _ _ _ _ (mul _ _ _ _ _ h k) (inv _ _ _ h)
    · have := mul _ _ _ _ _ (mul _ _ _ _ _ (inv _ _ _ h) k) h
      rwa [show e * (e⁻¹ * a * e * e⁻¹) = a by group] at this
end ProPGrothendieck.SurfaceActionLimitTower.M
