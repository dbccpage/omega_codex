import Gln.AnabelianGeometry.TeichmullerForms.Moduli.ConstantExtension
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Genus

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent.Converse
open IntermediateField Forms.Rigidity Forms.Moduli
open scoped Pointwise

variable {p g : ℕ} {k k' F F' Ω P : Type} [Field k] [Field k'] [Field F] [Algebra k F] [Field F'] [Field Ω]
  [Algebra k' Ω] [Algebra F' Ω] {σ : k →+* k'}

theorem exists_compositum [Algebra.EssFiniteType k F] (J : F →+* Ω)
    (hJ : ∀ c, J (algebraMap k F c) = algebraMap k' Ω (σ c)) (hΩ : Algebra.trdeg k' Ω = 1) {t : F}
    (ht : Transcendental k' (J t)) : ∃ (L : IntermediateField k' Ω) (ε : F →+* L), (∀ b, ε b = J b) ∧
      IsConstantExtension σ ε ∧ IsFunctionField k' L ∧ Algebra.IsAlgebraic L Ω := by
  obtain ⟨S, hS⟩ := fg_top k F
  let L := adjoin k' (J '' S)
  have mem (b : F) : J b ∈ L := by
    refine (Subfield.closure_le (t := L.toSubfield.comap J)).2 ?_ (hS.ge (mem_top (x := b)))
    rintro _ (⟨c, rfl⟩ | h)
    exacts [show J _ ∈ L from hJ c ▸ L.algebraMap_mem _, subset_adjoin _ _ ⟨_, h, rfl⟩]
  have := (trdeg_eq_one_iff_isAlgebraic ht).1 hΩ
  have : Algebra.IsAlgebraic L Ω :=
    inferInstanceAs (Algebra.IsAlgebraic (extendScalars (adjoin_simple_le_iff.2 (mem t))) Ω)
  refine ⟨L, J.codRestrict L mem, fun _ => rfl, ⟨fun c => Subtype.ext (hJ c), lift_injective L ?_⟩,
    (isFunctionField_iff k' L).2 ⟨essFiniteType_iff.2 (fg_adjoin_of_finite (Set.toFinite _)), ?_⟩, this⟩
  · rw [lift_top]
    refine (lift_le _).antisymm ?_
    rw [lift_adjoin, ← Set.range_comp]
    exact adjoin.mono _ _ _ (Set.image_subset_range _ _)
  · rw [← hΩ, ← trdeg_add_eq k' L (A := Ω), trdeg_eq_zero (R := L), add_zero]

theorem exists_restriction {L : Type} [Field L] [Algebra F L] [Normal F L] [Algebra.IsAlgebraic F' Ω]
    (ε : F →+* F') (J : L →+* Ω) (h : ∀ b, algebraMap F' Ω (ε b) = J (algebraMap F L b)) :
    ∃ r : Gal(Ω/F') →* Gal(L/F), Continuous r ∧ ∀ s y, J (r s y) = s (J y) := by
  algebraize [ε, J, J.comp (algebraMap F L)]
  have : IsScalarTower F F' Ω := .of_algebraMap_eq fun b => (h b).symm
  let r : Gal(Ω/F') →* Gal(L/F) := (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom F)
  have hr (s y) : J (r s y) = s (J y) := (s.restrictScalars F).restrictNormal_commutes L y
  refine ⟨r, continuous_of_isOpen_stabilizer r fun y => ?_, hr⟩
  simp only [← J.injective.eq_iff, hr]
  exact stabilizer_isOpen_of_isIntegral (K := F') (J y)

variable [Algebra k' F']

theorem apply_eq_of_isConstantExtension [IsScalarTower k' F' Ω] {ε : F →+* F'} (h : IsConstantExtension σ ε)
    (s : Ω →+* Ω) (hk : ∀ c, s (algebraMap k' Ω c) = algebraMap k' Ω c)
    (hF : ∀ b, s (algebraMap F' Ω (ε b)) = algebraMap F' Ω (ε b)) (a : F') :
    s (algebraMap F' Ω a) = algebraMap F' Ω a :=
  h.mem_subfield ((s.comp (algebraMap F' Ω)).eqLocusField (algebraMap F' Ω))
    (by simpa [← IsScalarTower.algebraMap_apply] using hk) hF a

variable [IsFunctionField k' F']

theorem exists_eq_of_isIntegralElem [IsAlgClosed k] [IsFunctionField k F] {ε : F →+* F'}
    (h : IsConstantExtension σ ε) {a : F'} (ha : ε.IsIntegralElem a) : ∃ b, ε b = a := by
  algebraize [σ, ε, (algebraMap k' F').comp σ]
  have : IsScalarTower k F F' := .of_algebraMap_eq fun c => (h.map_const c).symm
  exact Forms.Prym.ConstantExtension.exists_eq_of_isIntegral k (B := F) h.adjoin_eq ha

variable [Group P] [TopologicalSpace P] (Y : UniversalCover p k P)

theorem killsInertia [IsAlgClosed k'] [IsScalarTower k' F' Ω] [Algebra.IsAlgebraic F' Ω] {J : Y.E →+* Ω}
    (hJ : ∀ c, J (algebraMap k Y.E c) = algebraMap k' Ω (σ c)) {π : Gal(Ω/F') → P}
    (hπ : ∀ s y, J (π s • y) = s (J y)) : KillsInertia k' π := fun w s hs => by
  rw [smul_valuationSubring_eq_iff] at hs
  by_cases top : w.ring.comap J = ⊤
  · have mem (y : Y.E) : J y ∈ w.ring := top.ge (ValuationSubring.mem_top y)
    refine (faithfulSMul_iff (α := Y.E)).1 inferInstance _ fun y => ?_
    have lt : w.ring.valuation (s (J y) - J y) < 1 :=
      Universal.valuation_sub_lt_one F' w (s.toAlgHom.restrictScalars k') hs (mem y)
    rw [← hπ, ← map_sub, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
      ← map_inv₀, map_eq_zero, sub_eq_zero] at lt
    exact lt.resolve_right (· (mem _))
  exact Y.unramified _ top (fun c => by simpa [hJ] using w.algebraMap_mem (σ c)) _
    (smul_valuationSubring_eq_iff.2 fun y => by simpa [hπ] using hs (J y))

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [IsGalois F' Ω] {π : Gal(Ω/F') →ₜ* P}

omit [Algebra k' Ω] in
theorem surjective_of_isConstantExtension [IsAlgClosed k] {ε : Y.F →+* F'} (h : IsConstantExtension σ ε)
    {J : Y.E →+* Ω} (hJ : ∀ b, algebraMap F' Ω (ε b) = J b) (hπ : ∀ s y, J (π s • y) = s (J y)) :
    Function.Surjective π := fun γ => by
  refine Y.mem_of_smul_eq (U := π.toMonoidHom.range) (isCompact_range π.continuous).isClosed fun y hy => ?_
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F') (J y)).2 fun s => by
    rw [← hπ, Y.mem_level.1 hy (π s) ⟨s, rfl⟩]
  obtain ⟨f, monic, root⟩ := Algebra.IsIntegral.isIntegral (R := Y.F) y
  obtain ⟨b, rfl⟩ := exists_eq_of_isIntegralElem h (a := a) ⟨f, monic, (algebraMap F' Ω).injective <| by
    rw [Polynomial.hom_eval₂, ha, show (algebraMap F' Ω).comp ε = J.comp (algebraMap Y.F Y.E) from RingHom.ext hJ,
      ← Polynomial.hom_eval₂, root, map_zero, map_zero]⟩
  exact J.injective ((hJ b).symm.trans ha) ▸ Y.mem_level_top.1 b.2 γ

theorem mem_of_apply_eq_one [RiemannExistence] [IsAlgClosed k'] [CharZero k'] [IsScalarTower k' F' Ω]
    [IsAlgClosed Ω] (hP : IsProSurfaceGroup p (genus k' F') P) (onto : Function.Surjective π)
    (inertia : KillsInertia k' π) (N : OpenNormalSubgroup Gal(Ω/F')) (hN : IsPGroup p (_ ⧸ N.toSubgroup))
    (h : ∀ w : Place k' Ω, MulAction.stabilizer Gal(Ω/F') w.ring ≤ N.toSubgroup) {s : Gal(Ω/F')} (hs : π s = 1) :
    s ∈ N := by
  have : IsAlgClosure F' Ω := ⟨‹_›, inferInstance⟩
  obtain ⟨G, ρ, a, b, hρ, hab, ker⟩ := RiemannExistence.exists_presentation k' F' Ω
  have surface := Genus.bundled hP
  obtain ⟨π₀, -, maximal⟩ := (IsProPresentation.of_isSurfacePresentation p hab).exists_maximalQuotient surface
  have factor (Q : ProfiniteGrp.{0}) (hQ : IsProPGroup p Q) (f : Gal(Ω/F') →ₜ* Q) (hf : KillsInertia k' f) :
      ∃ φ : ProfiniteGrp.of P →ₜ* Q, ∀ s, φ (π₀ (ρ s)) = f s := by
    obtain ⟨f, rfl⟩ := exists_factor_of_ker_le hρ f <| ker.trans_le <|
      Subgroup.topologicalClosure_minimal (t := f.toMonoidHom.ker) _ (iSup_le hf)
        (isClosed_singleton.preimage (map_continuous f))
    exact (maximal Q hQ f).imp fun _ e s => DFunLike.congr_fun e (ρ s)
  obtain ⟨φ, hφ⟩ := factor (.of P) hP.1 π inertia
  obtain ⟨ψ, hψ⟩ := factor (.of (_ ⧸ N.toSubgroup)) (fun _ => hN.to_quotient _)
    ⟨QuotientGroup.mk' _, continuous_quot_mk⟩ fun w s hs => (QuotientGroup.eq_one_iff s).2 (h w hs)
  have one : π₀ (ρ s) = 1 := (map_eq_one_iff φ <| surface.injective_of_surjective surface φ fun γ =>
    let ⟨s, e⟩ := onto γ; ⟨_, (hφ s).trans e⟩).1 ((hφ s).trans hs)
  exact (QuotientGroup.eq_one_iff s).1 ((hψ s).symm.trans ((congrArg ψ one).trans (map_one ψ)))

end MainClauses.AnabelianReciprocity.ProP.Descent.Converse
