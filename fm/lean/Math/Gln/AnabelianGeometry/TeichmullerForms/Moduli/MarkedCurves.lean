import Gln.AnabelianGeometry.TeichmullerForms.Moduli.BaseChange
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Derivations
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Automorphisms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.ProCurve
open Rigidity
open scoped Pointwise

variable {K K' K'' : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field K'] [IsAlgClosed K'] [CharZero K']
  [Field K''] [IsAlgClosed K''] [CharZero K''] {p g : ℕ} {P : ProfiniteGrp.{0}} (X : ProCurve K g P)
  {Y : ProCurve K' g P} {Z : ProCurve K'' g P} {N N' : OpenNormalSubgroup P} {α β : P ≃ₜ* P} {σ : K ≃+* K'}

instance isGaloisGroup : IsGaloisGroup P X.base X.E :=
  have : Nonempty (Place K X.E) := (Place.exists_over X.base.val (Classical.arbitrary _)).nonempty
  ProfiniteGalois.isGaloisGroup_fixedPoints X.free

instance isGalois : IsGalois X.base X.E := ProfiniteGalois.isGalois _ X.isOpen

theorem exists_galoisEquiv : ∃ ψ : P ≃ₜ* (X.E ≃ₐ[X.base] X.E), ∀ γ y, ψ γ y = γ • y :=
  ProfiniteGalois.exists_galoisEquiv _ X.isOpen

theorem exists_smul_eq (ε : X.E ≃+* X.E) (h : ∀ f : X.base, ε f = f) : ∃ γ : P, ∀ y, γ • y = ε y :=
  let ⟨ψ, hψ⟩ := X.exists_galoisEquiv
  ⟨ψ.symm (.ofRingEquiv (f := ε) h), fun y => by rw [← hψ, ψ.apply_symm_apply]; rfl⟩

private theorem forall_deck {Q : Deck N → Prop} : (∀ γ, Q γ) ↔ ∀ γ, Q (Deck.mk N γ) := QuotientGroup.forall_mk

private theorem deck_eq_one {γ : P} : Deck.mk N γ = 1 ↔ γ ∈ N := QuotientGroup.eq_one_iff _

private theorem deck_smul_eq {γ : P} {f : (X.level N).F} : Deck.mk N γ • f = f ↔ γ • X.inclusion N f = X.inclusion N f := by
  rw [← X.inclusion_smul]
  exact (X.inclusion N).injective.eq_iff.symm

omit [IsAlgClosed K] [CharZero K] in
private theorem exists_factor {A B E : Type} [Field A] [Field B] [Field E] [Algebra K A] [Algebra K B] [Algebra K E]
    (i : A →ₐ[K] E) (j : B →ₐ[K] E) (h : ∀ a, i a ∈ j.range) :
    ∃ φ : A →ₐ[K] B, (∀ a, j (φ a) = i a) ∧ ∀ b, b ∈ φ.range ↔ j b ∈ i.range := by
  let e := AlgEquiv.ofInjectiveField j
  have key (a) : j (e.symm.toAlgHom.comp (i.codRestrict _ h) a) = i a := congrArg Subtype.val (e.apply_symm_apply _)
  exact ⟨_, key, fun b => exists_congr fun a => j.injective.eq_iff.symm.trans (key a).congr_left⟩

variable (N) in
theorem exists_algebra_level : ∃ (_ : Algebra X.base (X.level N).F) (_ : IsScalarTower K X.base (X.level N).F),
    IsGaloisGroup (Deck N) X.base (X.level N).F ∧ ∀ f : X.base, X.inclusion N (algebraMap _ _ f) = f := by
  obtain ⟨φ, hφ, range⟩ := exists_factor X.base.val (X.inclusion N) fun f => (X.mem_range_inclusion N).2 fun γ _ => f.2 γ
  let _ := φ.toAlgebra
  refine ⟨_, .of_algHom φ, ProfiniteGalois.isGaloisGroup (X.level N).free fun f => (range f).trans ?_, hφ⟩
  simp [forall_deck, deck_smul_eq]

theorem exists_inclusion_eq (y : X.E) : ∃ N f, X.inclusion N f = y :=
  (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (X.isOpen y) (one_mem _)).imp
    fun N => (X.mem_range_inclusion N).2

theorem exists_transition (h : N' ≤ N) : ∃ φ : (X.level N).F →ₐ[K] (X.level N').F,
    (∀ f, X.inclusion N' (φ f) = X.inclusion N f) ∧ (∀ (γ : Deck N') f, φ (Deck.map h γ • f) = γ • φ f) ∧
      ∀ f, f ∈ φ.range ↔ ∀ γ ∈ (Deck.map h).ker, γ • f = f := by
  obtain ⟨φ, hφ, range⟩ := exists_factor (X.inclusion N) (X.inclusion N') fun f =>
    (X.mem_range_inclusion N').2 fun γ hγ => (X.mem_range_inclusion N).1 ⟨f, rfl⟩ γ (h hγ)
  have map (γ) : Deck.map h (Deck.mk N' γ) = Deck.mk N γ := rfl
  refine ⟨φ, hφ, forall_deck.2 fun γ f => (X.inclusion N').injective ?_, fun f => ?_⟩
  · simp [hφ, map, inclusion_smul]
  · simp only [range, mem_range_inclusion, forall_deck, MonoidHom.mem_ker, map, deck_eq_one, deck_smul_eq]

variable (N) in
theorem isGeneric_level_iff (k : Type) [Field k] [Algebra k K] :
    IsGeneric k K (X.level N).F g ↔ IsGeneric k K X.base g := by
  obtain ⟨_, _, _, -⟩ := X.exists_algebra_level N
  exact isGeneric_iff_of_free (Deck N) (X.level N).free

theorem Induces.refl : X.Induces X (.refl P) (.refl K) := ⟨.refl _, fun _ => rfl, fun _ _ => rfl⟩

variable {X}

theorem Induces.symm (h : X.Induces Y α σ) : Y.Induces X α.symm σ.symm :=
  let ⟨ε, hσ, hα⟩ := h
  ⟨ε.symm, by simp [ε.symm_apply_eq, hσ], by simp [ε.symm_apply_eq, hα]⟩

theorem Induces.trans {τ : K' ≃+* K''} (h : X.Induces Y α σ) (h' : Y.Induces Z β τ) :
    X.Induces Z (α.trans β) (σ.trans τ) :=
  let ⟨ε, hσ, hα⟩ := h
  let ⟨ε', hτ, hβ⟩ := h'
  ⟨ε.trans ε', by simp [hσ, hτ], by simp [hα, hβ]⟩

theorem exists_equivariant (ε : X.E ≃+* Y.E) (e : X.base ≃+* Y.base) (h : ∀ f : X.base, ε f = e f) :
    ∃ α : P ≃ₜ* P, ∀ (γ : P) y, ε (γ • y) = α γ • ε y := by
  choose a ha using fun γ : P => Y.exists_smul_eq (ε.symm.trans ((MulSemiringAction.toRingEquiv P X.E γ).trans ε))
    (e.surjective.forall.2 fun f => by simpa [← h] using f.2 γ)
  choose b hb using fun γ : P => X.exists_smul_eq (ε.trans ((MulSemiringAction.toRingEquiv P Y.E γ).trans ε.symm))
    fun f => by simpa [h, ε.symm_apply_eq] using (e f).2 γ
  have := X.isGaloisGroup.faithful
  have := Y.isGaloisGroup.faithful
  let α : P ≃* P :=
    { toFun := a
      invFun := b
      left_inv γ := eq_of_smul_eq_smul fun y : X.E => by simp [ha, hb]
      right_inv γ := eq_of_smul_eq_smul fun y : Y.E => by simp [ha, hb]
      map_mul' γ δ := eq_of_smul_eq_smul fun y : Y.E => by simp [ha, mul_smul] }
  obtain ⟨ψ, hψ⟩ := Y.exists_galoisEquiv
  have hα : Continuous α.toEquiv := ψ.toHomeomorph.comp_continuous_iff.1 <|
    continuous_of_isOpen_stabilizer (α.trans ψ.toMulEquiv).toMonoidHom fun y => by
      convert X.isOpen (ε.symm y) using 1
      ext γ
      change ψ (a γ) y = y ↔ _
      simp [hψ, ha, ε.eq_symm_apply]
  exact ⟨⟨α, hα, hα.continuous_symm_of_equiv_compact_to_t2⟩, fun γ y => .trans (by simp) (ha γ (ε y)).symm⟩

omit [IsAlgClosed K] [CharZero K] [IsAlgClosed K'] [CharZero K'] in
private theorem exists_restrict {F E F' E' : Type} [Field F] [Field E] [Field F'] [Field E'] [Algebra K F] [Algebra K E]
    [Algebra K' F'] [Algebra K' E'] (i : F →ₐ[K] E) (j : F' →ₐ[K'] E') {ε : E ≃+* E'}
    (hσ : ∀ c, ε (algebraMap K _ c) = algebraMap K' _ (σ c)) (h : ∀ y, y ∈ i.range ↔ ε y ∈ j.range) :
    ∃ e : F ≃+* F', (∀ c, e (algebraMap K _ c) = algebraMap K' _ (σ c)) ∧ ∀ f, j (e f) = ε (i f) := by
  obtain ⟨e, he⟩ : ∃ e : F ≃+* F', ∀ f, j (e f) = ε (i f) :=
    ⟨((AlgEquiv.ofInjectiveField i).toRingEquiv.trans (ε.restrict _ _ h)).trans (AlgEquiv.ofInjectiveField j).symm.toRingEquiv,
      fun _ => congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply _)⟩
  exact ⟨e, fun c => j.injective (by simp [he, hσ]), he⟩

theorem exists_level_ringEquiv {ε : X.E ≃+* Y.E} (hσ : ∀ c, ε (algebraMap K _ c) = algebraMap K' _ (σ c))
    (hα : ∀ (γ : P) y, ε (γ • y) = α γ • ε y) (hN : ∀ γ, γ⁻¹ * α γ ∈ N) :
    ∃ e : (X.level N).F ≃+* (Y.level N).F, (∀ f, Y.inclusion N (e f) = ε (X.inclusion N f)) ∧
      (∀ c, e (algebraMap K _ c) = algebraMap K' _ (σ c)) ∧ ∀ (γ : Deck N) f, e (γ • f) = γ • e f := by
  replace hN (γ) : Deck.mk N (α γ) = Deck.mk N γ := (QuotientGroup.eq.2 (hN γ)).symm
  obtain ⟨e, hK, he⟩ := exists_restrict (X.inclusion N) (Y.inclusion N) hσ fun y => by
    rw [mem_range_inclusion, mem_range_inclusion]
    exact α.toEquiv.forall_congr fun γ => show _ ↔ (α γ ∈ N → α γ • _ = _) by simp [← deck_eq_one, hN, ← hα]
  refine ⟨e, he, hK, forall_deck.2 fun γ f => (Y.inclusion N).injective ?_⟩
  conv_rhs => rw [← hN]
  simp [he, inclusion_smul, hα]

theorem Induces.mapsTo (h : X.Induces Y α σ) (hN : ∀ γ, γ⁻¹ * α γ ∈ N) :
    (X.level N).MapsTo (σ : K →+* K') (Y.level N) :=
  let ⟨_, hσ, hα⟩ := h
  (GaloisCurve.mapsTo_equiv_iff σ).2 ((exists_level_ringEquiv hσ hα hN).imp fun _ => And.right)

theorem mapsTo_of_le (hN : N' ≤ N) (h : (X.level N').MapsTo (σ : K →+* K') (Y.level N')) :
    (X.level N).MapsTo (σ : K →+* K') (Y.level N) := by
  obtain ⟨ε, hσ, hG⟩ := (GaloisCurve.mapsTo_equiv_iff σ).1 h
  obtain ⟨i, -, hi, ri⟩ := X.exists_transition hN
  obtain ⟨j, -, hj, rj⟩ := Y.exists_transition hN
  obtain ⟨e, hK, he⟩ := exists_restrict i j hσ fun y => by simp only [ri, rj, ← hG, ε.injective.eq_iff]
  refine (GaloisCurve.mapsTo_equiv_iff σ).2 ⟨e, hK, forall_deck.2 fun γ f => j.injective ?_⟩
  simp [show Deck.mk N γ = Deck.map hN (Deck.mk N' γ) from rfl, he, hi, hj, hG]

private theorem exists_algEquiv_comp {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E] [Normal F E]
    (i j : L →ₐ[F] E) : ∃ τ : E ≃ₐ[F] E, ∀ f, τ (i f) = j f :=
  let _ := i.toAlgebra
  ⟨.ofBijective (j.liftNormal E) (AlgHom.normal_bijective ..), j.liftNormal_commutes E⟩

private theorem exists_genus_eq {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E] [IsFunctionField K F]
    (e : F ≃ₐ[K] E) : ∃ _ : IsFunctionField K E, genus K E = genus K F :=
  have : IsFunctionField K E := (isFunctionField_iff K E).2 <| ((isFunctionField_iff K F).1 ‹_›).imp
    (Algebra.EssFiniteType.iff_of_algEquiv e).1 e.symm.trdeg_eq.trans
  ⟨this, (IsConstantExtension.of_surjective (σ := .id K) (ε := e.toRingHom) e.commutes e.surjective).genus_eq⟩

private theorem exists_of_galoisGroup {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E] [Algebra F E]
    [IsScalarTower K F E] [IsFunctionField K F] [IsGalois F E] (hF : genus K F = g) (h : IsUnramifiedCover K F E)
    (ψ : P →ₜ* (E ≃ₐ[F] E)) (hψ : Function.Bijective ψ) : ∃ X : ProCurve K g P, Nonempty (F ≃ₐ[K] X.base) := by
  let _ : MulSemiringAction P E := .compHom E ψ.toMonoidHom
  have galois : IsGaloisGroup P F E := .of_mulEquiv (.ofBijective ψ hψ) fun _ _ => rfl
  have := smulCommClass_constants K F E P
  let e : F ≃ₐ[K] (FixedPoints.intermediateField P : IntermediateField K E) :=
    (IsScalarTower.toAlgHom K F E).equivFieldRange.trans <| IntermediateField.equivOfEq <|
      le_antisymm (fun _ ⟨f, hf⟩ γ => hf ▸ smul_algebraMap γ f) galois.isInvariant.isInvariant
  obtain ⟨_, genus⟩ := exists_genus_eq e
  exact ⟨⟨E, fun y => (stabilizer_isOpen_of_isIntegral y).preimage (map_continuous ψ),
    fun v γ hγ => (map_eq_one_iff ψ hψ.1).1 (h v (ψ γ) hγ), genus.trans hF⟩, ⟨e⟩⟩

variable [RiemannExistence] (hP : IsProSurfaceGroup p g P)
include hP

private theorem exists_proPFundamentalGroup {F : Type} [Field F] [Algebra K F] [IsFunctionField K F] (hF : genus K F = g) :
    ∃ π : AnabelianReciprocityLaw.GaloisGroup F →ₜ* P, Function.Surjective π ∧ KillsInertia K π ∧
      ∀ Q : ProfiniteGrp.{0}, IsProPGroup p Q → ∀ f : AnabelianReciprocityLaw.GaloisGroup F →ₜ* Q,
        KillsInertia K f → ∃ f' : P →ₜ* Q, f'.comp π = f := by
  obtain ⟨G, ρ, a, b, hρ, hab, inertia, factor⟩ := exists_fundamentalGroup K F
  obtain ⟨π, hπ, maximal⟩ := (IsProPresentation.of_isSurfacePresentation p hab).exists_maximalQuotient (hF ▸ hP)
  refine ⟨π.comp ρ, hπ.comp hρ, fun w σ h => by simp [inertia w σ h], fun Q hQ f hf => ?_⟩
  obtain ⟨f, rfl⟩ := factor Q f hf
  obtain ⟨f, rfl⟩ := maximal Q hQ f
  exact ⟨f, rfl⟩

variable (K) in
theorem exists_base_equiv (F : Type) [Field F] [Algebra K F] [IsFunctionField K F] (hF : genus K F = g) :
    ∃ X : ProCurve K g P, Nonempty (F ≃ₐ[K] X.base) := by
  have := Algebra.charZero_of_charZero K F
  obtain ⟨π, hπ, inertia, -⟩ := exists_proPFundamentalGroup hP hF
  let H : ClosedSubgroup (AnabelianReciprocityLaw.GaloisGroup F) := ⟨π.toMonoidHom.ker, isClosed_singleton.preimage (map_continuous π)⟩
  have : H.Normal := π.toMonoidHom.normal_ker
  let E := IntermediateField.fixedField H.1
  have hker : (AlgEquiv.restrictNormalHom E).ker = H.1 :=
    E.restrictNormalHom_ker.trans (InfiniteGalois.fixingSubgroup_fixedField H)
  obtain ⟨ψ, hψ⟩ := exists_factor_of_ker_le hπ ⟨_, InfiniteGalois.restrictNormalHom_continuous E⟩ hker.ge
  replace hψ : ∀ σ, ψ (π σ) = AlgEquiv.restrictNormalHom E σ := DFunLike.congr_fun hψ
  exact exists_of_galoisGroup hF (isUnramifiedCover_of_fixed E fun w σ h _ hy => hy ⟨σ, inertia w σ h⟩) ψ
    ⟨(injective_iff_map_eq_one ψ).2 (hπ.forall.2 fun σ h => hker.le ((hψ σ).symm.trans h)),
      (AlgEquiv.restrictNormalHom_surjective _).forall.2 fun σ => ⟨_, hψ σ⟩⟩

variable (X) in
theorem exists_algHom_of_isProPGroup {F : Type} [Field F] [Algebra K F] (e : F ≃ₐ[K] X.base) (L : Type) [Field L]
    [Algebra K L] [Algebra F L] [IsScalarTower K F L] [IsGalois F L] (hL : IsProPGroup p (L ≃ₐ[F] L))
    (h : IsUnramifiedCover K F L) : ∃ j : L →ₐ[K] X.E, ∀ f, j (algebraMap F L f) = e f := by
  have := Algebra.charZero_of_charZero K F
  obtain ⟨_, hF⟩ := exists_genus_eq e.symm
  obtain ⟨π, -, -, factor⟩ := exists_proPFundamentalGroup hP (hF.trans X.genus_eq)
  let _ := (X.base.val.comp e.toAlgHom).toAlgebra
  have : IsGaloisGroup P F X.E := .of_ringEquiv P X.base F X.E e.symm fun f => congrArg Subtype.val (e.apply_symm_apply f)
  have := ProfiniteGalois.isGalois F X.isOpen
  obtain ⟨ψ, -⟩ := ProfiniteGalois.exists_galoisEquiv F X.isOpen
  let i : X.E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let j : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  obtain ⟨r, onto, hi, hr⟩ := exists_galoisRestriction K i
  obtain ⟨s, -, hj, hs⟩ := exists_galoisRestriction K j
  obtain ⟨r, rfl⟩ := factor (.of _) (IsProPGroup.of_surjective (H := X.E ≃ₐ[F] X.E) hP.1 ψ ψ.surjective) r
    (hr _ (ProfiniteGalois.isUnramifiedCover F X.isOpen X.free))
  obtain ⟨s, rfl⟩ := factor (.of _) hL s (hs _ h)
  have injective : Function.Injective r := .of_comp (f := ψ.symm) <| hP.injective_of_surjective hP
    (.comp ⟨ψ.symm.toMonoidHom, ψ.symm.continuous⟩ r) (ψ.symm.surjective.comp (.of_comp (g := π) onto))
  obtain ⟨φ, -⟩ := exists_factor j i fun y => by
    refine (InfiniteGalois.fixedField_fixingSubgroup i.fieldRange).le fun ⟨σ, hσ⟩ => ?_
    have : π σ = 1 := (map_eq_one_iff r injective).1 <| AlgEquiv.ext fun x => i.injective ((hi σ x).trans (hσ ⟨_, x, rfl⟩))
    simpa [this] using (hj σ y).symm
  exact ⟨φ.restrictScalars K, φ.commutes⟩

variable (X) in
theorem exists_algHom_galoisCurve {G : Type} [Group G] [Finite G] (hG : IsPGroup p G) (C : GaloisCurve K g G)
    (e : (FixedPoints.intermediateField G : IntermediateField K C.F) ≃ₐ[K] X.base) :
    ∃ (j : C.F →ₐ[K] X.E) (π : P →* G), (∀ f, j f.1 = (e f).1) ∧ Function.Surjective π ∧ IsLocallyConstant π ∧
      (∀ γ f, j (π γ • f) = γ • j f) ∧ ∀ y, y ∈ j.range ↔ ∀ γ ∈ π.ker, γ • y = y := by
  have := ProfiniteGalois.isGaloisGroup_fixedPoints C.free
  generalize (FixedPoints.intermediateField G : IntermediateField K C.F) = F at *
  have := IsGaloisGroup.isGalois G F C.F
  let χ := IsGaloisGroup.mulEquivAlgEquiv G F C.F
  obtain ⟨j, hj⟩ := X.exists_algHom_of_isProPGroup hP e C.F (fun _ => (hG.of_equiv χ).to_quotient _)
    (killsInertia_of_mulEquiv χ (fun _ _ => rfl) (by simpa using C.free))
  let _ := (X.base.val.comp e.toAlgHom).toAlgebra
  have : IsGaloisGroup P F X.E := .of_ringEquiv P X.base F X.E e.symm fun f => congrArg Subtype.val (e.apply_symm_apply f)
  have := ProfiniteGalois.isGalois F X.isOpen
  have := IsGaloisGroup.finiteDimensional G F C.F
  obtain ⟨ψ, hψ⟩ := ProfiniteGalois.exists_galoisEquiv F X.isOpen
  let i : C.F →ₐ[F] X.E := ⟨j, hj⟩
  obtain ⟨r, onto, hr, -⟩ := exists_galoisRestriction K i
  let π : P →* G := χ.symm.toMonoidHom.comp (r.toMonoidHom.comp ψ.toMonoidHom)
  have hπ (γ f) : j (π γ • f) = γ • j f := congr(j ($(χ.apply_symm_apply (r (ψ γ))) f)).trans ((hr _ f).trans (hψ γ _))
  refine ⟨j, π, hj, χ.symm.surjective.comp (onto.comp ψ.surjective),
    (IsLocallyConstant.of_discrete χ.symm).comp_continuous (r.continuous.comp ψ.continuous), hπ, fun y => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨f, rfl⟩ γ (hγ : π γ = 1)
    simpa [hγ] using (hπ γ f).symm
  · refine (InfiniteGalois.fixedField_fixingSubgroup i.fieldRange).le fun ⟨σ, hσ⟩ => ?_
    obtain ⟨γ, rfl⟩ := ψ.surjective σ
    exact (hψ γ y).trans <| h γ <| χ.symm.map_eq_one_iff.2 <|
      AlgEquiv.ext fun f => i.injective ((hr _ f).trans (hσ ⟨_, f, rfl⟩))

private theorem exists_ringHom (e : X.base ≃+* Y.base) (he : ∀ c, e (algebraMap K _ c) = algebraMap K' _ (σ c)) :
    ∃ φ : Y.E →+* X.E, ∀ f : X.base, φ (e f) = f := by
  let _ := ((algebraMap Y.base Y.E).comp e.toRingHom).toAlgebra
  let _ := ((algebraMap K' Y.E).comp σ.toRingHom).toAlgebra
  have : IsScalarTower K X.base Y.E := .of_algebraMap_eq fun c => congrArg Subtype.val (he c).symm
  have : IsGaloisGroup P X.base Y.E :=
    .of_ringEquiv P Y.base X.base Y.E e.symm fun f => congrArg Subtype.val (e.apply_symm_apply f)
  have := ProfiniteGalois.isGalois X.base Y.isOpen
  obtain ⟨ψ, -⟩ := ProfiniteGalois.exists_galoisEquiv X.base Y.isOpen
  obtain ⟨j, hj⟩ := X.exists_algHom_of_isProPGroup hP .refl Y.E (.of_surjective hP.1 ψ ψ.surjective) <|
    ProfiniteGalois.isUnramifiedCover _ Y.isOpen fun v => Y.free ⟨v.ring, v.ne_top, σ.surjective.forall.2 v.algebraMap_mem⟩
  exact ⟨j, hj⟩

theorem exists_lift (e : X.base ≃+* Y.base) (he : ∀ c, e (algebraMap K _ c) = algebraMap K' _ (σ c)) :
    ∃ (α : P ≃ₜ* P) (ε : X.E ≃+* Y.E), (∀ f : X.base, ε f = e f) ∧ ∀ (γ : P) y, ε (γ • y) = α γ • ε y := by
  obtain ⟨φ', hφ'⟩ := exists_ringHom hP e he
  obtain ⟨φ, hφ⟩ := exists_ringHom (σ := σ.symm) hP e.symm fun c => by rw [e.symm_apply_eq, he, σ.apply_symm_apply]
  replace hφ (f : X.base) : φ f = e f := by simpa using hφ (e f)
  have : Function.Bijective (φ ∘ φ') := Algebra.IsAlgebraic.algHom_bijective (K := Y.base)
    ⟨φ.comp φ', e.surjective.forall.2 fun f => (congrArg φ (hφ' f)).trans (hφ f)⟩
  exact (exists_equivariant (.ofBijective φ ⟨φ.injective, this.2.of_comp⟩) e hφ).imp fun _ hα => ⟨_, by exact hφ, hα⟩

theorem mapsTo_iff : (X.level N).MapsTo (σ : K →+* K') (Y.level N) ↔
    ∃ α, X.Induces Y α σ ∧ ∀ γ, γ⁻¹ * α γ ∈ N := by
  refine ⟨fun h => ?_, fun ⟨_, h, hN⟩ => h.mapsTo hN⟩
  obtain ⟨θ, hσ, hG⟩ := (GaloisCurve.mapsTo_equiv_iff σ).1 h
  obtain ⟨_, _, galX, hX⟩ := X.exists_algebra_level N
  obtain ⟨_, _, galY, hY⟩ := Y.exists_algebra_level N
  obtain ⟨e, hK, he⟩ := exists_restrict (IsScalarTower.toAlgHom K X.base _) (IsScalarTower.toAlgHom K' Y.base _) hσ
    fun y => ⟨fun ⟨f, hf⟩ => galY.isInvariant.isInvariant _ fun γ => by rw [← hG, ← hf]; exact congrArg θ (smul_algebraMap γ f),
      fun ⟨f, hf⟩ => galX.isInvariant.isInvariant _ fun γ => θ.injective (by rw [hG, ← hf]; exact smul_algebraMap γ f)⟩
  replace he (f : X.base) : Y.inclusion N (θ (algebraMap _ _ f)) = e f := (congrArg _ (he f).symm).trans (hY _)
  obtain ⟨ε, hε⟩ : ∃ ε : X.E ≃+* Y.E, ∀ f, ε (X.inclusion N f) = Y.inclusion N (θ f) := by
    obtain ⟨-, ε, hε, -⟩ := exists_lift hP e hK
    obtain ⟨τ, hτ⟩ := exists_algEquiv_comp (F := X.base) ⟨(X.inclusion N).toRingHom, hX⟩
      ⟨ε.symm.toRingHom.comp ((Y.inclusion N).toRingHom.comp θ.toRingHom), fun f => ε.symm_apply_eq.2 ((he f).trans (hε f).symm)⟩
    exact ⟨τ.toRingEquiv.trans ε, fun f => ε.eq_symm_apply.1 (hτ f)⟩
  obtain ⟨α, hα⟩ := exists_equivariant ε e fun f => by rw [← hX, hε, he]
  refine ⟨α, ⟨ε, fun c => by simpa [hσ] using hε (algebraMap K _ c), hα⟩, fun γ => QuotientGroup.eq.1 ?_⟩
  refine galY.faithful.eq_of_smul_eq_smul (m₁ := Deck.mk N γ) (m₂ := Deck.mk N (α γ)) (θ.surjective.forall.2 fun f => ?_)
  exact (Y.inclusion N).injective (by simpa only [← inclusion_smul, hε, hG] using! hα γ (X.inclusion N f))

variable (X) in
theorem exists_rigid_level [Fact p.Prime] (hg : 2 ≤ g) : ∃ N : OpenNormalSubgroup P, ∀ α, X.Induces X α (.refl _) →
    (∀ γ, γ⁻¹ * α γ ∈ N) → ∃ δ : P, ∀ γ, α γ = δ * γ * δ⁻¹ := by
  obtain ⟨f, hc, hf⟩ := hP.exists_homology 2
  obtain ⟨N, f, hf⟩ : ∃ (N : OpenNormalSubgroup P) (f : Deck N →* Multiplicative (Fin (2 * genus K X.base) → ZMod (p ^ 2))),
      Function.Surjective f := by
    rw [X.genus_eq]
    exact ⟨⟨⟨f.ker, hc {1}⟩, f.normal_ker⟩, QuotientGroup.kerLift f, .of_comp (g := QuotientGroup.mk) hf⟩
  refine ⟨N, fun α ⟨ε, hσ, hα⟩ hN => ?_⟩
  obtain ⟨e, he, hK, hG⟩ := exists_level_ringEquiv hσ hα hN
  obtain ⟨_, _, _, hX⟩ := X.exists_algebra_level N
  obtain ⟨δ, hδ⟩ := X.exists_smul_eq ε fun y => by
    rw [← hX, ← he]
    exact congrArg _ (apply_algebraMap_of_commute (hg.trans X.genus_eq.ge) (X.level N).free f hf (.ofRingEquiv hK) hG y)
  exact ⟨δ, fun γ => eq_mul_inv_of_mul_eq (X.isGaloisGroup.faithful.eq_of_smul_eq_smul fun y => by simp only [mul_smul, hδ, hα])⟩

theorem induces_refl_iff [Fact p.Prime] (hg : 2 ≤ g) :
    X.Induces Y (.refl P) σ ↔ ∀ N, (X.level N).MapsTo (σ : K →+* K') (Y.level N) := by
  refine ⟨fun h N => h.mapsTo (by simp), fun h => ?_⟩
  obtain ⟨N₀, rigid⟩ := Y.exists_rigid_level hP hg
  have : Nonempty (OpenNormalSubgroup P) := ⟨N₀⟩
  obtain ⟨α, hα, h₀⟩ := (mapsTo_iff hP).1 (h N₀)
  let S (N : OpenNormalSubgroup P) : Set P := ⋂ γ, {δ | γ⁻¹ * (δ * α γ * δ⁻¹) ∈ N}
  have closed (N) : IsClosed (S N) := isClosed_iInter fun γ => N.isClosed.preimage (by fun_prop)
  have nonempty (N) : (S N).Nonempty := by
    obtain ⟨β, hβ, hN⟩ := (mapsTo_iff hP).1 (h (N₀ ⊓ N))
    obtain ⟨δ, hδ⟩ := rigid _ (σ.symm_trans_self ▸ hα.symm.trans hβ) <| (EquivLike.surjective α).forall.2 fun γ => by
      simpa [mul_assoc] using mul_mem (inv_mem (h₀ γ)) (show _ ∈ N₀ from (hN γ).1)
    exact ⟨δ, Set.mem_iInter.2 fun γ => by simpa [← hδ] using (show _ ∈ N from (hN γ).2)⟩
  obtain ⟨δ, hδ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (Monotone.directed_ge fun _ _ h => Set.iInter_mono fun _ _ hδ => SetLike.le_def.1 h hδ) nonempty
    (fun N => (closed N).isCompact) closed
  have conj (γ) : γ * δ = δ * α γ :=
    mul_eq_of_eq_mul_inv (eq_of_forall_mk_eq fun N => QuotientGroup.eq.2 (Set.mem_iInter₂.1 hδ N γ))
  obtain ⟨ε, hσ, hα⟩ := hα
  exact ⟨ε.trans (MulSemiringAction.toRingEquiv P Y.E δ), by simp [hσ], by simp [hα, smul_smul, conj]⟩

end ProCurve

theorem GaloisCurve.exists_quotient {K G G' : Type} [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ} [Group G] [Group G']
    [Finite G'] (C' : GaloisCurve K g G') {π : G' →* G} (hπ : Function.Surjective π) :
    ∃ (C : GaloisCurve K g G) (j : C.F →ₐ[K] C'.F), (∀ γ f, j (π γ • f) = γ • j f) ∧
      ∀ y, y ∈ j.range ↔ ∀ γ ∈ π.ker, γ • y = y := by
  let _ : TopologicalSpace G' := ⊥
  have : DiscreteTopology G' := ⟨rfl⟩
  have := Finite.of_surjective π hπ
  obtain ⟨F, _⟩ : ∃ F : IntermediateField K C'.F, IsGaloisGroup G' F C'.F :=
    ⟨_, ProfiniteGalois.isGaloisGroup_fixedPoints C'.free⟩
  have := IsGaloisGroup.isGalois G' F C'.F
  have := Rigidity.IsFunctionField.of_isAlgebraic K F C'.F
  refine ProfiniteGalois.exists_galoisCurve F (fun _ => isOpen_discrete _) C'.free ?_ hπ (isClosed_discrete _)
  simpa [Nat.card_pos.ne'] using (ProfiniteGalois.genus_of_free F C'.free).symm.trans C'.genus_eq

end MainClauses.AnabelianReciprocity.Forms.Moduli
