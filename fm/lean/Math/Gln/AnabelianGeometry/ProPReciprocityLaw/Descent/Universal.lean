import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Levels
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Hilbert90

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology Forms.Rigidity IntermediateField
open scoped Pointwise

namespace Descent.Universal

theorem isEquiv_comap {E Ω Γ : Type} [Field E] [Field Ω] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation E Γ) (W : ValuationSubring Ω) (j : E →+* Ω) (h : ∀ x, v x ≤ 1 ↔ j x ∈ W) :
    v.IsEquiv (W.valuation.comap j) :=
  Valuation.isEquiv_of_val_le_one fun x => (h x).trans (W.valuation_le_one_iff _).symm

theorem isGalois_of_isAlgClosure (F E Ω : Type) [Field F] [CharZero F] [Field E] [Field Ω] [Algebra F E]
    [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω] [Algebra.IsAlgebraic F E] [IsAlgClosure E Ω] :
    IsGalois F Ω :=
  have : IsAlgClosure F Ω := ⟨IsAlgClosure.isAlgClosed E, .trans F E Ω⟩
  inferInstance

theorem exists_character {p : ℕ} [hp : Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {Q : Type} [Group Q] [Finite Q] [Nontrivial Q] (hQ : IsPGroup p Q) :
    ∃ χ : Q →* k, (∀ x, χ x ^ p = 1) ∧ ∃ x, χ x ≠ 1 := by
  obtain ⟨n, pos, hn⟩ := hQ.nontrivial_iff_card.1 ‹_›
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := Q) p (hn ▸ pow_dvd_pow p (n.sub_le 1))
  have index : H.index = p := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H)) <| by
    rw [H.card_mul_index, hH, hn, pow_sub_one_mul pos.ne']
  have := H.normal_of_index_eq_minFac_card (by rw [index, hn, hp.1.pow_minFac pos.ne'])
  let e : Q ⧸ H ≃* rootsOfUnity p k :=
    mulEquivOfPrimeCardEq index (HasEnoughRootsOfUnity.natCard_rootsOfUnity k p)
  obtain ⟨x, hx⟩ := SetLike.exists_not_mem_of_ne_top H fun h => hp.1.ne_one (by simp [← index, h])
  exact ⟨((Units.coeHom k).comp (Subgroup.subtype _)).comp (e.toMonoidHom.comp (QuotientGroup.mk' H)),
    fun x => (mem_rootsOfUnity' _ _).1 (e x).2, x, by simpa using hx⟩

variable {k : Type} (F : Type) {Ω : Type} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω]
  [Algebra F Ω] [IsScalarTower k F Ω]

variable (k Ω) in
def inertia : Subgroup Gal(Ω/F) := ⨆ w : Place k Ω, MulAction.stabilizer Gal(Ω/F) w.ring

instance normal_inertia : (inertia k F Ω).Normal := by
  suffices ∀ σ, inertia k F Ω ≤ (inertia k F Ω).comap (MulAut.conj σ).toMonoidHom from
    ⟨fun _ h σ => this σ h⟩
  refine fun σ => iSup_le fun w δ hδ => ?_
  obtain ⟨w', h⟩ := w.exists_over (σ.toAlgHom.restrictScalars k)
  have : σ • w.ring = w'.ring := smul_valuationSubring_eq_iff.2 fun x => (h x).symm
  exact Subgroup.mem_comap.2 (Subgroup.mem_iSup_of_mem w' (by simpa [← this, mul_smul] using hδ))

variable [IsAlgClosed k] [IsFunctionField k F]

include F in
theorem exists_value [Algebra.IsAlgebraic F Ω] (w : Place k Ω) {y : Ω} (hy : y ∈ w.ring) :
    ∃ c : k, w.ring.valuation (y - algebraMap k Ω c) < 1 := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) y)
  have := IsFunctionField.of_finite k F F⟮y⟯
  have : IsScalarTower k F⟮y⟯ Ω := .to₁₃₄ k F _ Ω
  let v := w.under F⟮y⟯
  obtain ⟨c, hc, -⟩ := v.existsUnique_value (f := AdjoinSimple.gen F y) hy
  exact ⟨c, (isEquiv_comap v.valuation w.ring (algebraMap _ Ω)
    fun _ => v.valuation_le_one_iff).lt_one_iff_lt_one.1 hc⟩

include F in
theorem valuation_sub_lt_one [Algebra.IsAlgebraic F Ω] (w : Place k Ω) (σ : Ω →ₐ[k] Ω)
    (hσ : ∀ y, y ∈ w.ring ↔ σ y ∈ w.ring) {y : Ω} (hy : y ∈ w.ring) : w.ring.valuation (σ y - y) < 1 := by
  obtain ⟨c, hc⟩ := exists_value F w hy
  have := (isEquiv_comap w.ring.valuation w.ring σ.toRingHom
    fun x => (w.ring.valuation_le_one_iff x).trans (hσ x)).lt_one_iff_lt_one.1 hc
  simpa using w.ring.valuation.map_sub_lt this hc

theorem exists_valuation_eq [IsGalois F Ω] {b : Ω}
    (hb : ∀ (w : Place k Ω) (σ : Gal(Ω/F)), σ • w.ring = w.ring → σ b = b) (w : Place k Ω) :
    ∃ u : F, w.ring.valuation b = w.ring.valuation (algebraMap F Ω u) := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) b)
  obtain ⟨M, _, _, mem, le⟩ : ∃ M : IntermediateField F Ω, FiniteDimensional F M ∧ IsGalois F M ∧
      b ∈ M ∧ M ≤ fixedField (inertia k F Ω) :=
    ⟨normalClosure F F⟮b⟯ Ω, inferInstance, inferInstance, le_normalClosure _ (mem_adjoin_simple_self F b),
      normalClosure_le_iff_of_normal.2 <| adjoin_simple_le_iff.2 fun σ =>
        (iSup_le hb : inertia k F Ω ≤ MulAction.stabilizer _ b) σ.2⟩
  have := IsFunctionField.of_finite k F M
  have : IsScalarTower k M Ω := .to₁₃₄ k F _ Ω
  let v := w.under M
  have unramified := isUnramifiedCover_of_fixed (k := k) M
    (fun w σ h y hy => le hy ⟨σ, Subgroup.mem_iSup_of_mem w h⟩) v
  obtain ⟨t, ht⟩ := (v.comap (IsScalarTower.toAlgHom k F M)).exists_ord_eq_one
  have order : v.ord (algebraMap F M t) = 1 := by
    rw [Place.ord_algebraMap_eq_mul, ht, ramificationIndex_eq_card_stabilizer Gal(M/F),
      Subgroup.card_eq_one.2 ((Subgroup.eq_bot_iff_forall _).2 unramified)]
    rfl
  obtain rfl | b0 := eq_or_ne b 0
  · exact ⟨0, by simp⟩
  have : v.valuation ⟨b, mem⟩ = v.valuation (algebraMap F M (t ^ v.ord ⟨b, mem⟩)) := by
    rw [map_zpow₀, v.valuation_eq_exp (zpow_ne_zero _ (v.ne_zero_of_ord_ne_zero (order ▸ one_ne_zero))),
      v.ord_zpow, order, mul_one]
    exact v.valuation_eq_exp (Subtype.coe_ne_coe.1 b0)
  exact ⟨_, (isEquiv_comap v.valuation w.ring (algebraMap _ Ω) fun _ => v.valuation_le_one_iff).eq_iff.1 this⟩

end Descent.Universal

namespace UniversalCover
open Descent
variable {p : ℕ} [Fact p.Prime] {k k' P P' : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field k']
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] (X : UniversalCover p k P)

section
variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra X.E Ω] [IsScalarTower k X.E Ω]

theorem character_eq_one [IsAlgClosure X.E Ω] (χ : Gal(Ω/X.E) →* k) (hχ : IsLocallyConstant χ)
    (pow : ∀ σ, χ σ ^ p = 1) (h : KillsInertia k χ) (σ : Gal(Ω/X.E)) : χ σ = 1 := by
  have : IsScalarTower k X.F Ω := .to₁₂₄ k X.F X.E Ω
  have := Universal.isGalois_of_isAlgClosure X.F X.E Ω
  have constant (σ : Gal(Ω/X.E)) (c : k) : σ (algebraMap k Ω c) = algebraMap k Ω c :=
    (σ.restrictScalars k).commutes c
  obtain ⟨b, b0, hb⟩ := exists_coboundary (fun σ => algebraMap k Ω (χ σ)) (by simp [constant, mul_comm])
    ((hχ.eventually_eq 1).mono fun σ h => by simp [h])
  obtain ⟨f, hf⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := X.E) (b ^ p)).2 fun σ => by
    rw [map_pow, ← congr($(hb σ) ^ p), mul_pow, ← map_pow (algebraMap k Ω), pow, map_one, mul_one]
  obtain ⟨r, -, hr, inertia⟩ := exists_galoisRestriction k (IsScalarTower.toAlgHom X.F X.E Ω)
  have fixed (w : Place k Ω) (σ : Gal(Ω/X.F)) (hσ : σ • w.ring = w.ring) : σ b = b := by
    have : r σ = 1 := inertia _ (X.isUnramifiedCover X.F) w σ hσ
    let τ : Gal(Ω/X.E) := .ofRingEquiv (f := σ.toRingEquiv) fun y => by simpa [this] using (hr σ y).symm
    change τ b = b
    simpa [h w τ hσ] using hb τ
  obtain ⟨u, rfl⟩ := X.exists_root f fun V hV hc => by
    obtain ⟨w, hw⟩ := Place.exists_over (IsScalarTower.toAlgHom k X.E Ω) ⟨V, hV, hc⟩
    obtain ⟨u, hu⟩ := Universal.exists_valuation_eq X.F fixed w
    use u
    rw [← map_pow, (Universal.isEquiv_comap V.valuation w.ring (algebraMap X.E Ω)
      fun x => (V.valuation_le_one_iff x).trans (hw x).symm).eq_iff]
    simp only [Valuation.comap_apply, hf, map_pow, hu]
    rfl
  obtain ⟨c, hc⟩ : algebraMap X.E Ω u / b ∈ Set.range (algebraMap k Ω) := by
    by_contra hc
    refine transcendental_iff_notMem_range.2 hc (.of_pow (Fact.out : p.Prime).pos ?_)
    rw [div_pow, ← map_pow, hf, div_self (pow_ne_zero p b0)]
    exact isAlgebraic_one
  have u0 : algebraMap X.E Ω u ≠ 0 :=
    ne_zero_pow (Fact.out : p.Prime).ne_zero (by rw [← map_pow, hf]; exact pow_ne_zero p b0)
  have : σ b = b := by rw [← div_div_cancel₀ (b := b) u0, ← hc, map_div₀, constant, σ.commutes]
  simpa [this, b0] using hb σ

theorem eq_one_of_killsInertia [Normal X.E Ω] {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q)
    (f : Gal(Ω/X.E) →* Q) (hf : IsLocallyConstant f) (h : KillsInertia k f) (σ : Gal(Ω/X.E)) : f σ = 1 := by
  by_contra hσ
  have : Nontrivial f.range := ⟨⟨_, σ, rfl⟩, 1, Subtype.coe_ne_coe.1 hσ⟩
  obtain ⟨χ, pow, x, hx⟩ := Universal.exists_character k (hQ.to_subgroup f.range)
  obtain ⟨r, onto, -, inertia⟩ :=
    exists_galoisRestriction k (IsAlgClosed.lift : Ω →ₐ[X.E] AlgebraicClosure X.E)
  obtain ⟨τ, rfl⟩ := f.rangeRestrict_surjective.comp onto x
  exact hx <| X.character_eq_one ((χ.comp f.rangeRestrict).comp r.toMonoidHom)
    (((IsLocallyConstant.desc f.rangeRestrict Subtype.val hf Subtype.val_injective).comp χ).comp_continuous
      (map_continuous r)) (fun _ => pow _)
    (inertia (χ ∘ f.rangeRestrict) fun w σ hσ => (congrArg χ (Subtype.ext (h w σ hσ))).trans χ.map_one) τ

theorem mem_of_stabilizer_le [IsGalois X.E Ω] (N : OpenNormalSubgroup Gal(Ω/X.E))
    (hN : IsPGroup p (Gal(Ω/X.E) ⧸ N.toSubgroup))
    (h : ∀ w : Place k Ω, MulAction.stabilizer Gal(Ω/X.E) w.ring ≤ N.toSubgroup) (σ : Gal(Ω/X.E)) : σ ∈ N :=
  (QuotientGroup.eq_one_iff σ).1 <| X.eq_one_of_killsInertia hN _ (isLocallyConstant_mk N)
    (fun w σ hσ => (QuotientGroup.eq_one_iff σ).2 (h w hσ)) σ

variable (Ω) in
theorem exists_projection (F : Type) [Field F] [Algebra k F] [Algebra F X.E] [IsScalarTower k F X.E]
    [IsGaloisGroup P F X.E] [Algebra F Ω] [IsScalarTower F X.E Ω] [Normal F Ω] :
    ∃ π : Gal(Ω/F) →ₜ* P, Function.Surjective π ∧
      (∀ σ y, algebraMap X.E Ω (π σ • y) = σ (algebraMap X.E Ω y)) ∧ KillsInertia k π ∧
      ∀ (Q : Type) [Group Q] [Finite Q] (f : Gal(Ω/F) →* Q), IsPGroup p Q → IsLocallyConstant f →
        KillsInertia k f → ∀ σ, π σ = 1 → f σ = 1 := by
  have : IsScalarTower k F Ω := .to₁₂₄ k F X.E Ω
  have := Levels.isGalois F X.isOpen
  have := Normal.tower_top_of_normal F X.E Ω
  obtain ⟨r, onto, hr, inertia⟩ := exists_galoisRestriction k (IsScalarTower.toAlgHom F X.E Ω)
  let ψ := (Levels.galoisEquiv F X.isOpen).symm
  refine ⟨.comp ⟨ψ.toMonoidHom, ψ.continuous⟩ r, ψ.surjective.comp onto,
    fun σ y => (congrArg _ (Levels.galoisEquiv_symm_smul F X.isOpen _ y)).trans (hr σ y),
    inertia ψ fun w σ h => (congrArg ψ (X.isUnramifiedCover F w σ h)).trans (map_one ψ),
    fun Q _ _ f hQ hf h σ hσ => ?_⟩
  replace hσ : r σ = 1 := (map_eq_one_iff ψ ψ.injective).1 hσ
  let j : Gal(Ω/X.E) →* Gal(Ω/F) := AlgEquiv.restrictScalarsHom F
  exact X.eq_one_of_killsInertia hQ (f.comp j) (hf.comp_continuous
    (continuous_of_isOpen_stabilizer j fun y => stabilizer_isOpen_of_isIntegral (K := X.E) y))
    (fun w σ => h w (j σ)) (.ofRingEquiv (f := σ.toRingEquiv) fun y => by simpa [hσ] using (hr σ y).symm)

end

theorem exists_ringHom_extends {F : Type} (L : Type) [Field F] [Field L] [Algebra k' F] [Algebra k' L]
    [Algebra F L] [IsScalarTower k' F L] [IsGalois F L] (hL : IsProPGroup p Gal(L/F))
    (h : IsUnramifiedCover k' F L) (e : F →+* X.E)
    (he : ∀ c, ∃ d, e (algebraMap k' F c) = algebraMap k X.E d) :
    ∃ f : L →+* X.E, ∀ y, f (algebraMap F L y) = e y := by
  let Ω := AlgebraicClosure X.E
  have : Algebra.IsAlgebraic X.F Ω := .trans X.F X.E Ω
  obtain ⟨j, r, hj, hr⟩ : ∃ (j : L →+* Ω) (r : Gal(Ω/X.E) →* Gal(L/F)),
      (∀ y, j (algebraMap F L y) = algebraMap X.E Ω (e y)) ∧ ∀ σ y, j (r σ y) = σ (j y) := by
    let _ := e.toAlgebra
    let j : L →ₐ[F] Ω := IsAlgClosed.lift
    let _ := j.toAlgebra
    have : IsScalarTower F L Ω := .of_algHom j
    exact ⟨j, (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom F), j.commutes,
      fun σ => (σ.restrictScalars F).restrictNormal_commutes L⟩
  have continuous : Continuous r := continuous_of_isOpen_stabilizer r fun y => by
    simp only [← j.injective.eq_iff, hr]
    exact stabilizer_isOpen_of_isIntegral (K := X.E) (j y)
  have inertia : KillsInertia k r := fun w σ hσ => by
    rw [smul_valuationSubring_eq_iff] at hσ
    by_cases top : w.ring.comap j = ⊤
    · have mem (y : L) : j y ∈ w.ring := top.ge (ValuationSubring.mem_top y)
      ext y
      have lt : w.ring.valuation (σ (j y) - j y) < 1 :=
        Universal.valuation_sub_lt_one X.F w (σ.toAlgHom.restrictScalars k) hσ (mem y)
      rw [← hr, ← map_sub, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
        ← map_inv₀, map_eq_zero, sub_eq_zero] at lt
      exact lt.resolve_right (· (mem _))
    refine h ⟨_, top, fun c => ?_⟩ _ (smul_valuationSubring_eq_iff.2 fun y => by simpa [hr] using hσ (j y))
    obtain ⟨d, hd⟩ := he c
    rw [ValuationSubring.mem_comap, IsScalarTower.algebraMap_apply k' F L, hj, hd]
    exact w.algebraMap_mem d
  have one (σ) : r σ = 1 := eq_of_forall_mk_eq fun N =>
    X.eq_one_of_killsInertia (hL N) ((QuotientGroup.mk' _).comp r)
      ((isLocallyConstant_mk N).comp_continuous continuous) (fun w σ h => by simp [inertia w σ h]) σ
  choose f hf using fun y => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := X.E) (j y)).2 fun σ => by
    rw [← hr, one, AlgEquiv.one_apply]
  refine ⟨⟨⟨⟨f, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩ <;> intros <;> apply (algebraMap X.E Ω).injective <;> simp [hf, hj]

theorem nonempty_algHom (F L : Type) [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
    [IsScalarTower k F L] [Algebra F X.E] [IsScalarTower k F X.E] [IsGalois F L]
    (hL : IsProPGroup p Gal(L/F)) (h : IsUnramifiedCover k F L) : Nonempty (L →ₐ[F] X.E) :=
  have ⟨f, hf⟩ := X.exists_ringHom_extends L hL h (algebraMap F X.E)
    fun c => ⟨c, (IsScalarTower.algebraMap_apply k F X.E c).symm⟩
  ⟨f, hf⟩

variable [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [CompactSpace P']
  (Y : UniversalCover p k' P')

theorem exists_ringHom_over (hP' : IsProPGroup p P') (e : Y.F →+* X.E)
    (he : ∀ c, ∃ d, e (algebraMap k' Y.F c) = algebraMap k X.E d) :
    ∃ f : Y.E →+* X.E, ∀ y : Y.F, f y = e y :=
  X.exists_ringHom_extends Y.E (hP'.of_surjective Y.galoisEquiv Y.galoisEquiv.surjective)
    (Y.isUnramifiedCover Y.F) e he

theorem exists_lift [IsAlgClosed k'] [CharZero k'] (hP : IsProPGroup p P) (hP' : IsProPGroup p P')
    (e : X.F ≃+* Y.F) (σ : k ≃+* k') (he : ∀ c, e (algebraMap k X.F c) = algebraMap k' Y.F (σ c)) :
    ∃ (ε : X.E ≃+* Y.E) (α : P ≃ₜ* P'), (∀ y : X.F, ε y = e y) ∧
      (∀ c, ε (algebraMap k X.E c) = algebraMap k' Y.E (σ c)) ∧ ∀ (γ : P) y, ε (γ • y) = α γ • ε y := by
  obtain ⟨f, hf⟩ := Y.exists_ringHom_over X hP ((algebraMap Y.F Y.E).comp e.toRingHom)
    fun c => ⟨σ c, congrArg Subtype.val (he c)⟩
  obtain ⟨f', hf'⟩ := X.exists_ringHom_over Y hP' ((algebraMap X.F X.E).comp e.symm.toRingHom) <|
    σ.surjective.forall.2 fun c => ⟨c, congrArg Subtype.val (e.symm_apply_eq.2 (he c).symm)⟩
  replace hf : ∀ y : X.F, f y = e y := hf
  replace hf' : ∀ y : Y.F, f' y = e.symm y := hf'
  have : Function.Bijective (f ∘ f') := Algebra.IsAlgebraic.algHom_bijective (K := Y.F)
    ⟨f.comp f', fun y => show f (f' y) = y by rw [hf', hf, e.apply_symm_apply]⟩
  let ε : X.E ≃+* Y.E := .ofBijective f ⟨f.injective, this.2.of_comp⟩
  obtain ⟨α, hα⟩ := X.exists_equivariant Y ε fun y => ⟨fun h => by
    obtain ⟨z, hz⟩ := e.surjective ⟨_, h⟩
    exact f.injective ((hf z).trans (congrArg Subtype.val hz)) ▸ z.2,
    fun h => show f y ∈ _ from hf ⟨y, h⟩ ▸ (e _).2⟩
  exact ⟨ε, α, hf, fun c => (hf (algebraMap k X.F c)).trans (congrArg Subtype.val (he c)), hα⟩

end UniversalCover
end MainClauses.AnabelianReciprocity.ProP
