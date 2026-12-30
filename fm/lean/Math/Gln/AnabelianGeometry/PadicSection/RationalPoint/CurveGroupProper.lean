import Gln.AnabelianGeometry.PadicSection.RationalPoint.ConfigurationModel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.LocalisationAtPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Config
open Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen)
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily Eps NuO Ine FixesMaxProPUnramifiedExtension)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Pointwise

section Fields
variable {p : ℕ} [Fact p.Prime] {C : FunctionFieldGaloisData}

theorem exists_stable_finset (C : FunctionFieldGaloisData) : ∃ S : Finset (Place C.k C.M), S.Nonempty ∧
    ∀ (γ : C.G) V V', carriesPlace₅ γ V V' → V ∈ S → V' ∈ S := by
  obtain ⟨V⟩ : Nonempty (Place C.k C.M) := AbsoluteGrothendieck.ClassGroupPTorsion.C.nonempty_place₃
  obtain ⟨z, hz⟩ : ∃ z, z ∉ V.1 := by
    by_contra! h
    exact V.2.2 (eq_top_iff.2 fun z _ => h z)
  have hS : (⋃ y ∈ (minpoly C.L z).rootSet C.M, {W : Place C.k C.M | y ∉ W.1}).Finite :=
    (Polynomial.rootSet_finite _ _).biUnion fun y _ => AbsoluteGrothendieck.ClassGroupPTorsion.C.finite_setOf_poles₃ y
  refine ⟨hS.toFinset, ⟨V, ?_⟩, fun γ W W' h => ?_⟩ <;>
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion]
  · exact ⟨z, Polynomial.mem_rootSet.2
      ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral z), minpoly.aeval _ _⟩, hz⟩
  · rintro ⟨y, hy, hW⟩
    exact ⟨_, Polynomial.rootSet_mapsTo (γ.restrictNormal C.M).toAlgHom hy,
      mt (h _ _ (γ.restrictNormal_commutes C.M y).symm).2 hW⟩

variable {g n : ℕ} {B Δ : Type} [Group B] [TopologicalSpace B] [Group Δ] [TopologicalSpace Δ] [Pf Δ]
  {χ : B →* ℤ_[p]ˣ} {π : C.H →* Δ}

theorem exponent_of_surjective {P : Type} [Group P] [TopologicalSpace P] [Pf P] {S : ProPSurfaceGroup p g n P}
    (T : ProPSurfaceGroup p g 0 Δ) (hg : 0 < g) {φ : P →ₜ* Δ} (hφ : Function.Surjective φ)
    (cusp : ∀ a t, φ (S.c a t) = 1) {σ : Δ →ₜ* Δ} {τ : P → P} (comm : ∀ q, σ (φ q) = φ (τ q))
    {v : ℤ_[p]} (hτ : S.HasCuspExponent τ v) : T.HasCuspExponent σ v := by
  obtain ⟨u, hu⟩ := surfaceGroups_EO_holds p g 0 n P Δ S T φ
  obtain ⟨cup, unit, -⟩ := hu fun a => by rw [cusp]; exact subset_closure (one_mem _)
  refine ⟨fun a => a.elim0, fun l m hl hm => (unit hφ hg).mul_left_cancel ?_⟩
  have h₁ := cup (l.comp σ) (m.comp σ) (fun a => a.elim0) fun a => a.elim0
  have h₂ := hτ.2 (l.comp φ) (m.comp φ) (by simp [cusp]) (by simp [cusp])
  simp only [ContinuousMonoidHom.coe_comp] at h₁ h₂
  rw [mul_left_comm, ← cup l m hl hm, ← h₁, ← h₂]
  simp only [Function.comp_def, comm]

theorem exponent_of_cusps {P E : Type} [Group P] [TopologicalSpace P] [Pf P] [Group E]
    [TopologicalSpace E] {N : Mx χ g n P E} {i : C.G →* E} (hN : IsProPCurveGroup₂ N C i) (hg : 0 < g)
    (T : ProPSurfaceGroup p g 0 Δ) (hπ : Grp p (∅ : Finset (Place C.k C.M)) π) (γ : C.G) (σ : Δ →ₜ* Δ)
    (hσ : ∀ δ δ', geometricGaloisInclusion₃ C δ' = γ * geometricGaloisInclusion₃ C δ * γ⁻¹ → σ (π δ) = π δ') :
    T.HasCuspExponent σ (cy p C.L C.Ω γ) := by
  obtain ⟨-, -, hχ, S, b, ε, π', -, hπ', hb, hi⟩ := hN
  replace hi : ∀ δ, i (geometricGaloisInclusion₃ C δ) = N.j (π' δ) := hi
  obtain ⟨φ, hφ⟩ : ∃ φ : P →ₜ* Δ, ∀ δ, φ (π' δ) = π δ := by
    obtain ⟨φ, hc, hφ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π' π hπ'.1 hπ'.2.1 hπ.1 fun δ hδ =>
      (hπ.2.2 δ).2 fun H hn ho he hH =>
        (hπ'.2.2 δ).1 hδ H hn ho he fun V O δ _ => hH V O δ (Finset.notMem_empty V)
    exact ⟨⟨φ, hc⟩, hφ⟩
  have cusp : ∀ a t, φ (N.S.c a t) = 1 := fun a => by
    obtain ⟨ν, ⟨O, hν⟩, hc⟩ := hb.2.2 a
    have hc' : IsConj (φ (π' ν)) (φ (N.S.c a (ofAdd 1))) := φ.toMonoidHom.map_isConj hc
    rw [hφ, (hπ.2.2 ν).2 fun _ _ _ _ hH => hH _ O ν (Finset.notMem_empty _) hν.1,
      isConj_one_right] at hc'
    exact DFunLike.congr_fun (ProPGrothendieck.MeasureValuedCocycles.continuous_hom_padicInt_ext_one (φ.comp (N.S.c a)).toMonoidHom 1
      (φ.comp (N.S.c a)).continuous continuous_const hc')
  have comm : ∀ q, σ (φ q) = φ (KernelConj N (i γ) q) := hπ'.2.1.forall.2 fun δ => by
    obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion γ
    rw [hφ, hσ _ _ (hc δ), ← hφ]
    exact congrArg φ (N.inj (by rw [j_kernelConj, ← hi, ← hi, hc, map_mul, map_mul, map_inv]))
  rw [← hχ]
  exact exponent_of_surjective T hg (hπ.2.1.forall.2 fun δ => ⟨π' δ, hφ δ⟩) cusp comm
    (N.mark (i γ) (KernelConj N (i γ)) (j_kernelConj N (i γ)))

theorem exists_proper_extension {r : C.G →* B} (hc : Continuous r) (hs : Function.Surjective r)
    (hr : ∀ γ, r γ = 1 ↔ ∃ δ, geometricGaloisInclusion₃ C δ = γ) (T : ProPSurfaceGroup p g 0 Δ)
    (hπ : Grp p (∅ : Finset (Place C.k C.M)) π)
    (hT : ∀ (γ : C.G) (σ : Δ →ₜ* Δ), (∀ δ δ', geometricGaloisInclusion₃ C δ' = γ * geometricGaloisInclusion₃ C δ * γ⁻¹ → σ (π δ) = π δ') →
      T.HasCuspExponent σ (χ (r γ))) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (N : Mx χ g 0 Δ E)
      (i : C.G →* E), Continuous i ∧ Function.Surjective i ∧ (∀ γ, N.π (i γ) = r γ) ∧
      ∀ δ, i (geometricGaloisInclusion₃ C δ) = N.j (π δ) := by
  have normal : (π.ker.map (geometricGaloisInclusion₃ C)).Normal := ⟨by
    rintro _ ⟨δ, hδ, rfl⟩ γ
    obtain ⟨c, cont, hc⟩ := exists_conj_geometricGaloisInclusion γ
    refine ⟨c δ, (hπ.2.2 _).2 fun H hn ho he hH => ?_, hc δ⟩
    refine (hπ.2.2 _).1 hδ (H.comap c.toMonoidHom) (hn.comap _) (ho.preimage cont)
      (by rwa [Subgroup.index_comap_of_surjective _ c.surjective]) fun V O δ _ hδ => ?_
    obtain ⟨W, hW⟩ := exists_carriesPlace₂ γ V
    obtain ⟨O', h⟩ := exists_inertia_conj_of_carriesPlace hδ hW (hc δ)
    exact hH W O' _ (Finset.notMem_empty _) h⟩
  obtain ⟨E, _, _, _, i, surj, ker⟩ := exists_profinite_quotient_ker_eq _ normal
    ((isClosed_eq hπ.1 continuous_const).isCompact.image (continuous_puncturedCurve_res C)).isClosed
  obtain ⟨j, hj⟩ : ∃ j : Δ →ₜ* E, ∀ δ, j (π δ) = i (geometricGaloisInclusion₃ C δ) := by
    obtain ⟨j, cont, hj⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π (i.toMonoidHom.comp (geometricGaloisInclusion₃ C)) hπ.1 hπ.2.1
      (i.continuous.comp (continuous_puncturedCurve_res C)) fun δ h => ker.ge ⟨δ, h, rfl⟩
    exact ⟨⟨j, cont⟩, hj⟩
  obtain ⟨q, hq⟩ : ∃ q : E →ₜ* B, ∀ γ, q (i γ) = r γ := by
    obtain ⟨q, cont, hq⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift i.toMonoidHom r i.continuous surj hc fun γ h =>
      (hr γ).2 ((ker.le h).imp fun _ => And.right)
    exact ⟨⟨q, cont⟩, hq⟩
  have inj : Function.Injective j := (injective_iff_map_eq_one j).2 <| hπ.2.1.forall.2 fun δ h => by
    obtain ⟨δ', hδ', e⟩ := ker.le ((hj δ).symm.trans h)
    exact AlgEquiv.restrictScalars_injective C.L e ▸ hδ'
  refine ⟨E, _, _, ‹_›, ⟨T, j, q, inj, hs.forall.2 fun γ => ⟨_, hq γ⟩,
    surj.forall.2 fun γ => ⟨fun h => ?_, ?_⟩, surj.forall.2 fun γ σ hσ => ?_⟩, i.toMonoidHom,
    i.continuous, surj, hq, fun δ => (hj δ).symm⟩
  · obtain ⟨δ, rfl⟩ := (hr γ).1 ((hq γ).symm.trans h)
    exact ⟨_, hj δ⟩
  · rw [hπ.2.1.exists]
    rintro ⟨δ, h⟩
    rw [← h, hj, hq, hr]
    exact ⟨δ, rfl⟩
  · have cont : Continuous σ := by
      rw [((map_continuous j).isClosedEmbedding inj).continuous_iff, Function.comp_def, funext hσ]
      fun_prop
    rw [hq]
    refine hT γ ⟨.mk' σ fun a b => inj (by simp [hσ]), cont⟩ fun δ δ' h => inj ((hσ _).trans ?_)
    rw [hj, hj, h, map_mul, map_mul, map_inv]

end Fields

variable {p : ℕ} [Fact p.Prime] {M Ω L : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [Field L] [Algebra L M] [Algebra L Ω]
  [IsScalarTower L M Ω] [IsGalois L Ω] [Normal L M] {res : (Ω ≃ₐ[L] Ω) →* padicAbsGaloisGroup p}

variable (Ω) in
theorem exists_surfaceGroup (hp : p ≠ 2) {ε : ℕ → Qb p} (hε : Eps p ε) {S : Finset (Place (Qb p) M)}
    {n : ℕ} (hn : S.card = n) :
    ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (π : (Ω ≃ₐ[M] Ω) →* P)
      (T : ProPSurfaceGroup p (gen (Qb p) M) n P) (b : Fin n → Place (Qb p) M),
      Grp p S π ∧ IsCuspGeneratorFamily p ε S π b fun a => T.c a (ofAdd 1) := by
  obtain ⟨-, ⟨P, _, _, _, _, _, _, π, hπ⟩, generator⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p (Qb p) M Ω S
  have : Pf P := {}
  let e := (S.equivFinOfCardEq hn).symm
  have inj : Function.Injective fun a => (e a).1 := Subtype.val_injective.comp e.injective
  have mem : ∀ V, V ∈ S ↔ ∃ a, (e a).1 = V :=
    fun V => ⟨fun h => ⟨e.symm ⟨V, h⟩, by simp⟩, fun ⟨a, h⟩ => h ▸ (e a).2⟩
  choose O hO using fun a => (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p (Qb p) M Ω ε (e a).1 hε).1
  choose ν hν using fun a => (generator P π hπ).2 ε hε _ _ (hO a)
  obtain ⟨pro, α, β, x, conj, pres, -⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupMarkedType_holds p hp M Ω P π S ε n _ (fun a => π (ν a)) hπ hε
    ⟨inj, mem, fun a => ⟨_, ⟨_, hν a⟩, .refl _⟩⟩
  choose c hc using fun a => ((padicPowersInProPGroups_holds p).2.2 P (Pp_of_proP pro) (x a)).exists
  obtain rfl : (fun a => c a (ofAdd 1)) = x := funext hc
  exact ⟨P, _, _, ‹_›, π, ⟨α, β, c, Pp_of_proP pro, pres.1, pres.2⟩, _, hπ, inj, mem,
    fun a => ⟨_, ⟨_, hν a⟩, conj a⟩⟩

theorem IsModel.exists_extension (h : IsModel M res) (hp : p ≠ 2) (hg : 2 ≤ gen (Qb p) M)
    {Γ : Subgroup (padicAbsGaloisGroup p)} (hΓ : res.range = Γ) :
    ∃ (Δ E : Type) (_ : Group Δ) (_ : TopologicalSpace Δ) (_ : Pf Δ) (_ : Group E)
      (_ : TopologicalSpace E) (_ : Pf E) (N : Mx (cyclotomic Γ) (gen (Qb p) M) 0 Δ E)
      (i : (Ω ≃ₐ[L] Ω) →* E) (π : (Ω ≃ₐ[M] Ω) →* Δ), Continuous i ∧ Function.Surjective i ∧
      (∀ γ, (N.π (i γ)).1 = res γ) ∧ Grp p (∅ : Finset (Place (Qb p) M)) π ∧
      (∀ δ, i (δ.restrictScalars L) = N.j (π δ)) ∧
      ∃ (P E₂ : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E₂)
        (_ : TopologicalSpace E₂) (_ : Pf E₂), Nonempty (AddedCusp N (MonoidHom.id E) P E₂) := by
  subst hΓ
  have := profinite_of_isOpen h.isOpen
  have hc : Continuous res.rangeRestrict := h.continuous.subtype_mk _
  have hr : ∀ γ, res.rangeRestrict γ = 1 ↔ ∃ δ : Ω ≃ₐ[M] Ω, δ.restrictScalars L = γ :=
    fun γ => Subtype.ext_iff.trans (h.eq_one_iff γ)
  have hχ : ∀ γ, cyclotomic res.range (res.rangeRestrict γ) = cy p L Ω γ := h.cyclotomic_eq
  obtain ⟨ε, hε⟩ := (AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p (Qb p) M Ω ∅).1
  obtain ⟨S, hS, stable⟩ := exists_stable_finset h.fields
  obtain ⟨P', _, _, _, π', T', b', hπ', hb'⟩ := exists_surfaceGroup (M := M) Ω hp hε (S := S) rfl
  obtain ⟨E', _, _, _, N', i', -, -, -, -, hN'⟩ := exists_markedExtension_puncturedCurve (C := h.fields) (.inr ⟨hS.card_pos, surfaceGroups_EO_holds⟩)
    (cyclotomic res.range) res.rangeRestrict hc res.rangeRestrict_surjective hr hχ rfl S b' ε π' T'
    hε hπ' hb' stable
  obtain ⟨Δ, _, _, _, π, T, b, hπ, hb⟩ := exists_surfaceGroup (M := M) Ω hp hε Finset.card_empty
  obtain ⟨E, _, _, _, N, i, cont, surj, hres, hi⟩ := exists_proper_extension (C := h.fields)
    (χ := cyclotomic res.range) hc res.rangeRestrict_surjective hr T hπ fun γ σ hσ => by
      rw [hχ]
      exact exponent_of_cusps hN' (two_pos.trans_le hg) T hπ γ σ hσ
  have hN : IsProPCurveGroup₂ N h.fields i := ⟨cont, rfl, fun γ => (congrArg _ (hres γ)).trans (hχ γ), ∅, b, ε, π,
    hε, hπ, ⟨hb.1, hb.2.1, fun a => a.elim0⟩, hi⟩
  have hyp : 2 < 2 * gen (Qb p) M + 0 := by omega
  obtain ⟨P, E₁, _, _, _, _, _, _, A, -⟩ := markedExtension_GD_holds p _ 0 _ Δ E _ N h.fields i hyp hN
  have : Pf h.fields.G := {}
  obtain ⟨γ, hγ⟩ := h.exists_not_isOfFinOrder
  obtain ⟨E₂, _, _, _, U⟩ := movingCusp_DS_holds p _ 0 _ Δ E h.fields.G P E₁ _ N i A hyp cont surj
    (curves_GZ_holds p _ 0 _ Δ E _ N h.fields i P E₁ A hyp (continuous_cyclotomic _)
      ⟨γ, by rwa [hres]⟩ hN)
  exact ⟨Δ, E, _, _, ‹_›, _, _, ‹_›, N, i, π, cont, surj, fun γ => congrArg Subtype.val (hres γ), hπ,
    hi, P, E₂, _, _, ‹_›, _, _, ‹_›, U⟩

end MainClauses.AnabelianReciprocity.PadicSection.Point.Config
