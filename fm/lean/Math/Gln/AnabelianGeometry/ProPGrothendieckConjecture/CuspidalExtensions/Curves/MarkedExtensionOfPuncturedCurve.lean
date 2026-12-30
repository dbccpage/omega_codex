import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
variable {p : ℕ} [Fact p.Prime] (C : FunctionFieldGaloisData)
abbrev FunctionFieldGaloisData.H : Type := C.Ω ≃ₐ[C.M] C.Ω
theorem puncturedCurve_functionField_charZero : CharZero C.M := charZero_of_injective_algebraMap (algebraMap C.k C.M).injective
instance curveGroupAuxiliary : Pf C.G := {}
instance instIsProfiniteGroupCurveSubgroup : Pf C.H := have := puncturedCurve_functionField_charZero C; {}
def geometricGaloisInclusion₃ : C.H →* C.G := ⟨⟨fun δ => δ.restrictScalars C.L, rfl⟩, fun _ _ => rfl⟩
theorem continuous_puncturedCurve_res : Continuous (geometricGaloisInclusion₃ C) := AbsoluteGrothendieck.CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun x z => (AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq z (x z)).mem_nhds rfl
variable {C}
def carriesPlace₅ (γ : C.G) (V V' : Place C.k C.M) : Prop :=
  ∀ z z' : C.M, γ (algebraMap _ _ z) = algebraMap _ _ z' → (z ∈ V.1 ↔ z' ∈ V'.1)
theorem exists_apply_algebraMap_eq_algebraMap (γ : C.G) (z : C.M) : ∃ z' : C.M, γ (algebraMap _ _ z) = algebraMap _ _ z' := ⟨_, (γ.restrictNormal_commutes C.M z).symm⟩
theorem carriesPlace_inv {γ : C.G} {V V'} (h : carriesPlace₅ γ V V') : carriesPlace₅ γ⁻¹ V' V := fun z z' e =>
  (h z' z (by rw [← e]; exact γ.apply_symm_apply _)).symm
theorem puncturedCurve_Tr_unique {γ : C.G} {V V' W} (h : carriesPlace₅ γ V V') (h' : carriesPlace₅ γ V W) : V' = W := Subtype.ext (ValuationSubring.ext _ _ fun z => by
  obtain ⟨y, e⟩ := exists_apply_algebraMap_eq_algebraMap γ⁻¹ z
  exact (carriesPlace_inv h z y e).trans (carriesPlace_inv h' z y e).symm)
theorem exists_carriesPlace₂ (γ : C.G) (V) : ∃ V', carriesPlace₅ γ V V' := by
  let a := γ⁻¹.restrictNormal C.M
  have ha : ∀ z, algebraMap _ C.Ω (a z) = γ⁻¹ (algebraMap _ _ z) := γ⁻¹.restrictNormal_commutes C.M
  refine ⟨⟨V.1.comap a.toRingEquiv.toRingHom, fun r => ?_, fun h => V.2.2 (eq_top_iff.2 fun z _ => ?_)⟩, fun z z' e => ?_⟩
  · obtain ⟨c, hc⟩ := C.kp γ⁻¹ r
    show a _ ∈ V.1
    rw [(algebraMap C.M C.Ω).injective ((ha _).trans hc)]
    exact V.2.1 _
  · obtain ⟨z, rfl⟩ := a.surjective z
    exact (show z ∈ V.1.comap a.toRingEquiv.toRingHom by rw [h]; exact ValuationSubring.mem_top z)
  · show _ ↔ a _ ∈ V.1
    rw [(algebraMap C.M C.Ω).injective ((ha z').trans (by rw [← e]; exact γ.symm_apply_apply _ : _ = algebraMap _ _ z))]
theorem exists_conj_geometricGaloisInclusion (γ : C.G) : ∃ c : C.H ≃* C.H, Continuous c ∧ ∀ δ, geometricGaloisInclusion₃ C (c δ) = γ * geometricGaloisInclusion₃ C δ * γ⁻¹ := by
  obtain ⟨c, hc⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_conjugation_action (M := C.M) (MulSemiringAction.toRingAut C.G C.Ω) exists_apply_algebraMap_eq_algebraMap
  replace hc : ∀ δ z, c γ δ (γ z) = γ (δ z) := hc γ
  refine ⟨c γ, AbsoluteGrothendieck.CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun x z => ?_, fun δ => eq_mul_inv_of_mul_eq (AlgEquiv.ext (hc δ))⟩
  obtain ⟨z, rfl⟩ := γ.surjective z
  refine Filter.mem_of_superset ((AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq z (x z)).mem_nhds rfl) fun y hy => ?_
  show _ = _
  rw [hc, hc, show y z = x z from hy]
theorem apply_apply_of_geometricGaloisInclusion_eq_conj {γ : C.G} {δ δ' : C.H} (h : geometricGaloisInclusion₃ C δ' = γ * geometricGaloisInclusion₃ C δ * γ⁻¹) (z) : δ' (γ z) = γ (δ z) :=
  DFunLike.congr_fun (mul_eq_of_eq_mul_inv h) z
theorem inertia_conj_of_carriesPlace {γ : C.G} {V V' O} {δ δ' : C.H} (O' : ValuationSubring C.Ω) (hO : ∀ z, z ∈ O ↔ γ z ∈ O') (hI : Ine V O δ) (h : carriesPlace₅ γ V V')
    (e : geometricGaloisInclusion₃ C δ' = γ * geometricGaloisInclusion₃ C δ * γ⁻¹) : Ine V' O' δ' := by
  refine ⟨ValuationSubring.ext _ _ fun z => ?_, γ.surjective.forall.2 fun z => ?_⟩
  · obtain ⟨y, hy⟩ := exists_apply_algebraMap_eq_algebraMap γ⁻¹ z
    rw [carriesPlace_inv h z y hy, ← hI.1]
    show _ ∈ O' ↔ _ ∈ O
    rw [← hy, hO]
    exact Iff.of_eq (congrArg _ (γ.apply_symm_apply _).symm)
  · rw [apply_apply_of_geometricGaloisInclusion_eq_conj e, ← hO, ← hO]; exact hI.2 z
theorem exists_inertia_conj_of_carriesPlace {γ : C.G} {V V' O} {δ δ' : C.H} (hI : Ine V O δ) (h : carriesPlace₅ γ V V')
    (e : geometricGaloisInclusion₃ C δ' = γ * geometricGaloisInclusion₃ C δ * γ⁻¹) : ∃ O', Ine V' O' δ' :=
  ⟨O.comap γ.symm.toRingEquiv.toRingHom, inertia_conj_of_carriesPlace _ (fun z => Iff.of_eq (congrArg (· ∈ O) (γ.symm_apply_apply _).symm)) hI h e⟩
theorem isUniformiser_of_carriesPlace {γ : C.G} {V V'} (h : carriesPlace₅ γ V V') {t t'} (e : γ (algebraMap _ _ t) = algebraMap _ _ t') (ht : IsUnif V t) : IsUnif V' t' := by
  let b := γ.restrictNormal C.M
  have hb : ∀ z, z ∈ V.1 ↔ b z ∈ V'.1 := fun z => h _ _ (γ.restrictNormal_commutes C.M z).symm
  obtain rfl : b t = t' := (algebraMap C.M C.Ω).injective ((γ.restrictNormal_commutes C.M t).trans e)
  have le : ∀ x y, V'.1.valuation (b x) ≤ V'.1.valuation (b y) ↔ V.1.valuation x ≤ V.1.valuation y := fun x y => by
    rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨⟨b.symm c, ?_⟩, ?_⟩
      · rw [hb, AlgEquiv.apply_symm_apply]; exact c.2
      · apply b.injective; rw [map_mul, AlgEquiv.apply_symm_apply, hc]
    · rintro ⟨c, hc⟩
      exact ⟨⟨b c, (hb c).1 c.2⟩, by rw [← map_mul, hc]⟩
  have lt : ∀ x, V'.1.valuation (b x) < 1 ↔ V.1.valuation x < 1 := fun x => by
    have h := le 1 x
    simp only [map_one] at h
    rw [← not_le, ← not_le, h]
  refine ⟨fun h => ht.1 (b.injective (by rw [h, map_zero])), (lt t).2 ht.2.1, b.surjective.forall.2 fun a ha => ?_⟩
  rw [le]
  exact ht.2.2 _ ((lt _).1 ha)
variable (p) in
def actsOnUniformiserRootsByPower (ε : ℕ → C.k) (V : Place C.k C.M) (u : ℤ_[p]) (δ : C.H) : Prop := ∀ (t : C.M) (e : ℕ) (r : C.Ω), IsUnif V t → r ^ p ^ e = algebraMap _ _ t →
  δ r = algebraMap C.M C.Ω (algebraMap _ _ (ε e)) ^ (PadicInt.toZModPow e u).val * r
theorem actsOnUniformiserRoots_cyclotomic_of_conj {ε V V' O} {γ : C.G} {δ δ' : C.H} (hε : Eps p ε) (hν : NuO p ε V O δ) (h : carriesPlace₅ γ V V')
    (e : geometricGaloisInclusion₃ C δ' = γ * geometricGaloisInclusion₃ C δ * γ⁻¹) : actsOnUniformiserRootsByPower p ε V' (cy p C.L C.Ω γ) δ' := by
  intro t k r ht hr
  have := puncturedCurve_functionField_charZero C
  have : CharZero C.Ω := charZero_of_injective_algebraMap (algebraMap C.M C.Ω).injective
  have : IsAlgClosed C.Ω := IsAlgClosure.isAlgClosed (R := C.M)
  obtain ⟨r, rfl⟩ := γ.surjective r
  obtain ⟨y, hy⟩ := exists_apply_algebraMap_eq_algebraMap γ⁻¹ t
  have h1 : r ^ p ^ k = algebraMap _ _ y := by rw [← hy, ← hr, ← map_pow]; exact (γ.symm_apply_apply _).symm
  rw [apply_apply_of_geometricGaloisInclusion_eq_conj e, hν.2 y k r (isUniformiser_of_carriesPlace (carriesPlace_inv h) hy ht) h1, map_mul]
  congr 1
  exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut C.G C.Ω γ) _ (by rw [← map_pow, ← map_pow, (hε k).1.pow_eq_one, map_one, map_one])
variable {P : Type} [Group P] [TopologicalSpace P] [Pf P]
theorem puncturedCurve_key (hP : IsProPGroup₃ p P) {π : C.H →* P} (hπ : Continuous π) {ε V O u} {ν δ : C.H} (hε : Eps p ε) (hν : NuO p ε V O ν) (hI : Ine V O δ)
    (ha : actsOnUniformiserRootsByPower p ε V u δ) (e : Multiplicative ℤ_[p] →* P) (he : e (ofAdd 1) = π ν) : π δ = e (ofAdd u) := by
  have := puncturedCurve_functionField_charZero C
  have hp : p.Prime := Fact.out
  have : IsAlgClosed C.Ω := IsAlgClosure.isAlgClosed (R := C.M)
  refine eq_of_forall_openNormal_quotient_eq fun N => ?_
  obtain ⟨k, hk⟩ := hP N.toOpenSubgroup
  have hn : 0 < p ^ k := pow_pos hp.pos k
  have := finite_quotient_openNormalSubgroup N
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif V
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap C.M C.Ω t) hn
  let q := QuotientGroup.mk' N.toSubgroup
  have h1 := (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε V hε).2.2 O ν δ t k _ r (P ⧸ N.toSubgroup) (q.comp π) hν hI ht (dvd_of_eq hk)
    ((isLocallyConstant_quotient_mk_openNormalSubgroup N).comp_continuous hπ) hr (ha t k r ht hr)
  set m := (PadicInt.toZModPow k u).val
  obtain ⟨w, hw⟩ : ∃ w : ℤ_[p], u = m • (1 : ℤ_[p]) + p ^ k • w := by
    have : NeZero (p ^ k) := ⟨hn.ne'⟩
    have h2 : u - m ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h2
    obtain ⟨w, hw⟩ := h2
    exact ⟨w, by rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_pow, ← hw]; ring⟩
  have h4 : ∀ y : P ⧸ N.toSubgroup, y ^ p ^ k = 1 := fun y => by
    rw [← hk]; exact pow_card_eq_one'
  refine h1.trans (Eq.symm ?_)
  conv_lhs => rw [hw]
  rw [ofAdd_add, ofAdd_nsmul, ofAdd_nsmul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, he, h4, mul_one]
  rfl
theorem puncturedCurve_key' (hP : IsProPGroup₃ p P) {π : C.H →* P} (hπ : Continuous π) {ε V O' u} {ν δ : C.H} (hε : Eps p ε) (hν : AbsoluteGrothendieck.CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε V ν) (hI : Ine V O' δ)
    (ha : actsOnUniformiserRootsByPower p ε V u δ) (e : Multiplicative ℤ_[p] →ₜ* P) (he : IsConj (π ν) (e (ofAdd 1))) : IsConj (e (ofAdd u)) (π δ) := by
  obtain ⟨O, hν⟩ := hν
  obtain ⟨g, hg⟩ := (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε V hε).2.1 O' O hI.1 hν.1.1
  obtain ⟨h, hh⟩ := isConj_iff.1 he.symm
  have := puncturedCurve_key hP hπ hε hν (δ := g * δ * g⁻¹) (u := u) (inertia_conj_of_carriesPlace (γ := geometricGaloisInclusion₃ C g) O hg hI
    (fun z z' e => by rw [(algebraMap C.M C.Ω).injective (e.symm.trans (g.commutes z))]) rfl) (fun t k r ht hr => by
      obtain ⟨r, rfl⟩ := g.surjective r
      show g (δ (g.symm (g r))) = _
      rw [g.symm_apply_apply, ha t k r ht (g.injective (by rw [map_pow, hr, g.commutes])), map_mul, map_pow, g.commutes])
    ((MulAut.conj h).toMonoidHom.comp e.toMonoidHom) hh
  refine (isConj_iff.2 ⟨h, this.symm⟩).trans (isConj_iff.2 ⟨(π g)⁻¹, ?_⟩)
  simp [mul_assoc]
theorem isConj_cyclotomic_map_conj_inertia_generator (hP : IsProPGroup₃ p P) {π : C.H →* P} (hπ : Continuous π) {ε V V'} {γ : C.G} {ν ν' δ : C.H} (hε : Eps p ε) (hν : AbsoluteGrothendieck.CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε V ν) (hν' : AbsoluteGrothendieck.CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε V' ν')
    (h : carriesPlace₅ γ V V') (hδ : geometricGaloisInclusion₃ C δ = γ * geometricGaloisInclusion₃ C ν * γ⁻¹) (e : Multiplicative ℤ_[p] →ₜ* P) (he : IsConj (π ν') (e (ofAdd 1))) :
    IsConj (e (ofAdd (cy p C.L C.Ω γ : ℤ_[p]))) (π δ) := by
  obtain ⟨O, hν⟩ := hν
  obtain ⟨O', hI⟩ := exists_inertia_conj_of_carriesPlace hν.1 h hδ
  exact puncturedCurve_key' hP hπ hε hν' hI (actsOnUniformiserRoots_cyclotomic_of_conj hε hν h hδ) e he
theorem mem_closure_normalClosure_of_isConj_cusp {g n : ℕ} (S : ProPSurfaceGroup p g n P) {i u x} (h : IsConj (S.c i u) x) :
    x ∈ closure (Subgroup.normalClosure (Set.range fun i' => S.c i' (ofAdd 1)) : Set P) := by
  let K := (Subgroup.normalClosure (Set.range fun i' => S.c i' (ofAdd 1))).topologicalClosure
  have Kn : K.Normal := Subgroup.is_normal_topologicalClosure _
  obtain ⟨F, _, _, _, φ, φs, φk⟩ := exists_profinite_quotient_ker_eq K Kn (Subgroup.isClosed_topologicalClosure _)
  have c1 : φ (S.c i (ofAdd 1)) = 1 := φk.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩))
  have ct : φ (S.c i u) = 1 :=
    DFunLike.congr_fun (continuous_hom_padicInt_ext_one (φ.comp (S.c i)).toMonoidHom 1 (φ.comp (S.c i)).continuous_toFun continuous_const c1) u
  obtain ⟨q, rfl⟩ := isConj_iff.1 h
  exact Kn.conj_mem _ (φk.le ct) q
theorem exists_markedExtension_puncturedCurve {g n : ℕ} (hE : g = 0 ∨ 0 < n ∧ TwoSurfaceGroupsLemma) {B : Type} [Group B] [TopologicalSpace B] [Pf B] (χ : B →* ℤ_[p]ˣ) (r : C.G →* B) (rc : Continuous r)
    (rs : Function.Surjective r) (rk : ∀ γ, r γ = 1 ↔ ∃ δ : C.H, δ.restrictScalars C.L = γ) (hχ : ∀ γ, χ (r γ) = cy p C.L C.Ω γ)
    (hg : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen C.k C.M = g) (S : Finset (Place C.k C.M)) (b : Fin n → Place C.k C.M) (ε : ℕ → C.k) (π : C.H →* P) (T : ProPSurfaceGroup p g n P)
    (hε : Eps p ε) (hπ : Grp p S π) (hb : IsCuspGeneratorFamily p ε S π b fun c => T.c c (ofAdd 1)) (st : ∀ γ V V', carriesPlace₅ γ V V' → V ∈ S → V' ∈ S) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (N : Mx χ g n P E) (i : C.G →* E), N.S = T ∧ Function.Surjective i ∧
      (∀ γ, N.π (i γ) = r γ) ∧ (∀ δ : C.H, i (δ.restrictScalars C.L) = N.j (π δ)) ∧ IsProPCurveGroup₂ N C i := by
  replace rk : ∀ γ, r γ = 1 ↔ ∃ δ, geometricGaloisInclusion₃ C δ = γ := rk
  have Kc : IsClosed (π.ker.map (geometricGaloisInclusion₃ C) : Set C.G) := ((isClosed_eq hπ.1 continuous_const).isCompact.image (continuous_puncturedCurve_res C)).isClosed
  have Kn : (π.ker.map (geometricGaloisInclusion₃ C)).Normal := ⟨by
    rintro _ ⟨δ, hδ, rfl⟩ γ
    obtain ⟨c, cc, hc⟩ := exists_conj_geometricGaloisInclusion γ
    refine ⟨c δ, (hπ.2.2 _).2 fun N hN hNo hi hU => ?_, hc δ⟩
    refine (hπ.2.2 _).1 hδ (N.comap c.toMonoidHom) (hN.comap _) (hNo.preimage cc)
      (by rwa [Subgroup.index_comap_of_surjective _ c.surjective]) fun V O δ hV hδ => ?_
    obtain ⟨W, hW⟩ := exists_carriesPlace₂ γ V
    obtain ⟨O', h⟩ := exists_inertia_conj_of_carriesPlace hδ hW (hc δ)
    exact hU W O' _ (fun h => hV (st _ _ _ (carriesPlace_inv hW) h)) h⟩
  obtain ⟨E, _, _, _, f, fs, fk⟩ := exists_profinite_quotient_ker_eq _ Kn Kc
  obtain ⟨j, j1, j2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π (f.toMonoidHom.comp (geometricGaloisInclusion₃ C)) hπ.1 hπ.2.1 (f.continuous.comp (continuous_puncturedCurve_res C)) fun u o => fk.ge ⟨u, o, rfl⟩
  obtain ⟨s, s1, s2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift f.toMonoidHom r f.continuous fs rc fun u o => by
    obtain ⟨δ, -, h⟩ := fk.le o; exact (rk _).2 ⟨δ, h⟩
  replace j2 : ∀ δ, j (π δ) = f (geometricGaloisInclusion₃ C δ) := j2
  replace s2 : ∀ γ, s (f γ) = r γ := s2
  have ji : Function.Injective j := (injective_iff_map_eq_one j).2 (hπ.2.1.forall.2 fun q o => by
    obtain ⟨y, hy, h⟩ := fk.le ((j2 q).symm.trans o)
    exact AlgEquiv.restrictScalars_injective C.L h ▸ hy)
  refine ⟨E, _, _, ‹_›, ⟨T, ⟨j, j1⟩, ⟨s, s1⟩, ji, rs.forall.2 fun γ => ⟨_, s2 γ⟩, fs.forall.2 fun γ => ⟨fun h => ?_, ?_⟩, fs.forall.2 fun γ σ h => ?_⟩,
    f.toMonoidHom, rfl, fs, s2, fun δ => (j2 δ).symm, f.continuous, hg, fun γ => (congrArg χ (s2 γ)).trans (hχ γ), S, b, ε, π, hε, hπ, hb, fun δ => (j2 δ).symm⟩
  · obtain ⟨δ, rfl⟩ := (rk _).1 ((s2 _).symm.trans h)
    exact ⟨_, j2 δ⟩
  · rintro ⟨q, h⟩
    obtain ⟨δ, rfl⟩ := hπ.2.1 q
    rw [← h]
    exact (congrArg s (j2 δ)).trans ((s2 _).trans ((rk _).2 ⟨δ, rfl⟩))
  · replace h : ∀ q, j (σ q) = f γ * j q * (f γ)⁻¹ := h
    change T.HasCuspExponent σ (χ (s _))
    rw [s2, hχ]
    obtain ⟨c, cc, hc⟩ := exists_conj_geometricGaloisInclusion γ
    have hσ : ∀ δ, σ (π δ) = π (c δ) := fun δ => ji (by rw [h, j2, j2, hc, map_mul, map_mul, map_inv])
    obtain ⟨τ, t1, t2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π (π.comp c.toMonoidHom) hπ.1 hπ.2.1 (hπ.1.comp cc) fun u o => by
      refine (hσ u).symm.trans (ji ?_); rw [h, o, map_one]; group
    obtain rfl : τ = σ := funext (hπ.2.1.forall.2 fun δ => (t2 δ).trans (hσ δ).symm)
    have : ∀ i, ∃ i', carriesPlace₅ γ (b i') (b i) := fun i => by
      obtain ⟨W, hW⟩ := exists_carriesPlace₂ γ⁻¹ (b i)
      obtain ⟨i', rfl⟩ := (hb.2.1 _).1 (st _ _ _ hW ((hb.2.1 _).2 ⟨i, rfl⟩))
      exact ⟨i', carriesPlace_inv hW⟩
    choose a ha using this
    have ai : Function.Injective a := fun i i' e => hb.1 (puncturedCurve_Tr_unique (ha i) (e ▸ ha i'))
    have as := Finite.surjective_of_injective ai
    have k : ∀ i, IsConj (T.c i (ofAdd (cy p C.L C.Ω γ : ℤ_[p]))) (τ (T.c (a i) (ofAdd 1))) := fun i => by
      obtain ⟨ν, h1, h2⟩ := hb.2.2 (a i)
      obtain ⟨ν', h3, h4⟩ := hb.2.2 i
      exact (isConj_cyclotomic_map_conj_inertia_generator T.pro hπ.1 hε h1 h3 (ha i) (hc ν) _ h4).trans (hσ ν ▸ τ.map_isConj h2)
    refine ⟨as.forall.2 fun i => ⟨i, k i⟩, fun l m hl hm => ?_⟩
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · simp [ProPSurfaceGroup.om]
    obtain ⟨n0, hE⟩ := hE.resolve_left g0.ne'
    obtain ⟨u, hu⟩ := hE p g n n P P T T ⟨τ, t1⟩
    obtain ⟨h1, -, h2⟩ := hu (as.forall.2 fun i => mem_closure_normalClosure_of_isConj_cusp T (k i))
    rw [← h2 _ ⟨a, ai⟩ n0 g0 k fun i hi => absurd (as i) hi]
    exact h1 l m hl hm
end ProPGrothendieck.CuspidalExtension
