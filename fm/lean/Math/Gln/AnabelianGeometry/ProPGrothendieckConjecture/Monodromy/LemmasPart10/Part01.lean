import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.MainPart05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Complements.Basic

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.X
open ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Module Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} {𝓘 : Set (Set P)}
theorem x_cs {F Γ Γ' : Type} [Field F] [Algebra κ F] [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] {r : ℕ} {C : Fin r → IntermediateField κ F} {ϖ : Γ → κ → κ} {ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)}
    (φ : Γ' →* Γ) (c : Continuous φ) : IsSmoothCurveAction C ϖ ρ → IsSmoothCurveAction C (fun e => ϖ (φ e)) fun e => ρ (φ e) := fun ⟨σ, a, c1, c2⟩ =>
  ⟨σ.comp φ, a ∘ φ, fun i => ⟨(c1 i).1, fun z o => ⟨((c1 i).2 z o).1.preimage c, fun e e' => by simpa using ((c1 i).2 z o).2 (φ e) (φ e')⟩⟩, fun e => c2 _⟩
def MonotoneInFirstFourClauses (T : (_ _ _ _ _ : Prop) → Prop) : Prop := (∀ v c d f a : Prop, v → f → T v c d f a) ∧ ∀ v c d f a v' c' d' f' a' : Prop, (v → v') → (c → c') → (d → d') → (f → f') → T v c d f a → T v' c' d' f' a'
theorem exists_continuous_open_hom_of_ker_le {W A B : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [CompactSpace W] [Group A] [TopologicalSpace A] [T2Space A] [Group B] [TopologicalSpace B] [T2Space B] {a : W →* A} {b : W →* B}
    (ac : Continuous a) (bc : Continuous b) (as : Surjective a) (bs : Surjective b) (k : a.ker ≤ b.ker) : ∃ φ : A →* B, Continuous φ ∧ IsOpenMap φ ∧ ∀ e, φ (a e) = b e := by
  obtain ⟨φ, hφ⟩ : ∃ φ : A →* B, ∀ e, φ (a e) = b e := ⟨a.liftOfSurjective as ⟨b, k⟩, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  exact ⟨φ, (ac.isClosedMap.isQuotientMap ac as).continuous_iff.2 (bc.congr fun e => (hφ e).symm),
    IsOpenMap.of_comp ac as ((congrArg IsOpenMap (funext hφ)).mpr (MonoidHom.isOpenQuotientMap_of_isQuotientMap (bc.isClosedMap.isQuotientMap bc bs)).isOpenMap), hφ⟩
theorem x_tr {T} (hT : MonotoneInFirstFourClauses T) {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] {φ : A →* B} (φc : Continuous φ) (φo : IsOpenMap φ) {ϖ : B → κ → κ} {ϖ' : A → κ → κ} (w : ∀ s, ϖ' s = ϖ (φ s)) {g : B → ℂ_[p]} {S : Set B} {x y : Prop}
    (h : T (IsVirtualCurveTrace ϖ g) (IsCorrespondenceTrace₂ ϖ g) (Dense S) (MonodromyTensorLemmas.FrobeniusSetCondition ϖ S) x) : T (IsVirtualCurveTrace ϖ' (g ∘ φ)) (IsCorrespondenceTrace₂ ϖ' (g ∘ φ)) (Dense (φ ⁻¹' S)) (MonodromyTensorLemmas.FrobeniusSetCondition ϖ' (φ ⁻¹' S)) y := by
  obtain rfl := funext w
  have M : ∀ g : B → ℂ_[p], MonodromyTensorLemmas.IsCurveCohomologyTrace ϖ g → MonodromyTensorLemmas.IsCurveCohomologyTrace (fun s => ϖ (φ s)) (g ∘ φ) := by
    rintro g ⟨F, _, _, _, r, C, ρ, c, d⟩
    exact ⟨F, _, _, ‹_›, r, C, fun e => ρ (φ e), x_cs φ φc c, fun e => d (φ e)⟩
  have N : IsCorrespondenceTrace₂ ϖ g → IsCorrespondenceTrace₂ (fun s => ϖ (φ s)) (g ∘ φ) := by
    rintro ⟨F, _, _, _, r, C, ρ, D, c, d, e⟩
    exact ⟨F, _, _, ‹_›, r, C, fun e => ρ (φ e), D, x_cs φ φc c, d, fun x => e (φ x)⟩
  exact hT.2 _ _ _ _ _ _ _ _ _ _ (Exists.imp fun d h => ⟨h.1, h.2.elim fun g' u => ⟨g' ∘ φ, M g' u.1, M (d • g + g') u.2⟩⟩)
    N (·.preimage φo) (fun ⟨n, n0, h⟩ => ⟨n, n0, fun w q e => h w q (φ e)⟩) h
theorem hasTopPowerWeightCofinally_pullback {P' : Type} [Group P'] [TopologicalSpace P'] [Pf P'] (O : OpenSubgroup P) (r : O.toSubgroup →* P') (fi : FillsCusps 𝓘 r) (O' : Subgroup P') (o' : IsOpen (O' : Set P')) (H' : Submodule ℂ_[p] (O' → ℂ_[p])) (hH' : (H' : Set (O' → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p ∅) :
    ∃ (Q : Subgroup P) (H : Submodule ℂ_[p] (Q → ℂ_[p])) (Φ : H' ≃ₗ[ℂ_[p]] H) (f : Q → O') (le : ∀ x : Q, x.1 ∈ O), (∀ u : O, r u ∈ O' → u.1 ∈ Q) ∧ (H : Set (Q → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : Q | x.1 ∈ ⋃₀ 𝓘} ∧
      (∀ x, (f x).1 = r ⟨x.1, le x⟩) ∧ ∀ l x, (Φ l).1 x = l.1 (f x) := by
  obtain ⟨rc, rs, rk⟩ := fi
  let Qo : OpenSubgroup P := ⟨(O'.comap r).map O.toSubgroup.subtype, by
    show IsOpen (((O'.comap r).map O.toSubgroup.subtype : Subgroup P) : Set P)
    rw [Subgroup.coe_map]
    exact O.isOpen.isOpenMap_subtype_val _ (o'.preimage rc)⟩
  have le : ∀ x : Qo, x.1 ∈ O := fun x => by
    obtain ⟨u, -, e⟩ := x.2
    exact e ▸ u.2
  have hr : ∀ x : Qo, r ⟨x.1, le x⟩ ∈ O' := fun x => by
    obtain ⟨u, hu, e⟩ := x.2
    rw [show (⟨x.1, le x⟩ : O.toSubgroup) = u from Subtype.ext e.symm]
    exact hu
  have mQ : ∀ u : O, r u ∈ O' → u.1 ∈ Qo := fun u hu => ⟨u, hu, rfl⟩
  let ι : Qo →* O.toSubgroup := { toFun := fun x => ⟨x.1, le x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have ιc : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
  have ιi : Injective ι := fun x y e => Subtype.ext (congrArg (fun u : O.toSubgroup => u.1) e)
  let f : Qo →* O' := { toFun := fun x => ⟨r (ι x), hr x⟩, map_one' := Subtype.ext (map_one r), map_mul' := fun x y => Subtype.ext (map_mul r (ι x) (ι y)) }
  have fc : Continuous f := Continuous.subtype_mk (rc.comp ιc) _
  have fs : Surjective f := fun y => by
    obtain ⟨u, a⟩ := rs y.1
    exact ⟨⟨u.1, mQ u (a ▸ y.2)⟩, Subtype.ext a⟩
  have : CompactSpace Qo := isCompact_iff_compactSpace.1 Qo.isClosed.isCompact
  let H := additiveMapsSubmodule p {x : Qo | x.1 ∈ ⋃₀ 𝓘}
  have hH : (H : Set (Qo → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : Qo | x.1 ∈ ⋃₀ 𝓘} := rfl
  have hg : ∀ u : O, u.1 ∈ ⋃₀ 𝓘 → r u = 1 := fun u a => show u ∈ (r.ker : Set O.toSubgroup) from rk ▸ subset_closure (Subgroup.subset_closure a)
  have hk : ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p (insert 1 {x : Qo | x.1 ∈ ⋃₀ 𝓘}), ∀ x, f x = 1 → l x = 0 := fun l a x e =>
    map_eq_zero_of_mem_closure_subgroup_closure ι ιc ιi {u : O.toSubgroup | u.1 ∈ ⋃₀ 𝓘} (fun u hu => ⟨⟨u.1, mQ u (by rw [hg u hu]; exact one_mem _)⟩, rfl⟩) ((hc_insert_one (p := p) {x : Qo | x.1 ∈ ⋃₀ 𝓘}).le a)
      (rk ▸ (show ι x ∈ (r.ker : Set O.toSubgroup) from congrArg Subtype.val e))
  obtain ⟨Φ, hΦ⟩ := lq_bij (S' := insert 1 ∅) f fc fs (fun x a => .inl (Subtype.ext (a.elim (fun e => by rw [e]; exact map_one r) fun b => hg (ι x) b))) (fun y b => ⟨1, Set.mem_insert _ _, (map_one f).trans (b.resolve_right id).symm⟩)
    hk (hH.trans (hc_insert_one _).symm) (hH'.trans (hc_insert_one _).symm)
  exact ⟨Qo.toSubgroup, H, Φ, f, le, mQ, hH, fun _ => rfl, hΦ⟩
theorem layerTraceConditions_of_monodromyClauseRelation [NumberField K] [IsAlgClosure K κ] {T} (hT : MonotoneInFirstFourClauses T) {P' E' : Type} [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] {k : IntermediateField K κ} (xt : IsGaloisExtensionByGroup j π)
    (O : OpenSubgroup P) (r : O.toSubgroup →* P') (fi : FillsCusps 𝓘 r) {j' : P' →* E'} {π' : E' →* (κ ≃ₐ[k] κ)} (xt' : IsGaloisExtensionByGroup j' π')
    (R : OpenSubgroup E) (m : R →* E') (mc : Continuous m) (ms : Surjective m) (RO : ∀ q, j q ∈ R ↔ q ∈ O) (mj : ∀ (u : O) (e : R), e.1 = j u → m e = j' (r u))
    (hπ : ∀ (e : R) y, π' (m e) y = π e.1 y) (lx : MonodromyClauseRelation T p 𝓘 j π) : LayerTraceConditions T p j' π' := by
  rintro U' O' _ H' η' ϖ' hO rfl hH' hϖ' hη'
  obtain ⟨Qo, H, Φ, f, le, mQ, hH, hf, hΦ⟩ := hasTopPowerWeightCofinally_pullback O r fi O' (hO ▸ U'.isOpen.preimage xt'.1) H' hH'
  have : Pf R := CuspidalExtension.profinite_openSubgroup R
  have jR : ∀ x : Qo, j x.1 ∈ R := fun x => (RO _).2 (le x)
  let W : OpenSubgroup R := U'.comap m mc
  let U : OpenSubgroup E := ⟨W.toSubgroup.map (SubgroupClass.subtype R), R.isOpen.isOpenMap_subtype_val _ W.isOpen⟩
  have mf : ∀ x : Qo, m ⟨_, jR x⟩ = j' (f x) := fun x => (mj ⟨x.1, le x⟩ _ rfl).trans (congrArg j' (hf x).symm)
  have eq : Qo = U.toSubgroup.comap j := Subgroup.ext fun x => ⟨fun o => ⟨⟨_, jR ⟨x, o⟩⟩, show m _ ∈ U' from mf ⟨x, o⟩ ▸ hO.le (f ⟨x, o⟩).2, rfl⟩,
    fun ⟨e, o, a⟩ => mQ ⟨x, (RO x).1 (a ▸ e.2)⟩ (hO.ge (show j' _ ∈ U' from mj ⟨x, (RO x).1 (a ▸ e.2)⟩ e a ▸ o))⟩
  have := MeasureValuedCocycles.isProfiniteGroup_galoisGroup K κ
  have : Algebra.IsAlgebraic k κ := have : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic; Algebra.IsAlgebraic.tower_top (K := K) k
  have : CompactSpace W.toSubgroup := isCompact_iff_compactSpace.1 W.isClosed.isCompact
  let a : W.toSubgroup →* U'.toSubgroup.map π' := (π'.comp (m.comp W.toSubgroup.subtype)).codRestrict _ fun e => ⟨_, e.2, rfl⟩
  let b : W.toSubgroup →* U.toSubgroup.map π := (π.comp ((SubgroupClass.subtype R).comp W.toSubgroup.subtype)).codRestrict _ fun e => ⟨_, ⟨_, e.2, rfl⟩, rfl⟩
  have ac : Continuous a := (xt'.2.2.1.comp (mc.comp continuous_subtype_val)).subtype_mk _
  have bc : Continuous b := (xt.2.2.1.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have as : Surjective a := by
    rintro ⟨_, e, o, rfl⟩
    obtain ⟨e, rfl⟩ := ms e
    exact ⟨⟨e, o⟩, rfl⟩
  have bs : Surjective b := by
    rintro ⟨_, _, ⟨e, o, rfl⟩, rfl⟩
    exact ⟨⟨e, o⟩, rfl⟩
  have ab : ∀ e y, (a e).1 y = (b e).1 y := fun e => hπ e.1
  obtain ⟨φ, φc, φo, hφ⟩ := exists_continuous_open_hom_of_ker_le ac bc as bs fun e o => Subtype.ext (AlgEquiv.ext fun y => (ab e y).symm.trans (congrArg (·.1 y) (show a e = 1 from o)))
  choose s hs using bs
  have sa : ∀ e, a (s (b e)) = a e := fun e => Subtype.ext (AlgEquiv.ext fun y => (ab _ y).trans ((congrArg (·.1 y) (hs _)).trans (ab e y).symm))
  obtain ⟨g, S, t, h⟩ := lx U Qo _ H (fun γ => Φ.conj (η' (a (s γ)))) (fun γ => γ.1) eq rfl hH (fun _ => rfl) (by
    rintro _ ⟨e, o, rfl⟩ γ l x y c d
    obtain rfl : b ⟨e, o⟩ = γ := Subtype.ext c
    obtain ⟨l, rfl⟩ := Φ.surjective l
    show (Φ.conj (η' (a (s (b ⟨e, o⟩)))) (Φ l)).1 y = (Φ l).1 x
    rw [sa, LinearEquiv.conj_apply_apply, Φ.symm_apply_apply]
    refine (hΦ _ y).trans ((hη' (m e) o _ l (f x) (f y) rfl ?_).trans (hΦ l x).symm)
    have := congrArg m (Subtype.ext d : (⟨j y, jR y⟩ : R) = e * ⟨j x, jR x⟩ * e⁻¹)
    rwa [map_mul, map_mul, map_inv, mf, mf] at this)
  refine ⟨g ∘ φ, φ ⁻¹' S, as.forall.2 fun e o => ?_, x_tr hT φc φo (as.forall.2 fun e => (hϖ' _).trans (funext fun y => (ab e y).trans (congrArg (·.1 y) (hφ e).symm))) h⟩
  refine Eq.trans ?_ (t _ o)
  rw [LinearMap.trace_conj', hφ, sa]
end ProPGrothendieck.MonodromyTensorLemmas.X
end
noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.X
open ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Module Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem exists_extension_layerTraceConditions : K.ForallExtensionPreservingSubgroupUnion fun _ _ K κ P E _ _ _ _ _ _ _ _ 𝓘 j π _ => ∀ (O : OpenSubgroup P) (P' : Type) [Group P'] [TopologicalSpace P'] [Pf P'] (r : O.toSubgroup →* P'), FillsCusps 𝓘 r →
  ∃ (k : IntermediateField K κ) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (j' : P' →* E') (π' : E' →* (κ ≃ₐ[k] κ)) (R : OpenSubgroup E) (m : R →* E'), FiniteDimensional K k ∧ IsGaloisExtensionByGroup j' π' ∧ Continuous m ∧
    (∀ (u : O) (e : R), e = j u → m e = j' (r u)) ∧ (∀ u ∈ O, j u ∈ R) ∧ (∀ e y, π' (m e) y = π e y) ∧ ∀ (p : ℕ) [Fact p.Prime] T, MonotoneInFirstFourClauses T → MonodromyClauseRelation T p 𝓘 j π → LayerTraceConditions T p j' π' := by
  intro l _ K κ P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π _ xt hI O P' _ _ _ r fi
  obtain ⟨ac, ks, kc⟩ := k_act xt
  have inj := xt.2.1
  have cA : IsClosed (j '' (O : Set P)ᶜ) := (O.isOpen.isClosed_compl.isCompact.image xt.1).isClosed
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one cA.isOpen_compl (by
    rintro ⟨q, hq, e⟩
    exact hq ((inj (e.trans (map_one _).symm)) ▸ O.one_mem))
  have h1 : ∀ q, j q ∈ V.toSubgroup → q ∈ O.toSubgroup := fun q hq => by_contra fun h => hV hq ⟨q, h, rfl⟩
  have wO : ∀ v ∈ V.toSubgroup, ∀ u ∈ O.toSubgroup, ac v u ∈ O.toSubgroup := fun v hv u hu => by
    have : ac v u * u⁻¹ ∈ O.toSubgroup := h1 _ (by
      rw [map_mul, ks, map_inv, show v * j u * v⁻¹ * (j u)⁻¹ = v * (j u * v⁻¹ * (j u)⁻¹) by group]
      exact mul_mem hv ((inferInstance : V.toSubgroup.Normal).conj_mem _ (inv_mem hv) _))
    simpa using mul_mem this hu
  have hg : ∀ u : O.toSubgroup, u.1 ∈ ⋃₀ 𝓘 → r u = 1 := fun u a => show u ∈ (r.ker : Set O.toSubgroup) from fi.2.2 ▸ subset_closure (Subgroup.subset_closure a)
  have h2 : ∀ v ∈ V.toSubgroup, ∀ u : O.toSubgroup, ∃ w : O.toSubgroup, j w = v * j u * v⁻¹ ∧ (r u = 1 → r w = 1) := fun v hv u => by
    let c : O.toSubgroup →* O.toSubgroup := { toFun := fun u => ⟨ac v u.1, wO v hv u.1 u.2⟩, map_one' := Subtype.ext (map_one _), map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
    have cc : Continuous c := Continuous.subtype_mk (kc.comp (continuous_const.prodMk continuous_subtype_val)) _
    have ck : IsClosed ((r.ker.comap c : Subgroup O.toSubgroup) : Set O.toSubgroup) := (isClosed_singleton.preimage fi.1).preimage cc
    refine ⟨c u, ks v u.1, fun e => ?_⟩
    exact closure_minimal ((Subgroup.closure_le (r.ker.comap c)).2 fun w hw => hg (c w) (by
      obtain ⟨z, a, b⟩ := hI v w.1 hw
      rw [← ks] at b
      show ac v w.1 ∈ ⋃₀ 𝓘
      exact inj b ▸ a)) ck (fi.2.2 ▸ (show u ∈ (r.ker : Set O.toSubgroup) from e))
  obtain ⟨R, E', gE, tE, pE, m, j', ms, ji, RO, -, -, mj, mk⟩ := sq_ext (⟨j, xt.1⟩ : P →ₜ* E) inj O.toSubgroup r O.isOpen fi.1 fi.2.1 V.toSubgroup V.isOpen h1 h2
  replace RO : ∀ q, j q ∈ R ↔ q ∈ O := RO
  replace mj : ∀ (u : O) (e : R), e.1 = j u → m e = j' (r u) := mj
  replace mk : ∀ e : R, m e = 1 → ∃ u : O, e.1 = j u := mk
  have : Pf R := CuspidalExtension.profinite_openSubgroup R
  let f : R →* (κ ≃ₐ[K] κ) := π.comp (SubgroupClass.subtype R)
  have cf : Continuous f := xt.2.2.1.comp continuous_subtype_val
  have of : IsOpen (f.range : Set (κ ≃ₐ[K] κ)) := by
    have q : Topology.IsQuotientMap π := xt.2.2.1.isClosedMap.isQuotientMap xt.2.2.1 xt.2.2.2.1
    have := (MonoidHom.isOpenQuotientMap_of_isQuotientMap q).isOpenMap _ R.isOpen
    convert this using 1
    ext s
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e, e.2, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, he⟩, rfl⟩
  obtain ⟨k, φ, fd, cφ, sφ, aφ⟩ := sq_gal f cf of
  have jπ : ∀ q, π (j q) = 1 := fun q => xt.2.2.2.2.ge ⟨q, rfl⟩
  let π₀ : E' →* (κ ≃ₐ[k] κ) := m.toMonoidHom.liftOfSurjective ms ⟨φ, fun e he => by
    obtain ⟨u, h⟩ := mk e he
    refine MonoidHom.mem_ker.2 (AlgEquiv.ext fun y => ?_)
    rw [aφ]
    change π e.1 y = y
    rw [h, jπ]
    rfl⟩
  have a : ∀ e, π₀ (m e) = φ e := fun e => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ e
  have qm : Topology.IsQuotientMap m := m.continuous.isClosedMap.isQuotientMap m.continuous ms
  have cπ : Continuous π₀ := qm.continuous_iff.2 (cφ.congr fun e => (a e).symm)
  have b : ∀ (e : R) y, π₀ (m e) y = π e.1 y := fun e y => by rw [a, aφ]; rfl
  have ex : ∀ e', π₀ e' = 1 ↔ ∃ d, j' d = e' := fun e' => by
    obtain ⟨e, rfl⟩ := ms e'
    constructor
    · intro h
      obtain ⟨q, hq⟩ := xt.2.2.2.2.le (show e.1 ∈ π.ker from AlgEquiv.ext fun y => by rw [← b, h]; rfl)
      have qO : q ∈ O := (RO q).1 (hq ▸ e.2)
      exact ⟨r ⟨q, qO⟩, (mj ⟨q, qO⟩ e hq.symm).symm⟩
    · rintro ⟨d, hd⟩
      obtain ⟨u, rfl⟩ := fi.2.1 d
      rw [← hd, ← mj u ⟨j u, (RO _).2 u.2⟩ rfl]
      exact AlgEquiv.ext fun y => by rw [b, jπ]; rfl
  have su : Surjective π₀ := fun s => by
    obtain ⟨e, rfl⟩ := sφ s
    exact ⟨m e, a e⟩
  have xt' : IsGaloisExtensionByGroup j'.toMonoidHom π₀ := ⟨j'.continuous, ji, cπ, su, Subgroup.ext fun e' => MonoidHom.mem_ker.trans ((ex e').trans MonoidHom.mem_range.symm)⟩
  exact ⟨k, E', gE, tE, pE, j'.toMonoidHom, π₀, R, m.toMonoidHom, fd, xt', m.continuous, mj, fun u hu => (RO u).2 hu, b, fun q _ T hT lx =>
    layerTraceConditions_of_monodromyClauseRelation hT xt O r fi xt' R m.toMonoidHom m.continuous ms RO mj b lx⟩
end ProPGrothendieck.MonodromyTensorLemmas.X
end
namespace ProPGrothendieck.MonodromyTensorLemmas.X
open ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
def LevelsAreCurvesNearOneFiveClauses (T : (_ _ _ _ _ : Prop) → Prop) : Prop := K.ForallExtensionPreservingSubgroupUnion fun l _ _ κ P E _ _ _ _ _ _ _ _ 𝓘 j π _ => IsHyperbolicCurveGroup₂ l 𝓘 → {p | ∃ _ : Fact (Nat.Prime p), MonodromyClauseRelation T p 𝓘 j π}.Infinite → ∀ [CharZero κ] [IsAlgClosed κ] (c : E →* MulAut P), (∀ e q, j (c e q) = e * j q * e⁻¹) → ∀ v : TowerLevels₃.ProPLevel l (⋃₀ 𝓘), ∃ X, v.ActsOnLevelTowerNearOne π c X
end ProPGrothendieck.MonodromyTensorLemmas.X
