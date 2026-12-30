import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Complements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
open Module Function Filter Topology ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem isOpenMap_of_isOpen_range₄ {Δ E : Type} [Group Δ] [TopologicalSpace Δ] [Pf Δ] [Group E] [TopologicalSpace E] [Pf E] {f : Δ →* E} (c : Continuous f) (o : IsOpen (f.range : Set E)) : IsOpenMap f :=
  have k : Continuous f.rangeRestrict := c.subtype_mk _
  o.isOpenMap_subtype_val.comp (MonoidHom.isOpenQuotientMap_of_isQuotientMap (k.isClosedMap.isQuotientMap k f.rangeRestrict_surjective)).isOpenMap
variable {p : ℕ} [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)}
omit [Pf P] in
theorem m_hc (O : OpenSubgroup P) : AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ ({{1}} : Set (Set P))} = AbsoluteGenusZero.PadicComplexHoms p ∅ := Set.ext fun _ => ⟨fun w => ⟨w.1, w.2.1, nofun⟩, fun w => ⟨w.1, w.2.1, fun y v => by rw [show y = 1 by simpa using v]; exact lq_one w⟩⟩
omit [Pf P] in
theorem m_op [Algebra.IsAlgebraic K κ] (x : IsGaloisExtensionByGroup j π) {Δ : Type} [Group Δ] {f : Δ →* E} (o : IsOpen (f.range : Set E)) : IsOpen ((π.comp f).range : Set (κ ≃ₐ[K] κ)) := by
  rw [MonoidHom.range_comp]
  exact (MonoidHom.isOpenQuotientMap_of_isQuotientMap (x.2.2.1.isClosedMap.isQuotientMap x.2.2.1 x.2.2.2.1)).isOpenMap _ o
theorem layerCohomologyFromCurves_of_motivic [IsAlgClosed κ] (x : IsGaloisExtensionByGroup j π) (lx : LayerCohomologyPowerIsMotivic p {{1}} j π) : LayerCohomologyFromCurves p j π := fun O => by
  classical
  obtain ⟨Γ, Δ, _, H, ϖ, η, h1, h2, h3, h4, h5⟩ := k_dat (p := p) x O
  have o := isOpen_layer_stabilizer x O Γ h1
  have : Pf Γ := SO.V.profinite_of_isClosed₃ (Γ.isClosed_of_isOpen o)
  rcases eq_or_ne H ⊥ with rfl | h0
  · exact ⟨Γ, κ, _, _, this, _, .id κ, ‹_›, Γ.subtype, 0, Fin.elim0, 1, 1, 1, 0, continuous_subtype_val, by simpa using o, by rw [← m_hc, ← h3]; simp, (·.elim0), fun e => ⟨(·.elim0), fun y => ((h1 _).1 e.2 y).imp fun _ w => ⟨w, fun _ => rfl⟩⟩⟩
  obtain ⟨F, _, _, _, r, C, ε, d, T, ⟨σ, a, ρ, m1, m2, -, m3, m4, m5⟩, inj⟩ := lx O Γ Δ H ϖ η h1 h2 h3 h4 h5 h0
  obtain ⟨S, s1, s2⟩ : ∃ S : CurveHomProduct p C →ₗ[ℂ_[p]] H, Surjective S ∧ ∀ e v, S (ρ e v) = η e (S v) := by
    let Θ : (Fin d → H) →ₗ[ℂ_[p]] CurveHomProduct p C := ∑ i, T i ∘ₗ .proj i
    have t : ∀ w, Θ w = ∑ i, T i (w i) := fun w => by simp [Θ]
    have ti : Injective Θ := (funext t).symm ▸ inj
    have t1 : ∀ i x, Θ (Pi.single i x) = T i x := fun i x => by simp [t, Pi.single_apply, apply_ite]
    have rg : ∀ v, ε v ∈ Θ.range := fun v => (m5.trans_le (iSup₂_le (by rintro _ ⟨i, rfl⟩ _ ⟨x, rfl⟩; exact ⟨_, t1 i x⟩))) ⟨v, rfl⟩
    let U := (LinearEquiv.ofInjective Θ ti).symm.toLinearMap ∘ₗ ε.codRestrict _ rg
    have u : ∀ v, Θ (U v) = ε v := fun v => LinearEquiv.ofInjective_symm_apply Θ (h := ti) _
    clear_value U
    obtain ⟨i⟩ : Nonempty (Fin d) := not_isEmpty_iff.1 fun _ => m4 (LinearMap.ext fun v => (u v).symm.trans ((t _).trans (Fintype.sum_empty _)))
    refine ⟨.proj i ∘ₗ U, fun x => ⟨T i x, (congrFun (ti ((u _).trans (Eq.trans ?_ (t1 i x).symm))) i).trans (Pi.single_eq_same _ _)⟩, fun e v => congrFun (ti (a₁ := U (ρ e v)) (a₂ := fun i => η e (U v i)) ?_) i⟩
    · obtain ⟨v, w⟩ := m5.ge (le_iSup₂ (f := fun B (_ : B ∈ Set.range T) => B.range) _ ⟨i, rfl⟩ ⟨x, rfl⟩)
      exact w ▸ LinearMap.congr_fun m3 v
    rw [u, show ε (ρ e v) = ρ e (ε v) from LinearMap.congr_fun (m2 e).2.1 v, ← u, t, t, map_sum]
    exact Finset.sum_congr rfl fun i _ => (LinearMap.congr_fun ((m2 e).2.2 _ ⟨i, rfl⟩) _).symm
  exact ⟨Γ, F, _, _, this, _, _, ‹_›, Γ.subtype, r, C, σ.comp (QuotientGroup.mk' Δ), (a ·), (ρ ·), H.subtype ∘ₗ S, continuous_subtype_val, by simpa using o, by rw [← m_hc, ← h3, LinearMap.coe_comp, s1.range_comp]; simp,
    fun i => ⟨(m1 i).1, fun z m => ⟨((m1 i).2 z m).1.preimage QuotientGroup.continuous_mk, fun e e' => ((m1 i).2 z m).2 e e'⟩⟩, fun e => ⟨h4 e ▸ (m2 e).1, fun y => ((h1 _).1 e.2 y).imp fun z w => ⟨w, fun v => (congrArg (·.1 z) (s2 e v)).trans (h5 e _ y z w)⟩⟩⟩
section
variable {K' : Type} [Field K'] [Algebra K' κ] {R : OpenSubgroup E} {j' : P →* R} {π' : R →* (κ ≃ₐ[K'] κ)} (hj : ∀ y, (j' y).1 = j y) (hπ : ∀ e y, π' e y = π e y)
include hj hπ
omit [Pf P] in
theorem layerCohomologyFromCurves_open_part (h : LayerCohomologyFromCurves p j π) : LayerCohomologyFromCurves p j' π' := fun O => by
  obtain ⟨Δ, F, _, _, _, _, _, _, f, r, C, σ, a, ρ, S, cf, of, rS, m1, m2⟩ := h O
  refine ⟨R.toSubgroup.comap f, F, _, _, SO.V.profinite_of_isClosed₃ (R.isClosed.preimage cf), _, _, ‹_›, f.subgroupComap _, r, C, σ.comp (Subgroup.subtype _), (a ·), (ρ ·), S, (cf.comp continuous_subtype_val).subtype_mk _, ?_, rS,
    fun i => ⟨(m1 i).1, fun z m => ⟨((m1 i).2 z m).1.preimage continuous_subtype_val, fun e e' => ((m1 i).2 z m).2 e e'⟩⟩, fun e => ⟨(funext (hπ _)).symm ▸ (m2 e).1, fun y => ((m2 e).2 y).imp fun z w => ⟨Subtype.ext ((hj _).trans (w.1.trans (by rw [← hj]; rfl))), w.2⟩⟩⟩
  convert of.preimage (continuous_subtype_val (p := (· ∈ R))) using 1
  exact Set.ext fun e => ⟨fun ⟨d, w⟩ => ⟨d, congrArg Subtype.val w⟩, fun ⟨d, w⟩ => ⟨⟨d, show f d ∈ R from w ▸ e.2⟩, Subtype.ext w⟩⟩
theorem isMotivicExtension_open_part (x : IsGaloisExtensionByGroup j π) (h : IsMotivicExtension p j π) : IsMotivicExtension p j' π' := fun O ψ Γ' H' η' lc pw a1 a2 a3 h0 top => by
  obtain ⟨k, ke, kc⟩ := k_act x
  obtain ⟨Γ, H, η, b1, b2, b3⟩ := exists_character_eigenspace_representation x.2.1 k (fun e => kc.comp (.prodMk_right e)) ke O ψ
  obtain rfl : H' = H := Submodule.ext fun l => (a2 l).trans (b2 l).symm
  have K0 : ∀ (e : R) (x y : P), j' y = e * j' x * e⁻¹ → j y = e * j x * e.1⁻¹ := fun e x y w => by simpa [hj] using congrArg Subtype.val w
  let φ : Γ' →* Γ := ((SubgroupClass.subtype R).comp Γ'.subtype).codRestrict Γ fun e => (b1 _).2 fun y => ((a1 _).1 e.2 y).imp fun _ w => ⟨K0 _ _ _ w.1, w.2⟩
  have he : ∀ e, η' e = η (φ e) := fun e => LinearMap.ext fun l => Subtype.ext (funext fun y => by
    obtain ⟨x, c, d⟩ := (a1 _).1 (inv_mem e.2) y
    have c' : j' y.1 = e.1 * j' x * e.1⁻¹ := by rw [c]; group
    exact (a3 e l ⟨x, d.trans y.2⟩ y c').trans (b3 (φ e) l ⟨x, d.trans y.2⟩ y (K0 _ _ _ c')).symm)
  exact motivic_of_linearEquiv φ ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) (.refl _ _) (fun e => funext (hπ e.1)) (fun e l => he e ▸ rfl)
    (h O ψ Γ H' η lc pw b1 b2 b3 h0 (eq_top_iff.2 (top.ge.trans (Algebra.adjoin_mono (by rintro _ ⟨e, rfl⟩; exact ⟨_, (he e).symm⟩)))))
end
variable {Q E' : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group E'] [TopologicalSpace E'] [Pf E'] {j' : Q →* E'} {π' : E' →* (κ ≃ₐ[K] κ)} {t : P →* Q} {φ : E →* E'}
  (tc : Continuous t) (ts : Surjective t) (tk : ∀ x, t x = 1 ↔ x ∈ sInf (pcS p P)) (mc : Continuous φ) (ms : Surjective φ) (hm : ∀ y, φ (j y) = j' (t y)) (hπ : ∀ e, π' (φ e) = π e)
include tc ts tk
theorem m_bij (O : OpenSubgroup Q) : ∃ Φ : additiveMapsSubmodule p (∅ : Set O) ≃ₗ[ℂ_[p]] additiveMapsSubmodule p (∅ : Set (O.comap t tc)), ∀ l x, (Φ l).1 x = l.1 ⟨t x, x.2⟩ :=
  have : CompactSpace (O.comap t tc) := isCompact_iff_compactSpace.1 (O.comap t tc).isClosed.isCompact
  lq_bij (G := O.comap t tc) (G' := O) (t.subgroupComap O.toSubgroup) ((tc.comp continuous_subtype_val).subtype_mk _) (fun y => (ts y).elim fun u a => ⟨⟨u, show t u ∈ O from a ▸ y.2⟩, Subtype.ext a⟩) (S := ∅) (S' := ∅) nofun nofun
    (fun _ a x e => apply_eq_zero_of_mem_proP_kernel _ (fun x hx => show t x ∈ O from (tk x).2 hx ▸ one_mem _) a x ((tk _).1 (congrArg Subtype.val e))) rfl rfl
include mc ms hm hπ
theorem layerCohomologyFromCurves_proP_quotient (h : LayerCohomologyFromCurves p j π) : LayerCohomologyFromCurves p j' π' := fun O => by
  obtain ⟨Δ, F, _, _, _, _, _, _, f, r, C, σ, a, ρ, S, cf, of, rS, m1, m2⟩ := h (O.comap t tc)
  obtain ⟨Φ, hΦ⟩ := m_bij tc ts tk O
  let S' := Φ.symm.toLinearMap ∘ₗ S.codRestrict _ fun v => rS.le ⟨v, rfl⟩
  have e1 : ∀ v (x : O.comap t tc), (S' v).1 ⟨t x, x.2⟩ = S v x := fun v x => (hΦ _ x).symm.trans (congrArg (·.1 x) (Φ.apply_symm_apply _))
  refine ⟨Δ, F, _, _, ‹_›, _, _, ‹_›, φ.comp f, r, C, σ, a, ρ, Submodule.subtype _ ∘ₗ S', mc.comp cf, MonoidHom.range_comp φ f ▸ isOpenMap_of_isOpen_range₄ mc (by simp [ms.range_eq]) _ of, subset_antisymm (by rintro _ ⟨v, rfl⟩; exact (S' v).2) fun l m => ?_, m1,
    fun e => ⟨(hπ (f e)).symm ▸ (m2 e).1, fun ⟨y, u⟩ => ?_⟩⟩
  · obtain ⟨v, w⟩ := rS.ge (Φ ⟨l, m⟩).2
    exact ⟨v, congrArg Subtype.val (show S' v = ⟨l, m⟩ from Φ.symm_apply_eq.2 (Subtype.ext w))⟩
  obtain ⟨y, rfl⟩ := ts y
  obtain ⟨z, w, k⟩ := (m2 e).2 ⟨y, u⟩
  exact ⟨⟨t z, z.2⟩, by simpa [hm] using congrArg φ w, fun v => (e1 _ z).trans ((k v).trans (e1 v ⟨y, u⟩).symm)⟩
omit [Pf E'] in
set_option maxHeartbeats 800000 in
theorem motivic_proP_quotient_of_isMotivicExtension (x : IsGaloisExtensionByGroup j π) (x' : IsGaloisExtensionByGroup j' π') (pr : ∀ O : OpenSubgroup Q, ∃ e, O.toSubgroup.index = p ^ e) (h : IsMotivicExtension p j π) : MotivesOverCompactGroup p j' π' := fun O ψ' Γ' H' η' lc a1 a2 a3 h0 top => by
  obtain ⟨k, ke, kc⟩ := k_act x
  let f : O.comap t tc →* O := t.subgroupComap O.toSubgroup
  have fc : Continuous f := (tc.comp continuous_subtype_val).subtype_mk _
  have fs : Surjective f := fun y => (ts y).elim fun u a => ⟨⟨u, show t u ∈ O from a ▸ y.2⟩, Subtype.ext a⟩
  let ψ := ψ'.comp f
  let N : OpenSubgroup Q := ⟨ψ'.ker.map (SubgroupClass.subtype O), O.isOpen.isOpenMap_subtype_val _ (lc.isOpen_fiber 1)⟩
  let f₀ : ψ.ker →* ψ'.ker := f.subgroupComap ψ'.ker
  have fd : ∀ d x, f₀ (MulAut.conjNormal d x) = MulAut.conjNormal (f d) (f₀ x) := fun d x => Subtype.ext (show f (d * x * d⁻¹) = f d * f x * (f d)⁻¹ by rw [map_mul, map_mul, map_inv])
  have fs₀ : Surjective f₀ := fun y => (fs y).elim fun u a => ⟨⟨u, show f u ∈ ψ'.ker from a ▸ y.2⟩, Subtype.ext a⟩
  have : CompactSpace (O.comap t tc) := isCompact_iff_compactSpace.1 (O.comap t tc).isClosed.isCompact
  have : CompactSpace ψ.ker := isCompact_iff_compactSpace.1 ((lc.comp_continuous fc).isClosed_fiber 1).isCompact
  have nq : ∀ y : N.comap t tc, ∃ m : t y ∈ O, ψ' ⟨_, m⟩ = 1 := fun ⟨y, u, a, b⟩ => ⟨b ▸ u.2, (congrArg ψ' (Subtype.ext b.symm)).trans a⟩
  obtain ⟨Ψ, hΨ⟩ := lq_bij (S := ∅) (S' := ∅) (H := additiveMapsSubmodule p ∅) (H' := additiveMapsSubmodule p ∅) f₀ ((fc.comp continuous_subtype_val).subtype_mk _) fs₀ nofun nofun (fun l a y e => apply_eq_zero_of_mem_proP_kernel (N.comap t tc) (fun x hx => show t x ∈ N from (tk x).2 hx ▸ one_mem _) (S := ∅)
    (l := fun y => l ⟨⟨y, (nq y).1⟩, (nq y).2⟩) ⟨a.1.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _), fun _ _ => a.2.1 ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩, nofun⟩ ⟨y, f y, y.2, rfl⟩ ((tk _).1 (congrArg (·.1.1) e))) rfl rfl
  obtain ⟨Γ, H, η, b1, b2, b3⟩ := exists_character_eigenspace_representation x.2.1 k (fun e => kc.comp (.prodMk_right e)) ke (O.comap t tc) ψ
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : H' ≃ₗ[ℂ_[p]] H, ∀ l x, (Φ l).1 x = l.1 (f₀ x) := by
    refine ⟨.ofBijective ((LinearMap.funLeft _ _ f₀).restrict fun l u => (b2 _).2 ⟨(congrArg (· ∈ _) (funext (hΨ ⟨l, ((a2 l).1 u).1⟩))).mp (Ψ _).2, fun d x => (congrArg l (fd d x)).trans (((a2 l).1 u).2 _ _)⟩)
      ⟨fun l l' e => Subtype.ext (fs₀.injective_comp_right (congrArg (·.1) e)), fun l => ?_⟩, fun l x => rfl⟩
    obtain ⟨l', e⟩ := Ψ.surjective ⟨l, ((b2 _).1 l.2).1⟩
    replace e : ∀ x, l'.1 (f₀ x) = l.1 x := fun x => (hΨ l' x).symm.trans (congrArg (·.1 x) e)
    exact ⟨⟨l', (a2 _).2 ⟨l'.2, fs.forall.2 fun d => fs₀.forall.2 fun x => by rw [← fd, e, e]; exact ((b2 _).1 l.2).2 d x⟩⟩, Subtype.ext (funext e)⟩
  have K2 : ∀ {e x y}, j y = e * j x * e⁻¹ → j' (t y) = φ e * j' (t x) * (φ e)⁻¹ := fun o => by simpa [hm] using congrArg φ o
  have K1 : ∀ e, e ∈ Γ ↔ φ e ∈ Γ' := fun e => (b1 e).trans (.trans ⟨fun w => fs.forall.2 fun y => (w y).elim fun z o => ⟨f z, K2 o.1, o.2⟩, fun w y => (w (f y)).elim fun z o =>
    have q : z.1 = t (k e y) := x'.2.1 (o.1.trans (K2 (ke e y)).symm)
    ⟨⟨k e y, show t _ ∈ O from q ▸ z.2⟩, ke e y, (congrArg ψ' (Subtype.ext q.symm)).trans o.2⟩⟩ (a1 _).symm)
  let u : Γ →* Γ' := (φ.comp Γ.subtype).codRestrict _ fun e => (K1 e).1 e.2
  have us : Surjective u := fun e => (ms e).elim fun d w => ⟨⟨d, (K1 d).2 (w ▸ e.2)⟩, Subtype.ext w⟩
  have he : ∀ e l, Φ (η' (u e) l) = η e (Φ l) := fun e l => Subtype.ext (funext fun y => by
    obtain ⟨x, c, d⟩ := (b1 _).1 (inv_mem e.2) y
    have c' : j y.1 = e.1 * j x * e.1⁻¹ := by rw [c]; group
    rw [hΦ, b3 e (Φ l) ⟨x, d.trans y.2⟩ y c', hΦ]
    exact a3 _ l _ _ (K2 c'))
  have := Submodule.nontrivial_iff_ne_bot.2 h0
  have ht : Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ := by
    have := congrArg (Subalgebra.map (Φ.conjAlgEquiv ℂ_[p]).toAlgHom) top
    rw [AlgHom.map_adjoin, Algebra.map_top, (AlgHom.range_eq_top _).2 (Φ.conjAlgEquiv ℂ_[p]).surjective] at this
    refine eq_top_iff.2 (this.ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    obtain ⟨e, rfl⟩ := us e
    exact ⟨e, LinearMap.ext (Φ.surjective.forall.2 fun l => (he e l).symm.trans (congrArg (fun w => Φ (η' _ w)) (Φ.symm_apply_apply l).symm))⟩
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one N.isOpen N.one_mem
  have cj := x.1
  refine ⟨Γ, _, _, inferInstance, isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_), u, (mc.comp continuous_subtype_val).subtype_mk _, us, fs.range_comp ψ' ▸ motivic_of_linearEquiv (.id _) continuous_id Φ (fun e => congrArg _ (hπ e)) he
    (h _ ψ Γ H η (lc.comp_continuous fc) ((pr W.toOpenSubgroup).imp fun n e => MonoidHom.ext fun y => ?_) b1 b2 b3 (Submodule.nontrivial_iff_ne_bot.1 Φ.injective.nontrivial) ht)⟩
  · rw [show (Γ : Set E) = ⋂ x : O.comap t tc, (fun e => e * j x * e⁻¹) ⁻¹' ((fun y : O.comap t tc => j y) '' {y | ψ y = ψ x}) from Set.ext fun e => (b1 e).trans (by rw [Set.mem_iInter]; exact forall_congr' fun _ => exists_congr fun _ => and_comm)]
    exact isClosed_iInter fun x => ((((lc.comp_continuous fc).isClosed_fiber _).isCompact.image (cj.comp continuous_subtype_val)).isClosed).preimage (by fun_prop)
  obtain ⟨z, a, b⟩ := w (e ▸ W.toSubgroup.pow_index_mem (t y))
  exact (map_pow ψ' _ _).symm.trans ((congrArg ψ' (Subtype.ext b.symm)).trans a)
omit tc ts tk mc ms hm hπ
theorem unramifiedConsequence_of_unramified_almost_everywhere (ua : CurveUnramifiedAlmostEverywhere) : SecondUnramifiedConsequence := by
  intro q _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ _ q2 x _ _ m O
  classical
  have := IsAlgClosure.isAlgClosed K (K := κ)
  obtain ⟨Δ, F, _, _, _, _, _, _, f, r, C, σ, α, ρ, S, cf, of, rS, h1, h2⟩ := m O
  choose t c hu using fun i => ua q K κ F (C i) q2 (h1 i).1
  have o : ∀ i, ∀ z ∈ C i, ∀ᶠ e in 𝓝 1, σ e i = i ∧ α e i z = z := fun i z m => ((h1 i).2 z m).1.mem_nhds ⟨by simp, by simpa [eq_comm] using ((h1 i).2 z m).2 1 1⟩
  have ev : ∀ᶠ e in 𝓝 (1 : Δ), ∀ i, σ e i = i ∧ ∀ z ∈ t i, α e i z = z :=
    eventually_all.2 fun i => ((o i 0 (zero_mem _)).and ((t i).eventually_all.2 fun z _ => o i z z.2)).mono fun e h => ⟨h.1.1, fun z m => (h.2 z m).2⟩
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := interior _) isOpen_interior (mem_interior_iff_mem_nhds.2 (f.map_one ▸ (isOpenMap_of_isOpen_range₄ cf of).image_mem_nhds ev))
  refine ⟨Finset.univ.biUnion c, W.toOpenSubgroup, fun e he A hc hi l hl y z k => ?_⟩
  obtain ⟨n, hn, rfl⟩ := interior_subset (w he)
  have r1 : ∀ v, ρ n v = v := fun v => funext fun i => Subtype.ext (funext fun w => by
    have sy := (h2 n).1 i
    rw [(hn i).1] at sy
    let u : Ge (C i) := ⟨.ofRingEquiv (f := ((α n i).trans w.1.toRingEquiv).trans (α n i).symm) fun z => (α n i).symm_apply_eq.2 (w.1.commutes ⟨_, (sy.2.1 _).2 z.2⟩), algEquiv_mem_geometric_group _⟩
    have f' : ∀ z, w.1 (α n i z) = α n i (u.1 z) := fun z => ((α n i).apply_symm_apply _).symm
    exact (sy.2.2 v u w f').trans (hu i A (α n i) _ (fun _ h => hc (by simpa using ⟨i, h⟩)) hi sy.1 (fun z h => (hn i).2 z h) _ (mem_hasTopPowerWeightCofinally_of_mem_span (v i).2) u w f').symm)
  obtain ⟨v, rfl⟩ := rS.ge hl
  obtain ⟨z', k', e⟩ := (h2 n).2 y
  rw [← e, r1, Subtype.ext (x.2.1 (k.trans k'.symm))]
end ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
