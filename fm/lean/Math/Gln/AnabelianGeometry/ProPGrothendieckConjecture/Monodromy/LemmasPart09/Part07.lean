import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open Module NumberField ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MonodromyTensorLemmas.A Filter Topology
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Γ K Ω F : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω] [Field F] [Algebra Ω F] [IsAlgClosed F] [IsTopologicalGroup Γ] {r : ℕ} {C : Fin r → IntermediateField Ω F} {ϖ : Γ → Ω → Ω} {σ : Γ →* Equiv.Perm (Fin r)} {a : Γ → Fin r → RingAut F} {ρ : Γ → End ℂ_[p] (CurveHomProduct p C)}
  (m1 : ∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (m2 : ∀ e, IsCurvePermutingAction C (ϖ e) (σ e) (a e) (ρ e))
include m1 m2
variable (K) in
include K in
theorem curve_action_continuous_rep : FiniteDimensional ℂ_[p] (CurveHomProduct p C) ∧ (∃ ρ' : Γ →* End ℂ_[p] (CurveHomProduct p C), ρ' = ρ) ∧ ∀ l k v, Continuous fun e => (ρ e l k).1 v := by
  classical
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := Algebra.IsAlgebraic.trans ℚ K Ω
  choose g x _ b1 b2 using fun i => AbsoluteGenusZero.completeCurveMapsFreeValues_holds p Ω F (C i) ⟨(IsAlgClosed.lift : Ω →ₐ[ℚ] Qb p)⟩ (m1 i).1
  have vl e i k (h : σ e i = k) (γ : RingAut F) (o : ∀ z ∈ C i, γ z = a e i z) l (u : Ge (C i)) (v : Ge (C k)) (q : ∀ z, v.1 (γ z) = γ (u.1 z)) : (ρ e l k).1 v = (l i).1 u := by
    subst h
    let w : Ge (C i) := ⟨.ofRingEquiv (f := (a e i)⁻¹ * γ) fun z => (a e i).symm_apply_eq.2 (o z z.2), algEquiv_mem_geometricGroup _⟩
    exact ((m2 e i).2.2 l (w * u * w⁻¹) v fun z => ((congrArg v.1 (γ.apply_symm_apply _).symm).trans (q _)).trans ((a e i).apply_symm_apply _).symm).trans (hc_apply_conj (mem_hc_of_mem_span _) _ _)
  have bk e k (v : Ge (C k)) : ∃ i, σ e i = k ∧ ∃ u : Ge (C i), ∀ z, v.1 (a e i z) = a e i (u.1 z) := by
    obtain ⟨i, rfl⟩ := (σ e).surjective k
    exact ⟨i, rfl, exists_intertwining_geometric_element (m2 e) i v⟩
  have a1 i z (o : z ∈ C i) : z = a 1 i z := by simpa using ((m1 i).2 z o).2 1 1
  have o1 i z (o : z ∈ C i) : ∀ᶠ e in 𝓝 (1 : Γ), σ e i = i ∧ a e i z = z := ((m1 i).2 z o).1.mem_nhds ⟨by simp, (a1 i z o).symm⟩
  have r1 l k v : (ρ 1 l k).1 v = (l k).1 v := vl 1 k k (by simp) 1 (a1 k) l v v fun _ => rfl
  have rm e' e l k v : (ρ (e' * e) l k).1 v = (ρ e' (ρ e l) k).1 v := by
    obtain ⟨j, rfl, u', q'⟩ := bk e' k v
    obtain ⟨i, rfl, u, q⟩ := bk e j u'
    rw [(m2 e' _).2.2 _ _ _ q', (m2 e _).2.2 _ _ _ q]
    exact vl _ i _ (by simp) (a e' (σ e i) * a e i) (fun z o => (((m1 i).2 z o).2 e e').symm) l u v fun z => (q' _).trans (congrArg _ (q z))
  refine ⟨@Module.Finite.pi _ _ _ _ _ _ _ fun i => .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] (x i) ∘ₗ Submodule.subtype _) fun l m o => Subtype.ext ((b2 i).injOn (mem_hc_of_mem_span l) (mem_hc_of_mem_span m) o),
    ⟨⟨⟨ρ, by ext l k v; exact r1 ..⟩, fun _ _ => by ext l k v; exact rm ..⟩, rfl⟩, fun l k v => continuous_iff_continuousAt.2 fun e => ?_⟩
  · suffices ∀ l, Tendsto (fun e => (ρ e l k).1 v) (𝓝 1) (𝓝 ((l k).1 v)) from ((this (ρ e l)).comp ((continuous_mul_const e⁻¹).tendsto' e 1 (by simp))).congr fun y => (rm ..).symm.trans (by simp)
    intro l s o
    obtain ⟨t, t1, t2⟩ := (mem_nhds_induced ..).1 ((((mem_hc_of_mem_span (l k)).1.comp (continuous_const_mul v)).tendsto' 1 _ (by simp)) o)
    obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff ..).1 t1
    have := (m1 k).1.2.2.2.1
    let B := Finset.univ.image fun i => (finBasis (C k) E i).1
    obtain ⟨J, hJ⟩ := N.exists_finset_algEquiv_inverting (C := C k) (B ∪ B.image v.1)
    refine mem_of_superset (f := 𝓝 (1 : Γ)) ((o1 k 0 (zero_mem _)).and (J.eventually_all.2 fun z _ => o1 k z z.2)) fun e ⟨⟨e1, _⟩, e2⟩ => ?_
    obtain ⟨w, hw⟩ := hJ (a e k) fun z m => (e2 z m).2
    have st z : a e k z ∈ C k ↔ z ∈ C k := by simpa only [e1] using (m2 e k).2.1 z
    let γ := w.toRingEquiv * a e k
    have q z (m : z ∈ C k) : γ z = a e k z := w.commutes ⟨_, (st z).2 m⟩
    let u : Ge (C k) := ⟨.ofRingEquiv (f := γ⁻¹ * v.1.toRingEquiv * γ) fun z => γ.symm_apply_eq.2 (v.1.commutes ⟨_, (congrArg (· ∈ C k) (q z z.2)).mpr ((st z).2 z.2)⟩), algEquiv_mem_geometricGroup _⟩
    have := t2 (a := v⁻¹ * u) (h fun z => LinearMap.congr_fun ((finBasis (C k) E).ext (f₁ := (v⁻¹ * u).1.toLinearMap ∘ₗ E.val.toLinearMap) (f₂ := E.val.toLinearMap) fun i => v.1.symm_apply_eq.2 (γ.symm_apply_eq.2
      ((congrArg v.1 (hw _ (by simp [B]))).trans (hw _ (by simp [B])).symm))) z)
    simpa [vl e k k e1 γ q l u v fun z => (γ.apply_symm_apply _).symm] using this
end
theorem continuous_trace_mul_of_separating {C V X Γ : Type} [Field C] [TopologicalSpace C] [IsTopologicalRing C] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [TopologicalSpace Γ] (ev : X → Dual C V) (h : ∀ v, (∀ x, ev x v = 0) → v = 0) {ρ : Γ → End C V}
    (c : ∀ x v, Continuous fun e => ev x (ρ e v)) (B : End C V) : Continuous fun e => (B * ρ e).trace C V := by
  obtain ⟨n, x, b, hb⟩ := a_ev ev h
  simp only [LinearMap.trace_eq_matrix_trace C b, LinearMap.toMatrix_mul]
  exact (continuous_const.matrix_mul (continuous_matrix fun i j => by simpa only [LinearMap.toMatrix_apply, hb] using c _ _)).matrix_trace
theorem trace_mul_eq_trace_of_projection {k W H : Type} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W] [AddCommGroup H] [Module k H] {i : H →ₗ[k] W} (n : Function.Injective i) {Q X : End k W} {Y : End k H} (a : ∀ w, ∃ l, i l = Q w) (b : ∀ l, Q (i l) = i l) (c : ∀ l, i (Y l) = X (i l)) : (X * Q).trace k W = Y.trace k H := by
  have := FiniteDimensional.of_injective i n
  obtain ⟨q, o⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 n)
  replace o l : q (i l) = l := LinearMap.congr_fun o l
  rw [show X * Q = i ∘ₗ Y ∘ₗ q ∘ₗ Q from LinearMap.ext fun w => (a w).elim fun l e => by simp [← e, o, c], LinearMap.trace_comp_comm']
  exact congrArg _ (LinearMap.ext fun l => by simp [b, o])
theorem auxiliaryStatement_holds₂ : SecondTraceAuxiliaryStatement := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x _ te O
  obtain ⟨N, Δ, _, H, ϖ, η, h1, h2, h3, h4, h5⟩ := k_dat (p := p) x O
  rw [M.m_hc] at h3
  obtain ⟨F, _, _, _, r, C, ρ, ε, ⟨σ, a, m1, m2⟩, -, t⟩ := te O N Δ H ϖ η h1 h2 h3 h4 h5
  refine ⟨N, F, _, _, CuspidalExtension.profinite_openSubgroup ⟨N, isOpen_layer_stabilizer x O N h1⟩, _, _, ‹_›, N.subtype, r, C, σ.comp (QuotientGroup.mk' Δ), (a ·), (ρ ·), ε, continuous_subtype_val, N.range_subtype.symm ▸ isOpen_layer_stabilizer x O N h1,
    fun i => ⟨(m1 i).1, fun z o => ⟨((m1 i).2 z o).1.preimage QuotientGroup.continuous_mk, fun e e' => ((m1 i).2 z o).2 e e'⟩⟩, fun e => ⟨(h4 e ▸ m2 e :), (h1 _).1 e.2, fun H' η' o => ?_⟩⟩
  obtain rfl : H' = H := SetLike.coe_injective (o.1.trans h3.symm)
  refine .trans (congrArg _ (LinearMap.ext fun l => Subtype.ext (funext fun y => ((h1 _).1 (inv_mem e.2) y).elim fun z w => ?_))) (t e).2
  have : j y = e * j z * e.1⁻¹ := by rw [w]; group
  exact (o.2 l z y this).trans (h5 e l z y this).symm
theorem v_d {C V Γ : Type} [Field C] [CharZero C] [AddCommGroup V] [Module C V] {n : ℕ} (n0 : n ≠ 0) {S : Submodule (⊥ : Subfield C) (End C V)} {X : Γ → End C V} {f g : Γ → C} :
    (∃ A ∈ S, ∀ e, Commute A (X e) ∧ g e = (A * X e).trace C V) → (∃ B ∈ S, ∀ e, Commute B (X e) ∧ (n • f + g) e = (B * X e).trace C V) → ∃ B ∈ S, ∀ e, Commute B (X e) ∧ f e = (B * X e).trace C V := fun ⟨A, a1, a⟩ ⟨B, b1, b⟩ =>
  ⟨(n : C)⁻¹ • (B - A), S.smul_mem ⟨_, inv_mem (natCast_mem _ _)⟩ (sub_mem b1 a1), fun e => ⟨((b e).1.sub_left (a e).1).smul_left _, by rw [smul_mul_assoc, sub_mul, map_smul, map_sub, ← (a e).2, ← (b e).2]; simp [n0]⟩⟩
theorem v_z {C V Γ : Type} [Field C] [AddCommGroup V] [Module C V] : ∃ ρ : Γ → End C V, ∀ e, (0 : Γ → C) e = (ρ e).trace C V := ⟨0, by simp⟩
theorem auxiliary_property_of (un : UnionsOfCurves) : FirstTraceAuxiliaryStatement := by
  rintro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x sg h U _ _ H η ϖ rfl rfl h3 h4 h5
  classical
  obtain ⟨f, S, t, m, d⟩ := h U _ _ H η ϖ rfl rfl h3 h4 h5
  obtain rfl := funext h4
  have := MeasureValuedCocycles.isProfiniteGroup_galoisGroup K κ
  have o : IsOpen (U.toSubgroup.map π : Set (κ ≃ₐ[K] κ)) := M.isOpenMap_of_isOpen_range₄ x.2.2.1 (by simp [x.2.2.2.1.range_eq]) _ U.isOpen
  have : MeasureValuedCocycles.Pf (U.toSubgroup.map π) := CuspidalExtension.profinite_openSubgroup ⟨_, o⟩
  replace m : IsCorrespondenceTrace₂ (fun s : U.toSubgroup.map π => s.1) f := m.elim (fun ⟨n, n0, g, a, b⟩ => by
    obtain ⟨u, v⟩ := un p K κ _ (U.toSubgroup.map π).subtype continuous_subtype_val ((U.toSubgroup.map π).range_subtype.symm ▸ o)
    obtain ⟨F, _, _, _, r, C, ρ, c, w⟩ := v {g, n • f + g} (fun _ m => u _ ((Finset.mem_insert.1 m).elim (· ▸ a) (Finset.mem_singleton.1 · ▸ b)))
    obtain ⟨B, b⟩ := v_d n0 (w g (Finset.mem_insert_self ..)) (w _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact ⟨F, _, _, ‹_›, r, C, ρ, B, c, b⟩) id
  replace d : Dense S := d.elim id fun ⟨n, n0, f⟩ => ((MonodromyTensorLemmas.E.dn_d (K := K) n0).preimage o.isOpenMap_subtype_val).mono (by
    rintro y ⟨w, q, u, v, q1, t⟩
    exact f w q _ u v q1 fun z z' o => (RingOfIntegers.ext o : z' = y.1 • z) ▸ t z)
  refine ⟨f, _, fun s _ => ?_, m, rfl⟩
  obtain ⟨F, _, _, _, r, C, ρ, B, ⟨σ, a, m1, m2⟩, -, b⟩ := m
  obtain ⟨_, -, c⟩ := curve_action_continuous_rep K m1 m2
  obtain rfl : H = additiveMapsSubmodule p ∅ := SetLike.coe_injective h3
  have : Module.Finite ℂ_[p] (additiveMapsSubmodule p (∅ : Set (U.toSubgroup.comap j))) := MonodromyTensorLemmas.E.fd_fin (.inl sg) (U.comap j x.1)
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have k : Continuous (π.subgroupMap U.toSubgroup) := (x.2.2.1.comp continuous_subtype_val).subtype_mk _
  refine congrFun (Continuous.ext_on d (continuous_trace_mul_of_separating (fun y => .proj y ∘ₗ Submodule.subtype _) (fun l o => Subtype.ext (funext o)) (fun y l => (k.isClosedMap.isQuotientMap k (π.subgroupMap_surjective _)).continuous_iff.2 ?_) 1)
    ((continuous_trace_mul_of_separating (fun y : Σ i, Ge (C i) => .proj y.2 ∘ₗ Submodule.subtype _ ∘ₗ .proj y.1) (fun l o => funext fun i => Subtype.ext (funext fun y => o ⟨i, y⟩)) (fun y l => c l y.1 y.2) B).congr fun e => (b e).2.symm) t) s
  obtain ⟨α, hα, cα⟩ := k_act x
  exact (l.2.1.comp ((cα.comp (continuous_subtype_val.inv.prodMk continuous_const)).subtype_mk fun e => show j (α e.1⁻¹ y) ∈ U from hα .. ▸ mul_mem (mul_mem (inv_mem e.2) y.2) (inv_mem (inv_mem e.2)))).congr fun e =>
    (h5 e e.2 _ l _ y rfl (by simp [hα, mul_assoc, -map_inv])).symm
theorem fourthTraceAuxiliaryStatement_holds : FourthTraceAuxiliaryStatement := by
  rintro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x - h U _ _ H η ϖ rfl rfl h3 h4 h5
  obtain ⟨N, Δ, _, H', ϖ', η', a1, a2, a3, a4, a5⟩ := k_dat (p := p) x (U.comap j x.1)
  rw [M.m_hc] at a3
  obtain ⟨F, _, _, _, r, C, ρ, _, ⟨σ, a, m1, m2⟩, t, rfl⟩ := h _ N Δ H' ϖ' η' a1 a2 a3 a4 a5
  obtain rfl : H = H' := SetLike.coe_injective (h3.trans a3.symm)
  obtain ⟨α, hα, -⟩ := k_act x
  have le : U.toSubgroup ≤ N := fun e m => (a1 e).2 fun y => ⟨⟨α e y, show j _ ∈ U from hα .. ▸ mul_mem (mul_mem m y.2) (inv_mem m)⟩, hα ..⟩
  have s := π.subgroupMap_surjective U.toSubgroup
  obtain ⟨φ, hφ⟩ : ∃ φ : _ →* N ⧸ Δ, ∀ e, φ (π.subgroupMap _ e) = (⟨e, le e.2⟩ : N) := ⟨(π.subgroupMap _).liftOfSurjective s ⟨(QuotientGroup.mk' Δ).comp (Subgroup.inclusion le), fun e o => (QuotientGroup.eq_one_iff _).2 ((a2 _).2
    ((x.2.2.2.2.le (congrArg Subtype.val o)).elim fun y w => ⟨⟨y, show j y ∈ U from w ▸ e.2⟩, w⟩))⟩, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  have := MeasureValuedCocycles.isProfiniteGroup_galoisGroup K κ
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have k : Continuous (π.subgroupMap U.toSubgroup) := (x.2.2.1.comp continuous_subtype_val).subtype_mk _
  have c : Continuous φ := (k.isClosedMap.isQuotientMap k s).continuous_iff.2 ((QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _)).congr fun e => (hφ e).symm)
  refine ⟨fun e => (ρ (φ e)).trace _ _, .univ, s.forall.2 fun e _ => .trans (congrArg _ (LinearMap.ext fun l => Subtype.ext (funext fun y => ((a1 _).1 (le (inv_mem e.2)) y).elim fun z w => ?_))) (t _ trivial),
    ⟨1, one_ne_zero, 0, ⟨F, _, _, ‹_›, 0, Fin.elim0, v_z.imp fun _ o => ⟨⟨1, 1, (·.elim0), fun _ => (·.elim0)⟩, o⟩⟩, F, _, _, ‹_›, r, C, ρ ∘ φ, ⟨σ.comp φ, a ∘ φ, fun i => ⟨(m1 i).1, fun z o => ⟨((m1 i).2 z o).1.preimage c, fun e e' =>
      (congrArg (a · i z) (map_mul φ e' e)).trans (((m1 i).2 z o).2 _ _)⟩⟩, s.forall.2 fun e => (show ϖ' (φ _) = ϖ _ from (congrArg ϖ' (hφ e)).trans ((a4 _).trans (h4 (π.subgroupMap _ e)).symm)) ▸ m2 _⟩, fun e => (add_zero _).trans (one_nsmul _)⟩, 1, one_ne_zero, fun _ _ _ _ _ _ _ => trivial⟩
  have : j y = e * j z * e.1⁻¹ := by rw [w]; group
  exact (h5 e e.2 _ l z y rfl this).trans (hφ e ▸ a5 ⟨e, le e.2⟩ l z y this).symm
theorem v_lin {k V W H G D Γ : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W] [AddCommGroup H] [Module k H] [CharZero k] [Group G] [Group D] [Group Γ] {η : G →* End k W} {ρ : G →* End k V} {ε : End k V} (t : ∀ e, (η e).trace k W = (ε * ρ e).trace k V) {ψ : D →* k} [Finite (D ⧸ ψ.ker)] {g : D →* G}
    (g1 : ∀ y, ψ y = 1 → g y = 1) {f : Γ →* G} (c : ∀ e y, Commute (f e) (g y)) {θ : Γ →* End k H} {i : H →ₗ[k] W} (n : Function.Injective i) (iw : ∀ e l, i (θ e l) = η (f e) (i l)) (f1 : ∀ l y, ψ y • η (g y) (i l) = i l)
    (f2 : ∀ x, (∀ y, ψ y • η (g y) x = x) → ∃ l, i l = x) : ∃ ε' ∈ Submodule.span (Subfield.closure (Set.range ψ)) (Set.range fun y => ε * ρ (g y)), ∀ e, (θ e).trace k H = (ε' * ρ (f e)).trace k V := by
  have := Fintype.ofFinite (D ⧸ ψ.ker)
  let μ : D ⧸ ψ.ker →* MonoidAlgebra k G := QuotientGroup.lift _ ⟨⟨fun y => .single (g y) (ψ y), by simp [MonoidAlgebra.one_def]⟩, by simp [MonoidAlgebra.single_mul_single]⟩ fun y o => by simp [g1 y o, show ψ y = 1 from o, MonoidAlgebra.one_def]
  have hμ (y : D) : μ y = .single (g y) (ψ y) := rfl
  obtain ⟨u, hu⟩ : ∃ u, u = (Fintype.card (D ⧸ ψ.ker) : k)⁻¹ • ∑ q, μ q := ⟨_, rfl⟩
  have av {M : Type} [AddCommGroup M] [Module k M] (F : MonoidAlgebra k G →ₗ[k] M) x (o : ∀ y : D, F (μ y) = x) : F u = x := by
    simp [hu, show ∀ q, F (μ q) = x from Quotient.ind o, ← Nat.cast_smul_eq_nsmul k]
  have u1 q : μ q * u = u := by rw [hu, mul_smul_comm, Finset.mul_sum]; exact congrArg _ (Fintype.sum_equiv (.mulLeft q) _ _ fun _ => (map_mul ..).symm)
  let A := MonoidAlgebra.lift k _ G η
  let B := MonoidAlgebra.lift k _ G ρ
  have cu X (o : ∀ y, Commute X (ρ (g y))) : Commute X (B u) := sub_eq_zero.1 (av ((LinearMap.mulLeft k X - .mulRight k X) ∘ₗ B.toLinearMap) 0 fun y => by simp [hμ, B, (o y).eq])
  refine ⟨ε * B u, ?_, fun e => ?_⟩
  swap
  · rw [← trace_mul_eq_trace_of_projection n (Q := A u) (fun w => f2 _ fun y => by simpa [hμ, A] using LinearMap.congr_fun (congrArg A (u1 y)) w) (fun l => av (LinearMap.applyₗ (i l) ∘ₗ A.toLinearMap) _ fun y => by simp [hμ, A, f1]) (iw e), mul_assoc, ← (cu _ fun y => (c e y).map ρ).eq]
    simpa [A, B] using LinearMap.congr_fun (MonoidAlgebra.lhom_ext' (f := LinearMap.trace k W ∘ₗ A.toLinearMap) (g := LinearMap.trace k V ∘ₗ .mulLeft k ε ∘ₗ B.toLinearMap) fun e => LinearMap.ext_ring (by simp [A, B, t])) (.single (f e) 1 * u)
  rw [hu, map_smul, map_sum, mul_smul_comm, Finset.mul_sum]
  refine Submodule.smul_mem _ (⟨_, inv_mem (natCast_mem _ _)⟩ : Subfield.closure (Set.range ψ)) (sum_mem (Quotient.ind fun y _ => ?_))
  rw [show B (μ y) = ψ y • ρ (g y) by simp [hμ, B], mul_smul_comm]
  exact Submodule.smul_mem _ (⟨ψ y, Subfield.subset_closure ⟨y, rfl⟩⟩ : Subfield.closure (Set.range ψ)) (Submodule.subset_span ⟨y, rfl⟩)
theorem metabelianQuotients_of_semisimple (al : RationalRelationsAndProjectors) (ak : ∀ (p : ℕ) [Fact p.Prime], CurveAuxiliaryStatement₂ p → AbsoluteGenusZero.AV (fun p _ _ _ _ V _ _ _ _ _ _ _ _ ρ S => ∃ A : Subring (End ℂ_[p] V), (∀ b, b ∈ A ↔ b ∈ Submodule.span (⊥ : Subfield ℂ_[p]) S ∧ ∀ e, Commute b (ρ e)) ∧ (∀ b ∈ A, ∃ t : ℚ, b.trace ℂ_[p] V = t) ∧
    (∀ b, (∀ e, Commute b (ρ e)) ↔ b ∈ Submodule.span ℂ_[p] (A : Set (End ℂ_[p] V))) ∧ ∀ W : Submodule ℂ_[p] V, (∀ e, W.map (ρ e) ≤ W) → ∃ W', (∀ e, W'.map (ρ e) ≤ W') ∧ IsCompl W W') p) : ThirdTraceAuxiliaryStatement := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x sg fa te O ψ Γ H η lc _ hΓ hH hη h0 sp
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have ko : IsOpen (ψ.ker : Set O) := lc.isOpen_fiber 1
  have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  have := ψ.ker.quotient_finite_of_isOpen ko
  let ι : ψ.ker →* P := O.toSubgroup.subtype.comp ψ.ker.subtype
  have ie : Topology.IsOpenEmbedding ι := O.isOpen.isOpenEmbedding_subtypeVal.comp ko.isOpenEmbedding_subtypeVal
  let U : OpenSubgroup P := ⟨ι.range, ie.isOpen_range⟩
  let φ : ψ.ker → U := fun y => ⟨ι y, y, rfl⟩
  have φc : Continuous φ := ie.continuous.subtype_mk _
  choose φ' hφ using fun x : U => (x.2 : ∃ y, ι y = x.1)
  have φ'c : Continuous φ' := ie.isEmbedding.continuous_iff.2 (by
    rw [show ι ∘ φ' = Subtype.val from funext hφ]
    exact continuous_subtype_val)
  have φφ : ∀ x, φ (φ' x) = x := fun x => Subtype.ext (hφ x)
  have φ'φ : ∀ y, φ' (φ y) = y := fun y => ie.injective (hφ _)
  have φ'm : ∀ x y, φ' (x * y) = φ' x * φ' y := fun x y => ie.injective (by rw [map_mul, hφ, hφ, hφ]; rfl)
  have φm : ∀ x y, φ (x * y) = φ x * φ y := fun x y => Subtype.ext (map_mul ι x y)
  have cj : ∀ (y : O) (z : ψ.ker), j (ι (MulAut.conjNormal y z)) = j y.1 * j (ι z) * (j y.1)⁻¹ := fun y z => by simp [ι, MulAut.conjNormal_apply]
  obtain ⟨N, Δ, _, Hh, ϖ, ηh, hN, hΔ, hh, hϖ, hτ⟩ := k_dat (p := p) x U
  obtain rfl : Hh = additiveMapsSubmodule p ∅ := SetLike.coe_injective (hh.trans (M.m_hc U))
  let Hh := additiveMapsSubmodule p (∅ : Set U)
  have hinc : ∀ l ∈ H, l ∘ φ' ∈ Hh := fun l m => ⟨((hH l).1 m).1.1.comp φ'c, fun x y => by simp only [Function.comp, φ'm, ((hH l).1 m).1.2.1], nofun⟩
  let inc : H →ₗ[ℂ_[p]] Hh := (LinearMap.funLeft ℂ_[p] ℂ_[p] φ').restrict hinc
  have hi : ∀ (l : H) x, (inc l).1 x = l.1 (φ' x) := fun _ _ => rfl
  obtain ⟨Ω', _, _, _, r, C, ρ, ε, ⟨σ, a, h1, h2⟩, h3, h4⟩ := te U N Δ Hh ϖ ηh hN hΔ rfl hϖ hτ
  obtain ⟨_, ⟨ρ, rfl⟩, -⟩ := curve_action_continuous_rep K h1 h2
  have := MonodromyTensorLemmas.E.fd_fin (p := p) (.inl sg) U
  have ΓN : Γ ≤ N := fun e m => (hN e).2 fun x => by
    obtain ⟨y, a, b⟩ := (hΓ e).1 m (φ' x).1
    refine ⟨φ ⟨y, b.trans (φ' x).2⟩, ?_⟩
    rw [← hφ x]
    exact a
  let f : Γ →* N ⧸ Δ := (QuotientGroup.mk' Δ).comp (Subgroup.inclusion ΓN)
  have fc : Continuous f := QuotientGroup.continuous_mk.comp (Continuous.subtype_mk continuous_subtype_val fun e => ΓN e.2)
  have ON : ∀ y : O, j y ∈ N := fun y => (hN _).2 fun x => ⟨φ (MulAut.conjNormal y (φ' x)), by rw [← hφ x]; exact cj y _⟩
  let g₀ : O →* N := (j.comp O.toSubgroup.subtype).codRestrict N ON
  let gD : O →* N ⧸ Δ := (QuotientGroup.mk' Δ).comp g₀
  have g1 : ∀ y, ψ y = 1 → gD y = 1 := fun y m => (QuotientGroup.eq_one_iff _).2 ((hΔ _).2 ⟨φ ⟨y, m⟩, rfl⟩)
  have cmm : ∀ (e : Γ) y, Commute (f e) (gD y) := fun e y => by
    obtain ⟨y', a, b⟩ := (hΓ _).1 (inv_mem e.2) y
    refine QuotientGroup.eq.2 ((hΔ _).2 ⟨φ ⟨y⁻¹ * y', by rw [MonoidHom.mem_ker, map_mul, b, ← map_mul, inv_mul_cancel, map_one]⟩, ?_⟩)
    show j (y⁻¹ * y' : O).1 = (e.1 * j y.1)⁻¹ * (j y.1 * e.1)
    rw [Subgroup.coe_mul, map_mul, a]
    simp [mul_assoc]
  have fx1 : ∀ (l : H) (y : O), ψ y • ηh (gD y) (inc l) = inc l := fun l y => Subtype.ext (funext fun x => by
    have w := hτ (g₀ y) (inc l) (φ (MulAut.conjNormal y⁻¹ (φ' x))) x (by
      show j x.1 = j y.1 * j (ι (MulAut.conjNormal y⁻¹ (φ' x))) * (j y.1)⁻¹
      rw [cj, hφ]
      simp [mul_assoc])
    show ψ y * (ηh (g₀ y) (inc l)).1 x = l.1 (φ' x)
    rw [w, hi, φ'φ, ((hH _).1 l.2).2, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul])
  have fx2 : ∀ x : Hh, (∀ y, ψ y • ηh (gD y) x = x) → ∃ l : H, inc l = x := fun x h => by
    have xm := x.2
    refine ⟨⟨x.1 ∘ φ, (hH _).2 ⟨⟨xm.1.comp φc, fun a b => by simp only [Function.comp, φm, xm.2.1], nofun⟩, fun d z => ?_⟩⟩, Subtype.ext (funext fun y => congrArg x.1 (φφ y))⟩
    have w := hτ (g₀ d) x (φ z) (φ (MulAut.conjNormal d z)) (cj d z)
    have := congrFun (congrArg Subtype.val (h d)) (φ (MulAut.conjNormal d z))
    exact this.symm.trans (congrArg (ψ d * ·) w)
  have iw : ∀ (e : Γ) (l : H), inc (η e l) = ηh (f e) (inc l) := fun e l => Subtype.ext (funext fun y => by
    obtain ⟨x, w⟩ := (hN _).1 (inv_mem (ΓN e.2)) y
    have w' : j y = e.1 * j x * e.1⁻¹ := by rw [w]; simp [mul_assoc]
    refine Eq.trans ?_ (hτ (Subgroup.inclusion ΓN e) (inc l) x y w').symm
    exact hη e l (φ' x) (φ' y) (by
      show j (ι (φ' y)) = e.1 * j (ι (φ' x)) * e.1⁻¹
      rw [hφ, hφ]
      exact w'))
  have ii : Function.Injective inc := fun l m o => Subtype.ext (funext fun y => by simpa only [hi, φ'φ] using congrArg (·.1 (φ y)) o)
  obtain ⟨b, s1, s2⟩ := v_lin (fun e => (h4 e).2) g1 cmm ii iw fx1 fx2
  obtain ⟨α, hα, cα⟩ := k_act x
  have o : IsOpen (Γ : Set E) := Subgroup.isOpen_of_mem_nhds _ (g := 1) ((eventually_act_mul_inv_mem_openSubgroup cα U).mono fun e w => (hΓ e).2 fun y => (w y).elim fun z q => ⟨z.1 * y, (congrArg j (eq_mul_inv_iff_mul_eq.1 q)).trans (hα ..), by rw [map_mul, z.2, one_mul]⟩)
  have : MeasureValuedCocycles.Pf Γ := CuspidalExtension.profinite_openSubgroup ⟨Γ, o⟩
  have m1 i : _ ∧ ∀ z ∈ C i, IsOpen {e : Γ | σ (f e) i = i ∧ a (f e) i z = z} ∧ ∀ e e' : Γ, a (f (e' * e)) i z = a (f e') (σ (f e) i) (a (f e) i z) := ⟨(h1 i).1, fun z m => ⟨((h1 i).2 z m).1.preimage fc, fun e e' => ((h1 i).2 z m).2 (f e) (f e')⟩⟩
  have m2 (e : Γ) : IsCurvePermutingAction C (π e) (σ (f e)) (a (f e)) (ρ (f e)) := (hϖ ⟨e, ΓN e.2⟩ ▸ h2 (f e) :)
  obtain ⟨A, a1, a2, a3, a4⟩ := ak p fa K κ Ω' Γ r C (π.comp Γ.subtype) (ρ.comp f) (x.2.2.1.comp continuous_subtype_val) (M.m_op x (Γ.range_subtype.symm ▸ o)) ⟨σ.comp f, fun e => a (f e), m1, m2⟩
  have := FiniteDimensional.of_injective inc ii
  have := Submodule.nontrivial_iff_ne_bot.2 h0
  obtain ⟨ε', e1, e2⟩ := (al _ Γ _ _ A a2 a3 a4).2.2 H η _ b (Submodule.span_mono (Set.range_subset_iff.2 fun y => (a1 _).2 ⟨mul_mem_span_correspondences (h2 (gD y)) (fun c => (congrFun (hϖ (g₀ y)) c).trans (DFunLike.congr_fun (x.2.2.2.2.ge ⟨_, rfl⟩ : π (j y.1) = 1) c)) _ h3,
    fun e => (h4 _).1.mul_left ((cmm e y).map ρ).symm⟩) s1) sp s2
  exact ⟨Ω', _, _, ‹_›, r, C, ε', {T | ∀ e, T ∘ₗ η e = ρ (f e) ∘ₗ T}, σ.comp f, fun e => a (f e), fun e => ρ (f e), m1, fun e => ⟨m2 e, (a3 _).2 (Submodule.span_subset_span _ _ _ e1) e, fun T t => t e⟩,
    Submodule.span_le.2 (fun c m => (mul_one c).subst (map_one ρ ▸ mul_mem_span_correspondences (h2 1) (fun c => (congrFun (hϖ 1) c).trans (DFunLike.congr_fun π.map_one c)) _ ((a1 c).1 m).1 :)) e1, e2⟩
theorem metabelianQuotients_of₄ (al : RationalRelationsAndProjectors) : ThirdTraceAuxiliaryStatement := metabelianQuotients_of_semisimple al fun p _ fa K κ F Γ _ _ _ _ _ _ _ _ _ _ _ r C π ρ c o s => (invariant_rational_correspondences c o fa (by unfold AbsoluteGenusZero.IsSmoothCurveAction₂ at s; unfold IsSmoothCurveAction; exact s)).2.2
end ProPGrothendieck.MonodromyTensorLemmas.V
