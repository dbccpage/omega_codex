import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part54
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open IntermediateField AbsoluteGrothendieck
open scoped commutatorElement
attribute [local instance] normal_sInf_pcS
theorem is_cl {p : ℕ} {k Ω Q : Type} [Field k] [Field Ω] [Algebra k Ω] [Group Q] [TopologicalSpace Q] {M : IntermediateField k Ω} {C} {h : Ge M →* Q}
    (a : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ {{1}} M C h) : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ {{1}} M ∅ h := by
  have e : ∀ P, NuS M C P = NuS M ∅ P := fun P => le_antisymm (sInf_le_sInf fun U u => ⟨u.1, u.2.1, u.2.2.1, fun V v _ => u.2.2.2 V v id⟩)
    (sInf_le_sInf fun U u => ⟨u.1, u.2.1, u.2.2.1, fun V v _ s hs => Subgroup.mem_sInf.1 (a.2.2.2.1.le
      (Eq.le (a.2.2.2.2.2.ge ⟨V, v, rfl⟩) ⟨s, hs, rfl⟩)) U ⟨u.1, u.2.1, fun _ _ _ => trivial, u.2.2.2⟩⟩)
  exact ⟨⟨a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2.1, Set.finite_empty⟩, a.2.1, a.2.2.1, e _ ▸ a.2.2.2.1, e _ ▸ a.2.2.2.2.1, a.2.2.2.2.2⟩
section
variable {K Ω Ω' P : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra K Ω'] {M : IntermediateField K Ω} {M' : IntermediateField K Ω'}
  [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] {h : Ge M →* P} {h' : Ge M' →* P} {p p' l : ℕ} [Fact l.Prime] {𝓘 𝓘' : Set (Set P)} (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ 𝓘 M ∅ h)
include mc
theorem is_nu (s) : h s ∈ sInf (pcS l P) ↔ s ∈ MaxProPUnramifiedKernel M ∅ l := by
  obtain ⟨cv, hc, hs, hk, -⟩ := mc
  have := cv.2.2.2.1
  have := compactSpace_Ge M
  refine ⟨fun m => Subgroup.mem_sInf.2 fun U ⟨u1, u2, ⟨e, u3⟩, u4⟩ => ?_, fun m => Subgroup.mem_sInf.2 fun O ⟨a, b, c⟩ => Subgroup.mem_sInf.1 m (O.comap h)
    ⟨a.comap h, b.preimage hc, by rwa [Subgroup.index_comap_of_surjective _ hs], fun V v n t o => O.ker_le_comap h (hk.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v n t o))⟩⟩
  have k : h.ker ≤ U := fun t o => Subgroup.mem_sInf.1 (hk.le o) U ⟨u1, u2, fun _ _ _ => trivial, u4⟩
  have i := (U.index_map_eq hs k).trans u3
  have : (U.map h).FiniteIndex := ⟨i ▸ pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  exact (Subgroup.comap_map_eq_self k).le (Subgroup.mem_sInf.1 m _ ⟨u1.map h hs, Subgroup.isOpen_of_isClosed_of_finiteIndex _ ((U.isClosed_of_isOpen u2).isCompact.image hc).isClosed, e, i⟩)
theorem is_pre (sp : IsSubPadic l K) : ∃ (g : ℕ) (a b : Fin g → P) (y : Fin 0 → P), ProfiniteSurfaceGroupLocal.PreAll a b y := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨g, hn⟩ := (geometricGroup_comparison l K Ω M ∅ mc.1).1
  obtain ⟨G, _, _, _, _, a, b, h', pre, c', s', k'⟩ := ProSigmaSurfaceGroups.exists_proP_surface_quotient_ker_NuS Set.univ mc.1 (emb l _ K sp).1 hn
  have := mc.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨φ, cφ, eφ⟩ := CurveSurfaceGroup.as_lift h' h c' s' mc.2.1 fun γ m => (mc.2.2.2.1.ge (k'.le m) : γ ∈ h.ker)
  obtain ⟨ψ, cψ, eψ⟩ := CurveSurfaceGroup.as_lift h h' mc.2.1 mc.2.2.1 c' fun γ m => (k'.ge (mc.2.2.2.1.le m) : γ ∈ h'.ker)
  have ψφ : ∀ u, ψ (φ u) = u := s'.forall.2 fun γ => by rw [eφ, eψ]
  have φψ : ∀ u, φ (ψ u) = u := mc.2.2.1.forall.2 fun γ => by rw [eψ, eφ]
  refine ⟨g, fun i => φ (a i), fun i => φ (b i), Fin.elim0, ?_, fun T _ _ u v ξ r => ?_⟩
  · rw [ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators]
    exact (ProSigmaSurfaceGroups.rel_comp_map φ a b).trans ((congrArg φ pre.1).trans (map_one φ))
  · obtain ⟨t, ⟨t0, ta, tb⟩, tu⟩ := pre.2 T (fun _ _ _ => trivial) u v ((ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators u v ξ).symm.trans r)
    refine ⟨t.comp ψ, ⟨t0.comp_continuous cψ, fun i => (congrArg t (ψφ _)).trans (congrFun ta i), fun i => (congrArg t (ψφ _)).trans (congrFun tb i), fun c => c.elim0⟩, fun s ⟨s0, sa, sb, _⟩ => ?_⟩
    have := tu (s.comp φ) ⟨s0.comp_continuous cφ, funext sa, funext sb⟩
    exact MonoidHom.ext fun u => by rw [← this]; exact (congrArg s (φψ u)).symm
theorem center_proP_quotient_eq_bot (sp : IsSubPadic l K) {x y : P} (n : x * y ≠ y * x) : Subgroup.center (P ⧸ sInf (pcS l P)) = ⊥ := by
  obtain ⟨g, a, b, c, pa⟩ := is_pre mc sp
  have := totallyDisconnected_quotient_sInf_pcS (p := l) (V := P)
  have : MeasureValuedCocycles.Pf (P ⧸ sInf (pcS l P)) := {}
  have sf := sf_quotient_sInf_pcS (isProPSurfaceGroup_of_presentation pa (by_contra fun o => n (sq_ab pa (by omega) x y)) l)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' sf.1
  let S : CuspidalExtension.ProPSurfaceGroup l (n + 2) 0 (P ⧸ sInf (pcS l P)) := ⟨QuotientGroup.mk' _ ∘ a, QuotientGroup.mk' _ ∘ b, Fin.elim0, index_eq_prime_pow_quotient_sInf_pcS, by simpa [CuspidalExtension.rel, rel] using sf.2.1, fun D _ _ o x y z r => by simpa [funext_iff] using sf.2.2 D o x y (by simpa [CuspidalExtension.rel, rel] using r)⟩
  exact (CuspidalExtension.unitriangular_CU_of_CZ CuspidalExtension.finiteOrderExponent_CZ_holds l _ 0 _ S (by omega)).1
theorem exists_continuous_hom_of_curve_map (mc' : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p' .univ 𝓘' M' ∅ h') (θ : Ω' ≃ₐ[K] Ω) (m : ∀ z ∈ M', θ z ∈ M) : ∃ (c : (Ω ≃ₐ[M] Ω) →* (Ω' ≃ₐ[M'] Ω')) (d : Ge M →* Ge M') (α : P →* P), Continuous α ∧
    (∀ s x, θ (c s x) = s (θ x)) ∧ ∀ u, (d u).1 = c u.1 ∧ α (h u) = h' (d u) := by
  have := mc.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨c, c1, c2⟩ := is_c θ m
  let d : Ge M →* Ge M' := (c.comp (Ge M).subtype).codRestrict _ fun u => (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => θ.injective ((c2 _ x).trans ((mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (o.algHom θ.toAlgHom)))
  have dc : Continuous d := (c1.comp continuous_subtype_val).subtype_mk _
  obtain ⟨α, a1, a2⟩ := CurveSurfaceGroup.as_lift h (h'.comp d) mc.2.1 mc.2.2.1 (mc'.2.1.comp dc) fun u o => mc'.2.2.2.1.ge (Subgroup.mem_sInf.2 fun U w => Subgroup.mem_sInf.1 (mc.2.2.2.1.le o) (U.comap d)
    ⟨w.1.comap d, w.2.1.preimage dc, fun _ _ _ => trivial, fun V v _ s i => w.2.2.2 (V.comap (θ : Ω' →+* Ω)) ⟨fun e => v.1 (top_unique (θ.surjective.forall.2 fun x _ => e.ge (ValuationSubring.mem_top x))),
      fun x o => v.2 _ (o.algHom θ.toAlgHom)⟩ id _ fun x o => (MarkedExtensions₂.B.kf_cm _ _ _).2 (by rw [map_sub]; exact c2 s.1 x ▸ i _ o)⟩)
  exact ⟨c, d, α, a1, c2, fun u => ⟨rfl, a2 u⟩⟩
theorem is_side {κ E F : Type} [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group E] [TopologicalSpace E] [Group F] [TopologicalSpace F] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} (x : IsGaloisExtensionByGroup j π)
    {ϑ : κ →ₐ[K] Ω} {i : (Ω ≃ₐ[M] Ω) →* E} (i1 : Continuous i) (i2 : Function.Surjective i) (i3 : ∀ s, j (h s) = i s.1) (i4 : ∀ s y, ϑ (π (i s) y) = s (ϑ y)) {a : E →* F} (a1 : Continuous a)
    (a2 : Function.Surjective a) (a3 : a.ker = (sInf (pcS l P)).map j) {u v : P} (n : ⁅u, v⁆ ∉ sInf (pcS l P)) : isS l ϑ (a.comp i) fun s => π (i s) := by
  refine ⟨mc.1, a1.comp i1, a2.comp i2, Subgroup.ext fun s => ⟨fun o => ?_, ?_⟩, ?_, i4⟩
  · obtain ⟨q, m, e⟩ := a3.le o
    obtain ⟨ε, hε⟩ := is_eps ϑ
    have g : s ∈ Ge M := (mem_Ge_iff_fixes_algebraic _ _).2 fun z w => by
      obtain ⟨y, k⟩ := ε.surjective ⟨z, mem_algebraicClosure_iff.2 w⟩
      rw [← show ϑ y = z from (hε y).symm.trans (congrArg Subtype.val k), ← i4, show π (i s) = 1 from x.2.2.2.2.ge ⟨q, e⟩]
      rfl
    exact ⟨⟨s, g⟩, (is_nu mc _).1 (x.2.1 (e.trans (i3 ⟨s, g⟩).symm) ▸ m), rfl⟩
  · rintro ⟨s, m, rfl⟩
    exact a3.ge ⟨_, (is_nu mc _).2 m, i3 s⟩
  · obtain ⟨u, rfl⟩ := mc.2.2.1 u
    obtain ⟨v, rfl⟩ := mc.2.2.1 v
    refine ⟨_, u.2, _, v.2, fun o => n ((Subgroup.mem_map_iff_mem x.2.1).1 (a3.le ?_))⟩
    rw [MonoidHom.mem_ker, map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, i3, i3]
    simpa using o
end
theorem is_of (hv : UnramifiedOnModelStatement) : TwoCurvesOneProLGroup := by
  intro K κ P E _ _ _ _ _ _ _ _ _ _ j π x E' _ _ _ j' π' x' l p p' _ l2 sp n ⟨Ω, _, _, _, M, C, ϑ, h, i, mc, i1, i2, i3, i4⟩ ⟨Ω', _, _, _, M', C', ϑ', h', i', mc', k1, k2, k3, k4⟩ o
  have : CharZero K := by
    obtain ⟨F, _, _, -, ⟨f⟩⟩ := sp
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[l] F).injective
    exact f.charZero
  replace mc := is_cl mc
  replace mc' := is_cl mc'
  rw [proPKernel_top_eq_sInf] at n o
  obtain ⟨u, v, n⟩ : ∃ u v, ⁅u, v⁆ ∉ sInf (pcS l P) := by_contra fun c => n (Subgroup.commutator_le.2 fun u _ v _ => by_contra fun d => c ⟨u, v, d⟩)
  obtain ⟨F, _, _, _, _, a, a', a1, a2, a3, a4, a5, a6, a7⟩ := is_grp x x' (center_proP_quotient_eq_bot mc sp fun c => n (Set.mem_of_eq_of_mem (commutatorElement_eq_one_iff_mul_comm.2 c) (one_mem _))) o
  obtain ⟨θ, t1, t2, t3⟩ := is_iso hv l2 sp (is_side mc x i1 i2 i3 i4 a1 a2 a5 n) (is_side mc' x' k1 k2 k3 k4 a3 a4 a6 n) fun s t => a7 _ _
  obtain ⟨c, d, α, α1, α2, α3⟩ := exists_continuous_hom_of_curve_map mc mc' θ.symm t3
  obtain ⟨c', d', β, β1, β2, β3⟩ := exists_continuous_hom_of_curve_map mc' mc θ t2
  have βα : ∀ y, β (α y) = y := mc.2.2.1.forall.2 fun s => by
    rw [(α3 s).2, (β3 _).2]
    refine congrArg h (Subtype.ext (AlgEquiv.ext fun z => θ.injective ?_))
    rw [(β3 _).1, β2, (α3 s).1, ← θ.symm_apply_eq, α2, θ.symm_apply_apply]
  have αβ : ∀ y, α (β y) = y := mc'.2.2.1.forall.2 fun s => by
    rw [(β3 s).2, (α3 _).2]
    refine congrArg h' (Subtype.ext (AlgEquiv.ext fun z => θ.symm.injective ?_))
    rw [(α3 _).1, α2, (β3 s).1, θ.eq_symm_apply, β2, θ.apply_symm_apply]
  refine ⟨⟨⟨⟨α, β, βα, αβ⟩, α.map_mul⟩, α1, β1⟩, i2.forall.2 fun s e' w => ?_⟩
  have r : π' (i' (c s)) = π' e' := AlgEquiv.ext fun y => ϑ'.injective (show ϑ' _ = ϑ' _ by
    rw [k4, ← w, ← t1, ← t1, i4, ← θ.symm_apply_eq, α2, θ.symm_apply_apply])
  obtain ⟨q, hq⟩ : e' * (i' (c s))⁻¹ ∈ j'.range := x'.2.2.2.2.le (by simp [r])
  refine ⟨q, mc.2.2.1.forall.2 fun y z z' b b' => inv_mul_eq_one.2 (x'.2.1 ?_)⟩
  obtain rfl : z = h ⟨_, (Ge_normal₃ M).conj_mem _ y.2 s⟩ := x.2.1 (by simp [b, i3])
  change j' z' = e' * j' (α _) * _ at b'
  change j' (q * α _ * _) = _
  simp [b', hq, α3, k3, mul_assoc]
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
