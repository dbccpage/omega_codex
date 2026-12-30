import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem lq_core {p : ℕ} [Fact p.Prime] {g n g' n' : ℕ} {K Ω P E D E' : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    [Group D] [TopologicalSpace D] [Pf D] [Group E'] [TopologicalSpace E'] [Pf E'] (X : Mx (cy p K Ω) g n P E) {k : IntermediateField K Ω} (X' : Mx (cy p k Ω) g' n' D E') {O : Subgroup P} (r : O →* D)
    (sq : IsQuotientOfOpenPart X X' r) (cp : FillsCusps₂ r (⋃₀ CuspGroups₄ X.S) (⋃₀ CuspGroups₄ X'.S)) (lx : LocalExtensionCondition X) : LocalExtensionCondition X' := by
  obtain ⟨hO, rc, rs, R, m, mc, ms, hR, hm, hπ⟩ := sq
  intro O' N' Δ' _ H' ϖ' η' hN' hΔ' hH' hϖ' hη' h0
  replace hN' : ∀ e, e ∈ N' ↔ ∀ x : O', ∃ y : O', X'.j y = e * X'.j x * e⁻¹ := hN'
  replace hΔ' : ∀ e, e ∈ Δ' ↔ ∃ x : O', X'.j x = e.1 := hΔ'
  replace hϖ' : ∀ e : N', ϖ' e = X'.π e := hϖ'
  replace hη' : ∀ (e : N') (l : H') (x y : O'), X'.j y = e * X'.j x * e.1⁻¹ → (η' e l).1 y = l.1 x := hη'
  let Q : OpenSubgroup P := ⟨(O'.toSubgroup.comap r).map O.subtype, hO.isOpenEmbedding_subtypeVal.isOpenMap _ (O'.isOpen.preimage rc)⟩
  have hQ : ∀ x : Q, ∃ u : O, u.1 = x.1 ∧ r u ∈ O' := fun x => by obtain ⟨u, a, b⟩ := x.2; exact ⟨u, b, a⟩
  have Qm : ∀ u : O, r u ∈ O' → u.1 ∈ Q := fun u a => ⟨u, a, rfl⟩
  have QO : ∀ x : Q, x.1 ∈ O := fun x => by obtain ⟨u, a, -⟩ := hQ x; exact a ▸ u.2
  let i : Q →* O := { toFun := fun x => ⟨x.1, QO x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have ic : Continuous i := Continuous.subtype_mk continuous_subtype_val _
  have ri : ∀ x : Q, r (i x) ∈ O' := fun x => by obtain ⟨u, a, b⟩ := hQ x; rwa [show i x = u from Subtype.ext a.symm]
  let f : Q →* O' := { toFun := fun x => ⟨r (i x), ri x⟩, map_one' := Subtype.ext ((congrArg r (map_one i)).trans (map_one r)), map_mul' := fun x y => Subtype.ext ((congrArg r (map_mul i x y)).trans (map_mul r _ _)) }
  have fc : Continuous f := Continuous.subtype_mk (rc.comp ic) _
  have fs : Surjective f := fun y => by obtain ⟨u, a⟩ := rs y.1; exact ⟨⟨u.1, Qm u (a ▸ y.2)⟩, Subtype.ext a⟩
  have : CompactSpace Q := isCompact_iff_compactSpace.1 Q.isClosed.isCompact
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  obtain ⟨N, Δ, _, H, ϖ, η, hN, hΔ, hH, hϖ, hη⟩ := lq_dat (p := p) X Q
  have hk : ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : Q | x.1 ∈ ⋃₀ CuspGroups₄ X.S}, ∀ x, f x = 1 → l x = 0 := fun l a x e => by
    let L : Subgroup Q :=
      { carrier := {x | l x = 0}
        mul_mem' := fun {u v} (hu : l u = 0) (hv : l v = 0) => show l (u * v) = 0 by rw [a.2.1, hu, hv, add_zero]
        one_mem' := lq_one a
        inv_mem' := fun {u} (hu : l u = 0) => show l u⁻¹ = 0 by rw [lq_inv a, hu, neg_zero] }
    have cl : IsClosed ((L.map i : Subgroup O) : Set O) := by
      rw [Subgroup.coe_map]
      exact ((isClosed_singleton.preimage a.1).isCompact.image ic).isClosed
    have le : Subgroup.closure {u : O | u.1 ∈ ⋃₀ CuspGroups₄ X.S ∧ r u = 1} ≤ L.map i := (Subgroup.closure_le _).2 fun u ⟨b, c⟩ => ⟨⟨u.1, Qm u (c ▸ one_mem _)⟩, a.2.2 _ b, rfl⟩
    obtain ⟨y, b, c⟩ := closure_minimal (SetLike.coe_subset_coe.2 le) cl (cp.2 (show r (i x) = 1 from congrArg Subtype.val e))
    rwa [← show y = x from Subtype.ext (congrArg (·.1) c)]
  obtain ⟨Φ, hΦ⟩ := lq_bij f fc fs (fun x a => cp.1.le ⟨i x, a, rfl⟩) (fun y b => by obtain ⟨u, a, c⟩ := cp.1.ge b; exact ⟨⟨u.1, Qm u (c ▸ y.2)⟩, a, Subtype.ext c⟩) hk hH hH'
  have jR : ∀ u : O, X.j u ∈ R := fun u => (hR _).2 u.2
  have mj : ∀ u : O, m ⟨X.j u, jR u⟩ = X'.j (r u) := fun u => hm u _ rfl
  have K2 : ∀ e : R, (∃ x : O', X'.j x = m e) → ∃ x : Q, X.j x = e.1 := fun e ⟨x, a⟩ => by
    have b : X.π e.1 = 1 := AlgEquiv.ext fun y => by rw [← hπ, ← a, Mx_proj_comp_j]; rfl
    obtain ⟨q, c⟩ := (X.ex _).1 b
    have d : q ∈ O := (hR q).1 (c ▸ e.2)
    exact ⟨⟨q, Qm ⟨q, d⟩ (X'.inj (a.trans (hm ⟨q, d⟩ e c.symm)) ▸ x.2)⟩, c⟩
  have K1 : ∀ e : R, m e ∈ N' → e.1 ∈ N := fun e a => (hN _).2 fun x => by
    obtain ⟨y, b⟩ := (hN' _).1 a (f x)
    exact K2 (e * ⟨X.j (i x), jR (i x)⟩ * e⁻¹) ⟨y, by rw [map_mul, map_mul, map_inv, mj]; exact b⟩
  have K3 : ∀ (e e₂ : R) (a : e.1 ∈ N) (b : e₂.1 ∈ N), (∃ x : O', X'.j x = (m e)⁻¹ * m e₂) → ((⟨e.1, a⟩ : N) : N ⧸ Δ) = (⟨e₂.1, b⟩ : N) := fun e e₂ a b h =>
    QuotientGroup.eq.2 ((hΔ _).2 (K2 (e⁻¹ * e₂) (by rwa [map_mul, map_inv])))
  let s : E' → R := surjInv ms
  have hs : ∀ e, m (s e) = e := surjInv_eq ms
  have sN : ∀ e : N', (s e.1).1 ∈ N := fun e => K1 _ ((hs _).symm ▸ e.2)
  let φ₀ : N' →* N ⧸ Δ := MonoidHom.mk' (fun e => ((⟨(s e.1).1, sN e⟩ : N) : N ⧸ Δ)) fun a b =>
    K3 (s (a * b).1) (s a.1 * s b.1) _ (mul_mem (sN a) (sN b)) ⟨1, by simp [hs]⟩
  let φ : N' ⧸ Δ' →* N ⧸ Δ := QuotientGroup.lift Δ' φ₀ fun e a => (QuotientGroup.eq_one_iff _).2 ((hΔ _).2 (K2 (s e.1) (by rw [hs]; exact (hΔ' e).1 a)))
  have K4 : ∀ (e' : N') (e : R) (h : m e = e'.1), φ e' = ((⟨e.1, K1 e (h ▸ e'.2)⟩ : N) : N ⧸ Δ) := fun e' e h => K3 _ _ _ _ ⟨1, by simp [hs, h]⟩
  have φc : Continuous φ := by
    refine (QuotientGroup.isQuotientMap_mk Δ').continuous_iff.2 ?_
    refine ((mc.isClosedMap.restrictPreimage (N' : Set E')).isQuotientMap mc.restrictPreimage (Set.restrictPreimage_surjective _ ms)).continuous_iff.2 ?_
    have : Continuous fun e : m ⁻¹' (N' : Set E') => ((⟨e.1.1, K1 e.1 e.2⟩ : N) : N ⧸ Δ) := continuous_quot_mk.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
    convert this using 1
    exact funext fun e => K4 ⟨m e.1, e.2⟩ e.1 rfl
  have hw : ∀ q, ϖ' q = ϖ (φ q) := fun q => by
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    rw [K4 e (s e.1) (hs _), hϖ, hϖ']
    exact funext fun y => by rw [← hπ, hs]
  have he : ∀ q l, Φ (η' q l) = η (φ q) (Φ l) := fun q l => by
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    rw [K4 e (s e.1) (hs _)]
    refine Subtype.ext (funext fun y => ?_)
    obtain ⟨x, a⟩ := (hN _).1 (inv_mem (sN e)) y
    have b : X.j y = (s e.1).1 * X.j x * (s e.1).1⁻¹ := by rw [a]; group
    rw [hΦ, hη ⟨_, sN e⟩ (Φ l) x y b, hΦ]
    refine hη' e l _ _ ?_
    have c : (⟨X.j (i y), jR (i y)⟩ : R) = s e.1 * ⟨X.j (i x), jR (i x)⟩ * (s e.1)⁻¹ := Subtype.ext b
    have := congrArg m c
    rwa [map_mul, map_mul, map_inv, mj, mj, hs] at this
  have hn : H ≠ ⊥ := by
    have := Submodule.nontrivial_iff_ne_bot.2 h0
    exact Submodule.nontrivial_iff_ne_bot.1 Φ.injective.nontrivial
  obtain ⟨Ω', _, _, _, t, C, ε, d, T, mo, ij⟩ := lx Q N Δ H ϖ η hN hΔ hH hϖ hη hn
  exact ⟨Ω', _, _, inferInstance, t, C, ε, d, fun a => T a ∘ₗ Φ.toLinearMap, motive_pullback_of_hom_of_linearEquiv φ φc Φ hw he mo, fun v w e =>
    funext fun a => Φ.injective (congrFun (ij (a₁ := fun a => Φ (v a)) (a₂ := fun a => Φ (w a)) e) a)⟩
theorem lq_holds : SecondCurveClaim := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X _ _ _ _ _ _ _ _ _ _ _ _ _ _ X' r _ sq cp lx => lq_core X X' r sq cp lx
end ProPGrothendieck.MotivicMarkedExtensions
