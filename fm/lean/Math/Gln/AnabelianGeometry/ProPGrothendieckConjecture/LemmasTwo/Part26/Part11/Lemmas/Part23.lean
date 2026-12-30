import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part22

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.CuspidalExtension Module Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem lx_of_lm_proP_quotient {p : ℕ} [Fact p.Prime] {g : ℕ} {K κ P E Q E' : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    [Group Q] [TopologicalSpace Q] [Pf Q] [Group E'] [TopologicalSpace E'] [Pf E'] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} (xt : IsGaloisExtensionByGroup j π) (X : Mx (cy p K κ) g 0 Q E') (r : P →* Q)
    (rc : Continuous r) (rs : Surjective r) (rk : ∀ x, r x = 1 ↔ x ∈ sInf (pcS p P)) (φ : E →* E') (mc : Continuous φ) (ms : Surjective φ) (hm : ∀ y, φ (j y) = X.j (r y))
    (hπ : ∀ e, X.π (φ e) = π e) (lx : LayerCohomologyPowerIsMotivic p {{1}} j π) : LocalExtensionCondition X := by
  intro O' N' Δ' _ H' ϖ' η' hN' hΔ' hH' hϖ' hη' h0
  replace hN' : ∀ e, e ∈ N' ↔ ∀ x : O', ∃ y : O', X.j y = e * X.j x * e⁻¹ := hN'
  replace hΔ' : ∀ e, e ∈ Δ' ↔ ∃ x : O', X.j x = e.1 := hΔ'
  replace hϖ' : ∀ e : N', ϖ' e = X.π e := hϖ'
  replace hη' : ∀ (e : N') (l : H') (x y : O'), X.j y = e * X.j x * e.1⁻¹ → (η' e l).1 y = l.1 x := hη'
  let Qo : OpenSubgroup P := ⟨O'.toSubgroup.comap r, O'.isOpen.preimage rc⟩
  let f : Qo →* O' := { toFun := fun x => ⟨r x.1, x.2⟩, map_one' := Subtype.ext (map_one r), map_mul' := fun x y => Subtype.ext (map_mul r _ _) }
  have fc : Continuous f := Continuous.subtype_mk (rc.comp continuous_subtype_val) _
  have fs : Surjective f := fun y => by obtain ⟨u, a⟩ := rs y.1; exact ⟨⟨u, show r u ∈ O' from a ▸ y.2⟩, Subtype.ext a⟩
  have : CompactSpace Qo := isCompact_iff_compactSpace.1 Qo.isClosed.isCompact
  obtain ⟨N, Δ, _, H, ϖ, η, hN, hΔ, hH, hϖ, hη⟩ := k_dat (p := p) xt Qo
  have le : sInf (pcS p P) ≤ Qo.toSubgroup := fun x hx => show r x ∈ O' from (rk x).2 hx ▸ one_mem _
  have hk : ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : Qo | x.1 ∈ ⋃₀ ({{1}} : Set (Set P))}, ∀ x, f x = 1 → l x = 0 := fun l a x e => apply_eq_zero_of_mem_proP_kernel Qo le a x ((rk _).1 (congrArg Subtype.val e))
  have s1 : ∀ z : P, z ∈ ⋃₀ ({{1}} : Set (Set P)) ↔ z = 1 := fun z => by simp
  have s2 : ∀ z : Q, z ∈ ⋃₀ MotivicMarkedExtensions.CuspGroups₄ X.S ↔ z = 1 := fun z => by simp [MotivicMarkedExtensions.CuspGroups₄]
  obtain ⟨Φ, hΦ⟩ := lq_bij f fc fs (fun x a => (s2 _).2 (by rw [show (f x).1 = r x.1 from rfl, (s1 _).1 a, map_one])) (fun y b => ⟨1, (s1 _).2 rfl, Subtype.ext ((map_one r).trans ((s2 _).1 b).symm)⟩) hk hH hH'
  have K2 : ∀ e : E, (∃ x : O', X.j x = φ e) → ∃ x : Qo, j x = e := fun e ⟨x, a⟩ => by
    have b : π e = 1 := by rw [← hπ, ← a, Mx_proj_comp_j]
    obtain ⟨q, c⟩ := xt.2.2.2.2.le b
    exact ⟨⟨q, show r q ∈ O' from X.inj (a.trans (by rw [← c, hm])) ▸ x.2⟩, c⟩
  have K1 : ∀ e : E, φ e ∈ N' → e ∈ N := fun e a => (hN _).2 fun x => by
    obtain ⟨y, b⟩ := (hN' _).1 a (f x)
    exact K2 (e * j x * e⁻¹) ⟨y, by rw [map_mul, map_mul, map_inv, hm]; exact b⟩
  have K3 : ∀ (e e₂ : E) (a : e ∈ N) (b : e₂ ∈ N), (∃ x : O', X.j x = (φ e)⁻¹ * φ e₂) → ((⟨e, a⟩ : N) : N ⧸ Δ) = (⟨e₂, b⟩ : N) := fun e e₂ a b h =>
    QuotientGroup.eq.2 ((hΔ _).2 (K2 (e⁻¹ * e₂) (by rwa [map_mul, map_inv])))
  let s : E' → E := surjInv ms
  have hs : ∀ e, φ (s e) = e := surjInv_eq ms
  have sN : ∀ e : N', s e.1 ∈ N := fun e => K1 _ ((hs _).symm ▸ e.2)
  let φ₀ : N' →* N ⧸ Δ := MonoidHom.mk' (fun e => ((⟨s e.1, sN e⟩ : N) : N ⧸ Δ)) fun a b =>
    K3 (s (a * b).1) (s a.1 * s b.1) _ (mul_mem (sN a) (sN b)) ⟨1, by simp [hs]⟩
  let φq : N' ⧸ Δ' →* N ⧸ Δ := QuotientGroup.lift Δ' φ₀ fun e a => (QuotientGroup.eq_one_iff _).2 ((hΔ _).2 (K2 (s e.1) (by rw [hs]; exact (hΔ' e).1 a)))
  have K4 : ∀ (e' : N') (e : E) (h : φ e = e'.1), φq e' = ((⟨e, K1 e (h ▸ e'.2)⟩ : N) : N ⧸ Δ) := fun e' e h => K3 _ _ _ _ ⟨1, by simp [hs, h]⟩
  have φc : Continuous φq := by
    refine (QuotientGroup.isQuotientMap_mk Δ').continuous_iff.2 ?_
    refine ((mc.isClosedMap.restrictPreimage (N' : Set E')).isQuotientMap mc.restrictPreimage (Set.restrictPreimage_surjective _ ms)).continuous_iff.2 ?_
    have : Continuous fun e : φ ⁻¹' (N' : Set E') => ((⟨e.1, K1 e.1 e.2⟩ : N) : N ⧸ Δ) := continuous_quot_mk.comp (Continuous.subtype_mk continuous_subtype_val _)
    convert this using 1
    exact funext fun e => K4 ⟨φ e.1, e.2⟩ e.1 rfl
  have hw : ∀ q, ϖ' q = ϖ (φq q) := fun q => by
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    rw [K4 e (s e.1) (hs _), hϖ, hϖ']
    exact funext fun y => by rw [← hπ, hs]
  have he : ∀ q l, Φ (η' q l) = η (φq q) (Φ l) := fun q l => by
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    rw [K4 e (s e.1) (hs _)]
    refine Subtype.ext (funext fun y => ?_)
    obtain ⟨x, a⟩ := (hN _).1 (inv_mem (sN e)) y
    have b : j y = s e.1 * j x * (s e.1)⁻¹ := by rw [a]; group
    rw [hΦ, hη ⟨_, sN e⟩ (Φ l) x y b, hΦ]
    refine hη' e l _ _ ?_
    have := congrArg φ b
    rwa [map_mul, map_mul, map_inv, hm, hm, hs] at this
  have hn : H ≠ ⊥ := by
    have := Submodule.nontrivial_iff_ne_bot.2 h0
    exact Submodule.nontrivial_iff_ne_bot.1 Φ.injective.nontrivial
  obtain ⟨Ω', _, _, _, t, C, ε, d, T, mo, ij⟩ := lx Qo N Δ H ϖ η hN hΔ hH hϖ hη hn
  exact ⟨Ω', _, _, inferInstance, t, C, ε, d, fun a => T a ∘ₗ Φ.toLinearMap, motive_pullback_of_hom_of_linearEquiv φq φc Φ hw he mo, fun v w e =>
    funext fun a => Φ.injective (congrFun (ij (a₁ := fun a => Φ (v a)) (a₂ := fun a => Φ (w a)) e) a)⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
