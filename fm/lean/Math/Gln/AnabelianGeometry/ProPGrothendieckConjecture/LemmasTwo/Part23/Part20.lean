import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group E] [TopologicalSpace E] [Pf E] {j : Q →* E} {κ : E →* MulAut Q} {r : E →* padicAbsGaloisGroup p}
  {ψ : Q → ℂ_[p]} {S S' S'' : Subgroup E}
omit [Pf Q] in
theorem additive_hom_mul (h : IsZeroExtendedHom ⊤ ψ) (x y : Q) : ψ (x * y) = ψ x + ψ y := h.2.2 x trivial y trivial
omit [Pf Q] in
theorem additive_hom_inv (h : IsZeroExtendedHom ⊤ ψ) (x : Q) : ψ x⁻¹ = -ψ x := by
  have h1 : ψ 1 = 0 := by simpa using additive_hom_mul h 1 1
  have h2 := additive_hom_mul h x x⁻¹
  rw [mul_inv_cancel, h1] at h2
  linear_combination -h2
omit [Pf Q] [Pf E] in
theorem Ax_r_j_eq_one (a : IsFiniteIndexLocalAction j κ r) (c : Q) : r (j c) = 1 := DFunLike.congr_fun a.2.2.2.2.2.2.1 c
theorem isInducing_of_isFiniteIndexLocalAction (a : IsFiniteIndexLocalAction j κ r) : IsInducing j := (a.2.2.1.isClosedEmbedding a.2.2.2.1).isInducing
theorem eventually_mem_nhds_of_image_eq (a : IsFiniteIndexLocalAction j κ r) {W : Set Q} (hW : W ∈ 𝓝 1) : ∀ᶠ e in 𝓝 (1 : E), ∀ c, j c = e → c ∈ W := by
  rw [(isInducing_of_isFiniteIndexLocalAction a).nhds_eq_comap, map_one] at hW
  obtain ⟨V, hV, sub⟩ := mem_comap.1 hW
  filter_upwards [hV] with e he c hc
  exact sub (show j c ∈ V by rwa [hc])
theorem Ax_tendsto_action_one (a : IsFiniteIndexLocalAction j κ r) (q : Q) : Tendsto (fun e => κ e q) (𝓝 1) (𝓝 q) := by
  rw [(isInducing_of_isFiniteIndexLocalAction a).tendsto_nhds_iff]
  have c : Continuous fun e : E => e * j q * e⁻¹ := by fun_prop
  have e : j ∘ (fun e => κ e q) = fun e : E => e * j q * e⁻¹ := funext fun e => a.2.2.2.2.2.2.2.1 e q
  rw [e]
  simpa using c.tendsto 1
theorem section_difference_relation_symm (a : IsFiniteIndexLocalAction j κ r) (h : IsZeroExtendedHom ⊤ ψ) (n : DifferenceIsCoboundary j r ψ S S') : DifferenceIsCoboundary j r ψ S' S := by
  obtain ⟨b, hb⟩ := n
  refine ⟨-b, ?_⟩
  have t : Tendsto (fun z : E × Q => (j z.2 * z.1, z.2⁻¹)) (𝓝 1) (𝓝 1) := by
    have cj := a.2.2.1
    have c : Continuous fun z : E × Q => (j z.2 * z.1, z.2⁻¹) := by fun_prop
    exact c.tendsto' 1 1 (by ext <;> simp)
  filter_upwards [t.eventually hb] with z hz h1 h2
  have h3 : ψ z.2⁻¹ = r (j z.2 * z.1) • b - b := hz h2 (show j z.2⁻¹ * (j z.2 * z.1) ∈ S' by simpa using h1)
  rw [additive_hom_inv h, map_mul, Ax_r_j_eq_one a, one_mul] at h3
  simp only [padicAbsGalois_smul_def, map_neg] at h3 ⊢
  linear_combination -h3
theorem Nl_map_conj (a : IsFiniteIndexLocalAction j κ r) (w : SubgroupFunctionCondition κ r ⊤ 0 ψ) (n : DifferenceIsCoboundary j r ψ S S') (q : Q) : DifferenceIsCoboundary j r ψ S (S'.map (MulAut.conj (j q)).toMonoidHom) := by
  obtain ⟨b, hb⟩ := n
  refine ⟨b - ψ q, ?_⟩
  have t1 : Tendsto (fun z : E × Q => z.1) (𝓝 1) (𝓝 1) := continuous_fst.tendsto 1
  have t2 : Tendsto (fun z : E × Q => z.2) (𝓝 1) (𝓝 1) := continuous_snd.tendsto 1
  have t3 : Tendsto (fun z : E × Q => q⁻¹ * z.2 * κ z.1 q) (𝓝 1) (𝓝 1) := by
    have := (tendsto_const_nhds (x := q⁻¹)).mul t2 |>.mul ((Ax_tendsto_action_one a q).comp t1)
    simpa using this
  have t : Tendsto (fun z : E × Q => (z.1, q⁻¹ * z.2 * κ z.1 q)) (𝓝 1) (𝓝 1) := t1.prodMk_nhds t3
  filter_upwards [t.eventually hb, t1.eventually w.2] with z hz hw h1 h2
  obtain ⟨s', hs', e⟩ := Subgroup.mem_map.1 h2
  have e' : j q * s' * (j q)⁻¹ = j z.2 * z.1 := e
  have e2 : j (q⁻¹ * z.2 * κ z.1 q) * z.1 = s' := by
    rw [map_mul, map_mul, a.2.2.2.2.2.2.2.1, map_inv]
    have : (j q)⁻¹ * j z.2 * (z.1 * j q * z.1⁻¹) * z.1 = (j q)⁻¹ * (j z.2 * z.1) * j q := by group
    rw [this, ← e']; group
  have h3 : ψ (q⁻¹ * z.2 * κ z.1 q) = r z.1 • b - b := hz h1 (show j (q⁻¹ * z.2 * κ z.1 q) * z.1 ∈ S' by rwa [e2])
  rw [additive_hom_mul w.1, additive_hom_mul w.1, additive_hom_inv w.1, hw, pow_zero, one_mul] at h3
  simp only [padicAbsGalois_smul_def, map_sub] at h3 ⊢
  linear_combination h3
theorem section_difference_relation_trans (sh : ShrinkingClaim) (a : IsFiniteIndexLocalAction j κ r) (h : IsZeroExtendedHom ⊤ ψ) (n : DifferenceIsCoboundary j r ψ S S') (se : FirstSubgroupCondition r S') (n' : DifferenceIsCoboundary j r ψ S' S'') : DifferenceIsCoboundary j r ψ S S'' := by
  obtain ⟨b, hb⟩ := n
  obtain ⟨b', hb'⟩ := n'
  refine ⟨b + b', ?_⟩
  have e1 : 𝓝 (1 : E × Q) = 𝓝 1 ×ˢ 𝓝 1 := nhds_prod_eq
  rw [e1] at hb hb' ⊢
  obtain ⟨pa₁, hpa₁, pb₁, hpb₁, H₁⟩ := eventually_prod_iff.1 hb
  obtain ⟨pa₂, hpa₂, pb₂, hpb₂, H₂⟩ := eventually_prod_iff.1 hb'
  have m : ∀ᶠ x : Q × Q in 𝓝 1 ×ˢ 𝓝 1, pb₂ (x.1 * x.2) := by
    rw [← nhds_prod_eq]
    exact (continuous_mul.tendsto' ((1 : Q), (1 : Q)) 1 (by simp)).eventually hpb₂
  obtain ⟨pc, hpc, pd, hpd, H₃⟩ := eventually_prod_iff.1 m
  have hW : {c : Q | pd c ∧ pb₁ c⁻¹} ∈ 𝓝 1 := hpd.and ((continuous_inv.tendsto' (1 : Q) 1 inv_one).eventually hpb₁)
  obtain ⟨V, hV, hVp⟩ : ∃ V ∈ 𝓝 (1 : E), ∀ e ∈ V, pa₂ e ∧ (r e = 1 → e ∈ j.range) ∧ ∀ c, j c = e → pd c ∧ pb₁ c⁻¹ :=
    ⟨_, hpa₂.and (a.2.2.2.2.2.2.2.2.1.and (eventually_mem_nhds_of_image_eq a hW)), fun _ he => he⟩
  have cr := a.2.2.2.2.1
  have ck : IsClosed (r.ker : Set E) := by rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage cr
  have hAN : (r.ker : Set E) * (S' : Set E) ∈ 𝓝 1 := by
    refine mem_of_superset (cr.tendsto' 1 1 (map_one r) se.2) ?_
    rintro e ⟨s, hs, es⟩
    exact ⟨e * s⁻¹, by simp [MonoidHom.mem_ker, es], s, hs, by group⟩
  have key := sh E S' r.ker V se.1 ck inferInstance hV hAN
  refine eventually_prod_iff.2 ⟨fun e => pa₁ e ∧ e ∈ ((r.ker : Set E) ∩ V) * ((S' : Set E) ∩ V), hpa₁.and key, pc, hpc, fun {e} he {c} hc h1 h2 => ?_⟩
  obtain ⟨a₀, ⟨ha, hVa⟩, n₀, ⟨hn, hVn⟩, rfl⟩ := he.2
  obtain ⟨c₀, rfl⟩ := (hVp _ hVa).2.1 ha
  have hw := (hVp _ hVa).2.2 c₀ rfl
  have f1 : ψ c₀⁻¹ = r (j c₀ * n₀) • b - b := H₁ he.1 hw.2 h1 (show j c₀⁻¹ * (j c₀ * n₀) ∈ S' by simpa using hn)
  have f2 : ψ (c * c₀) = r n₀ • b' - b' := H₂ (hVp _ hVn).1 (H₃ hc hw.1) hn (show j (c * c₀) * n₀ ∈ S'' by simpa [mul_assoc] using h2)
  have f3 : ψ c = ψ (c * c₀) + ψ c₀⁻¹ := by rw [← additive_hom_mul h]; simp
  show ψ c = r (j c₀ * n₀) • (b + b') - (b + b')
  rw [f3, f1, f2, map_mul, Ax_r_j_eq_one a, one_mul]
  simp only [padicAbsGalois_smul_def, map_add]
  ring
end
theorem aux_weight_implication (sh : ShrinkingClaim) : CurveGraphClaim := fun _ _ _ _ _ _ _ _ _ _ _ _ _ a _ _ _ w n =>
  ⟨section_difference_relation_symm a w.1 n, fun _ se n' => section_difference_relation_trans sh a w.1 n se n', Nl_map_conj a w n⟩
end ProPGrothendieck.MotivicMarkedExtensions.W
