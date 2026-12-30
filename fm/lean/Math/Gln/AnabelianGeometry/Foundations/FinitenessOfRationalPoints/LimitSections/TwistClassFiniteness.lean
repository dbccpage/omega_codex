import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.RelativeCocycleCovers

namespace PadicSections
namespace B

theorem relative_cocycles_twist_class_main {F Γ Y : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] (p : ℕ) (hp : 0 < p) (I : Set Γ) (P : Γ → Prop)
    (hHer : ∀ B : ℕ, ∃ W0 : Subgroup Γ, W0.Normal ∧ IsOpen (W0 : Set Γ) ∧ I ⊆ W0 ∧
      ∀ W : Subgroup Γ, IsOpen (W : Set Γ) → W.index ≤ B → I ⊆ W → W0 ≤ W)
    (hFrb : ∀ W U : Subgroup Γ, U.Normal → IsOpen (U : Set Γ) → U ≤ W → ∀ g ∈ W,
      ∃ σ ∈ W, P σ ∧ ∃ τ ∈ W, ∃ n : ℤ, g⁻¹ * (τ * σ ^ n * τ⁻¹) ∈ U)
    (α : Γ →* MulAut F) (hα : ∀ γ, Continuous (α γ))
    (pt : ℕ → Y) (c : ℕ → Γ → F) (hc : ∀ i, IsCocycle α (c i))
    (hUnr : ∀ σ ∈ I, α σ = 1 ∧ ∀ i, c i σ = 1)
    (hCont : ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) →
      IsOpen {γ : Γ | ∀ f, f⁻¹ * α γ f ∈ V} ∧ ∀ i, IsOpen {γ : Γ | c i γ ∈ V})
    (hSpec : ∀ σ, P σ → ∃ (R : Type) (_ : Finite R) (red : Y → R), ∀ i i',
      red (pt i) = red (pt i') → ∃ a, c i' σ = a⁻¹ * c i σ * α σ a)
    (apply_eq_root_pow_mul : ∀ G : Subgroup Γ, IsOpen (G : Set Γ) → ∀ i,
      {i' | ∃ f, ∀ γ ∈ G, c i' γ = f⁻¹ * c i γ * α γ f}.Finite)
    (SS : ℕ → Subgroup F) (hSSn : ∀ m, (SS m).Normal) (hSSo : ∀ m, IsOpen (SS m : Set F))
    (hSSb : ∀ U ∈ nhds (1 : F), ∃ m, (SS m : Set F) ⊆ U)
    (hCls : TwistClassClosed.{0, 0})
    (c₀ : Γ → F) (hc₀ : IsCocycle α c₀) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hconv : ∀ U : Subgroup F, U.Normal → IsOpen (U : Set F) →
      ∃ i₀, ∀ i, i₀ ≤ i → ∀ γ, rel (c (φ i)) c₀ γ ∈ U)
    (hc₀I : ∀ σ ∈ I, c₀ σ = 1)
    (α' : Γ →* MulAut F) (hreb : IsConjugatedByCocycle α α' c₀)
    (hG : PureGroupConclusion p F Γ α') : False := by
  classical
  obtain ⟨G, F₀, V, r, hF₀n, hF₀o, -, hVn, hVo, hGV, hconc⟩ := hG
  have hc₀o : ∀ U : Subgroup F, U.Normal → IsOpen (U : Set F) → IsOpen {γ : Γ | c₀ γ ∈ U} := by
    intro U hUn hUo
    obtain ⟨i₀, hi₀⟩ := hconv U hUn hUo
    have e : {γ : Γ | c₀ γ ∈ U} = {γ : Γ | c (φ i₀) γ ∈ U} := by
      ext γ
      have h := hi₀ i₀ le_rfl γ
      simp only [rel] at h
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hγ; have := U.mul_mem h hγ; simpa using this
      · intro hγ; have := U.mul_mem (U.inv_mem h) hγ; simpa using this
    rw [e]; exact (hCont U hUn hUo).2 _
  have hGo : IsOpen (G : Set Γ) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    have hO := ((hCont V hVn hVo).1).inter (hc₀o V hVn hVo)
    refine Filter.mem_of_superset (hO.mem_nhds ⟨fun f => by simp, ?_⟩) ?_
    · show c₀ 1 ∈ V
      rw [cocycle_apply_one α c₀ hc₀]; exact V.one_mem
    · rintro γ ⟨ha, hcγ⟩
      apply hGV
      intro f
      rw [hreb]
      have e : f⁻¹ * (c₀ γ * α γ f * (c₀ γ)⁻¹) =
          (f⁻¹ * α γ f) * ((α γ f)⁻¹ * c₀ γ * (α γ f)⁻¹⁻¹) * (c₀ γ)⁻¹ := by group
      rw [e]
      exact V.mul_mem (V.mul_mem (ha f) (hVn.conj_mem _ hcγ _)) (V.inv_mem hcγ)
  have hIG : I ⊆ G := fun σ hσ => hGV σ (fun f => by
    rw [hreb, (hUnr σ hσ).1, hc₀I σ hσ]; simp)
  obtain ⟨W0, hW0n, hW0o, -, hW0⟩ := hHer (G.index * p ^ r)
  have hp_r : 0 < p ^ r := pow_pos hp r
  have hW0G : W0 ≤ G := hW0 G hGo (Nat.le_mul_of_pos_right _ hp_r) hIG
  have hindexNeZero : W0.index ≠ 0 := by
    have : Finite (Γ ⧸ W0) := Subgroup.quotient_finite_of_isOpen _ hW0o
    exact Subgroup.index_ne_zero_of_finite
  have hrel : (W0.subgroupOf G).index ≠ 0 := by
    have h := Subgroup.relIndex_mul_index hW0G
    intro h0; apply hindexNeZero; rw [← h, Subgroup.relIndex, h0, zero_mul]
  have : Finite (G ⧸ W0.subgroupOf G) := Subgroup.index_ne_zero_iff_finite.mp hrel
  have hF := fun q : G ⧸ W0.subgroupOf G => hFrb G W0 hW0n hW0o hW0G (q.out : Γ) q.out.2
  choose σ hσG hPσ τ hτG n hn using hF
  choose R hRf red hred using fun q => hSpec (σ q) (hPσ q)
  have : ∀ q, Finite (R q) := hRf
  let code : ℕ → (∀ q, R q) := fun i q => red q (pt (φ i))
  obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber code
  have hfreq : ∃ᶠ i in Filter.atTop, code i = v := by
    rw [Nat.frequently_atTop_iff_infinite]; exact Set.infinite_coe_iff.mp hv
  obtain ⟨ψ, hψ, hψv⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hcont : ∀ q (k : ℕ), Contact α' (rel (c (φ (ψ k))) c₀) (σ q) := by
    intro q k
    have htw : ∀ k', ∃ a, c (φ (ψ k')) (σ q) = a⁻¹ * c (φ (ψ 0)) (σ q) * α (σ q) a := by
      intro k'
      apply hred q
      have h1 := congrFun (hψv 0) q
      have h2 := congrFun (hψv k') q
      simp only [code] at h1 h2
      rw [h1, h2]
    obtain ⟨b, hb⟩ := hCls F SS hSSn hSSb Γ α hα (fun k' => c (φ (ψ k'))) c₀ (σ q)
      (c (φ (ψ 0)) (σ q)) htw (fun m => by
        obtain ⟨i₀, hi₀⟩ := hconv (SS m) (hSSn m) (hSSo m)
        exact ⟨i₀, fun i hi => hi₀ (ψ i) (hi.trans (hψ.id_le i)) (σ q)⟩)
    obtain ⟨a, ha⟩ := htw k
    exact contact_rel_of_twists α α' _ c₀ hreb (σ q) _ a b ha hb
  obtain ⟨i₁, hi₁⟩ := hconv F₀ hF₀n hF₀o
  have htwist : ∀ k, i₁ ≤ k → ∃ f : F, ∀ γ ∈ G, c₀ γ = f⁻¹ * c (φ (ψ k)) γ * α γ f := by
    intro k hk
    have hcoc : IsCocycle (α'.comp G.subtype) (fun γ : G => rel (c (φ (ψ k))) c₀ γ) := by
      have h := isCocycle_rel α α' (c (φ (ψ k))) c₀ (hc _) hc₀ hreb
      intro a b; exact h a b
    have hrep : ∀ g : G, ∃ g' : G,
        Contact (α'.comp G.subtype) (fun γ : G => rel (c (φ (ψ k))) c₀ γ) g' ∧
        ((g'⁻¹ * g : G) : Γ) ∈ W0 := by
      intro g
      let q : G ⧸ W0.subgroupOf G := (g : G ⧸ W0.subgroupOf G)
      refine ⟨⟨τ q, hτG q⟩ * ⟨σ q, hσG q⟩ ^ n q * ⟨τ q, hτG q⟩⁻¹, ?_, ?_⟩
      · apply contact_conj _ _ hcoc
        apply contact_zpow _ _ hcoc
        obtain ⟨f, hf⟩ := hcont q k
        exact ⟨f, hf⟩
      · have hq : ((q.out : G) : Γ)⁻¹ * (g : Γ) ∈ W0 := by
          have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
          rw [Subgroup.mem_subgroupOf] at h
          simpa using h
        have hn' := hn q
        have e : (((⟨τ q, hτG q⟩ * ⟨σ q, hσG q⟩ ^ n q * ⟨τ q, hτG q⟩⁻¹ : G)⁻¹ * g : G) : Γ) =
            ((q.out : Γ)⁻¹ * (τ q * σ q ^ n q * (τ q)⁻¹))⁻¹ * ((q.out : Γ)⁻¹ * g) := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]
          group
        rw [e]; exact W0.mul_mem (W0.inv_mem hn') hq
    have hcov := covers_relative_cocycle I α α' c₀ hreb (c (φ (ψ k))) (hc _) hc₀ G hGo hIG
      (fun σ' hσ' => ⟨(hUnr σ' hσ').1, (hUnr σ' hσ').2 _, hc₀I σ' hσ'⟩)
      (fun U hUn hUo => ⟨(hCont U hUn hUo).1, (hCont U hUn hUo).2 _, hc₀o U hUn hUo⟩)
      (p ^ r) hp_r W0 hW0 hrep
    obtain ⟨f, hf⟩ := hconc (fun γ : G => rel (c (φ (ψ k))) c₀ γ) hcoc
      (fun γ => hi₁ (ψ k) (hk.trans (hψ.id_le k)) γ) hcov
    refine ⟨f, fun γ hγ => ?_⟩
    have h : f⁻¹ * (c (φ (ψ k)) γ * (c₀ γ)⁻¹) * α' γ f = 1 := hf ⟨γ, hγ⟩
    rw [hreb] at h
    have e : f⁻¹ * (c (φ (ψ k)) γ * (c₀ γ)⁻¹) * (c₀ γ * α γ f * (c₀ γ)⁻¹) =
        (f⁻¹ * c (φ (ψ k)) γ * α γ f) * (c₀ γ)⁻¹ := by group
    rw [e, mul_inv_eq_one] at h
    exact h.symm
  choose! ff hff using htwist
  have hsub : Set.range (fun k => φ (ψ (k + i₁))) ⊆
      {i' | ∃ f, ∀ γ ∈ G, c i' γ = f⁻¹ * c (φ (ψ i₁)) γ * α γ f} := by
    rintro _ ⟨k, rfl⟩
    refine ⟨ff i₁ * (ff (k + i₁))⁻¹, fun γ hγ => ?_⟩
    have h1 := hff (k + i₁) (Nat.le_add_left _ _) γ hγ
    have h2 := hff i₁ le_rfl γ hγ
    have hX : c (φ (ψ (k + i₁))) γ = ff (k + i₁) * c₀ γ * (α γ (ff (k + i₁)))⁻¹ := by
      rw [h1]; group
    rw [hX, h2]
    simp only [map_mul, map_inv]
    group
  have hinj : Function.Injective (fun k => φ (ψ (k + i₁))) :=
    (hφ.comp hψ).injective.comp (add_left_injective i₁)
  exact (Set.infinite_range_of_injective hinj) ((apply_eq_root_pow_mul G hGo (φ (ψ i₁))).subset hsub)

end B
end PadicSections
