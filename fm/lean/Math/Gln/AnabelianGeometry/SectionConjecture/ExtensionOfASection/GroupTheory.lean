import Gln.AnabelianGeometry.SectionConjecture.ExtensionOfASection.RestrictionOfAutomorphisms

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.SectionExtension₂
open scoped IntermediateField Classical Cardinal

section transport
variable {G H : Type} [Group G] [Group H] {g r : ℕ}

theorem map_rel (f : G →* H) (a b : Fin g → G) (c : Fin r → G) : f (rel a b c) = rel (f ∘ a) (f ∘ b) (f ∘ c) := by
  simp only [rel, map_mul, map_list_prod, List.map_ofFn]
  congr 3
  ext i
  simp

variable [TopologicalSpace G] [TopologicalSpace H]

theorem isType_map (e : G ≃* H) (h : Continuous e) (h' : Continuous e.symm) {a b : Fin g → G} {c : Fin r → G} (ht : IsType a b c) :
    IsType (e ∘ a) (e ∘ b) (e ∘ c) := by
  refine ⟨?_, fun P _ _ a' b' c' hr => ?_⟩
  · have := map_rel e.toMonoidHom a b c
    rw [ht.1, map_one] at this
    exact this.symm
  obtain ⟨t, ⟨h1, h2, h3, h4⟩, hu⟩ := ht.2 P a' b' c' hr
  refine ⟨t.comp e.symm.toMonoidHom, ⟨h1.comp_continuous h', ?_, ?_, ?_⟩, fun t' ⟨g1, g2, g3, g4⟩ => ?_⟩
  · rw [← h2]; ext; simp
  · rw [← h3]; ext; simp
  · rw [← h4]; ext; simp
  · have := hu (t'.comp e.toMonoidHom) ⟨g1.comp_continuous h, g2, g3, g4⟩
    rw [← this]; ext; simp

variable [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem map_closure [CompactSpace G] [T2Space H] (f : G →* H) (h : Continuous f) (x : G) :
    (Subgroup.zpowers x).topologicalClosure.map f = (Subgroup.zpowers (f x)).topologicalClosure := by
  rw [← MonoidHom.map_zpowers]
  apply SetLike.coe_injective
  simp only [Subgroup.coe_map, Subgroup.topologicalClosure_coe]
  exact (h.isClosedMap.closure_image_eq_of_continuous h _).symm

theorem cyc_map [CompactSpace G] [T2Space H] (e : G ≃* H) (h : Continuous e) (c : Fin r → G) :
    cyc (e ∘ c) = Subgroup.map e.toMonoidHom '' cyc c := by
  ext I
  constructor
  · rintro ⟨j, u, rfl⟩
    obtain ⟨u, rfl⟩ := e.surjective u
    exact ⟨_, ⟨j, u, rfl⟩, by rw [map_closure _ h]; simp⟩
  · rintro ⟨_, ⟨j, u, rfl⟩, rfl⟩
    exact ⟨j, e u, by rw [map_closure _ h]; simp⟩
end transport

theorem stab_conj {F L : Type} [Field F] [Field L] [Algebra F L] {u : L ≃ₐ[F] L} {w w' : ValuationSubring L} (h : Carries u w w') :
    (stab F w).map (MulAut.conj u).toMonoidHom = stab F w' := by
  ext σ
  rw [Subgroup.mem_map_equiv]
  change (∀ x, (u⁻¹ * σ * u) x ∈ w ↔ x ∈ w) ↔ ∀ x, σ x ∈ w' ↔ x ∈ w'
  rw [u.surjective.forall (p := fun x => σ x ∈ w' ↔ x ∈ w')]
  refine forall_congr' fun x => ?_
  rw [h x, ← h ((u⁻¹ * σ * u) x)]
  simp

theorem type_of_equiv {F L T : Type} [Field F] [Field L] [Field T] [Algebra F L] [Algebra F T] [IsGalois F T] (φ : L ≃ₐ[F] T)
    (η : ValuationSubring F) {g : ℕ} (a b : Fin g → (T ≃ₐ[F] T)) (c : Fin 1 → (T ≃ₐ[F] T)) (ht : IsType a b c)
    (hc : (Subgroup.zpowers (c 0)).topologicalClosure ∈ cusps {η}) :
    ∃ (a b : Fin g → (L ≃ₐ[F] L)) (c : Fin 1 → (L ≃ₐ[F] L)), IsType a b c ∧ cusps {η} = cyc c := by
  have : IsGalois F L := IsGalois.of_algEquiv φ.symm
  let e : (T ≃ₐ[F] T) ≃* (L ≃ₐ[F] L) := φ.symm.autCongr
  have he (σ x) : φ (e σ x) = σ (φ x) := by simp [e, AlgEquiv.autCongr_apply]
  have h1 : Continuous e := by
    obtain ⟨r, hr⟩ := exists_res (RingHom.id F) (φ : L →+* T) φ.commutes
    have : (e : _ → _) = r := funext fun σ => AlgEquiv.ext fun x => φ.injective ((he σ x).trans (hr σ x).symm)
    rw [this]; exact r.continuous
  have h2 : Continuous e.symm := (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) h1).symm.continuous
  refine ⟨_, _, _, isType_map e h1 h2 ht, ?_⟩
  obtain ⟨w, hw, hs⟩ := hc
  have hw : w.comap (algebraMap F T) = η := hw
  let w₀ := w.comap (φ : L →+* T)
  have hw₀ : w₀.comap (algebraMap F L) = η := by
    rw [← hw]; ext x
    exact iff_of_eq (congrArg (· ∈ w) (φ.commutes x))
  have h3 : (Subgroup.zpowers (e (c 0))).topologicalClosure = stab F w₀ := by
    have := map_closure e.toMonoidHom h1 (c 0)
    rw [hs] at this
    refine this.symm.trans ?_
    ext σ
    obtain ⟨σ, rfl⟩ := e.surjective σ
    rw [Subgroup.mem_map_equiv, e.symm_apply_apply]
    change (∀ x, σ x ∈ w ↔ x ∈ w) ↔ ∀ x, φ (e σ x) ∈ w ↔ φ x ∈ w
    rw [φ.surjective.forall]
    simp only [he]
  have h4 (u : L ≃ₐ[F] L) (w') (h : Carries u w₀ w') : stab F w' = (Subgroup.zpowers (u * e (c 0) * u⁻¹)).topologicalClosure := by
    rw [← stab_conj h, ← h3, map_closure _ (IsTopologicalGroup.continuous_conj u)]
    rfl
  ext I
  constructor
  · rintro ⟨w', hw', rfl⟩
    obtain ⟨u, hu⟩ := exists_carries (hw₀.trans (Eq.symm hw'))
    exact ⟨0, u, h4 u w' hu⟩
  · rintro ⟨j, u, rfl⟩
    obtain rfl := Subsingleton.elim j 0
    refine ⟨push u w₀, ?_, (h4 u _ (carries_push u w₀)).symm⟩
    change _ = η
    rw [← hw₀]; ext x
    have := carries_push u w₀ (algebraMap F L x)
    rwa [u.commutes] at this

theorem type_of_unr (hRE : RiemannExistenceStatement) {k F L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field L] [Algebra k F] [Algebra F L]
    (η : Place k F) (g : ℕ) (hk : #k ≤ 𝔠) (hF : IsCurve k F) (hg : genus k F = g) (hL : IsUnr k F {η.1} L) :
    ∃ (a b : Fin g → (L ≃ₐ[F] L)) (c : Fin 1 → (L ≃ₐ[F] L)), IsType a b c ∧ cusps {η.1} = cyc c := by
  obtain ⟨a, b, c, ht, hc⟩ := hRE k F g 1 (fun _ => η) hk hF hg fun _ _ _ => Subsingleton.elim _ _
  have hS : (Set.range fun _ : Fin 1 => η.1) = {η.1} := Set.range_const
  have hL' : IsUnr k F (Set.range fun _ : Fin 1 => η.1) L := by rwa [hS]
  obtain ⟨φ⟩ := hL'
  exact type_of_equiv φ η.1 a b c ht (hc 0)

section
variable {Γ Δ P : Type} [Group Γ] [TopologicalSpace Γ] [Pf Γ] [Group Δ] [TopologicalSpace Δ] [Pf Δ] [Group P] [TopologicalSpace P] [Pf P]

theorem profinite_closed_subgroup (H : Subgroup Γ) (h : IsClosed (H : Set Γ)) : Pf H :=
  haveI : CompactSpace H := isCompact_iff_compactSpace.1 h.isCompact
  {}

theorem profinite_quotient_closed_normal (N : Subgroup Γ) [N.Normal] (h : IsClosed (N : Set Γ)) : Pf (Γ ⧸ N) :=
  haveI : NonarchimedeanGroup (Γ ⧸ N) := ⟨fun U hU => by
    obtain ⟨V, hVU, hV, h1⟩ := mem_nhds_iff.1 hU
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Γ)
      (hV.preimage (QuotientGroup.continuous_mk (N := N))) h1
    refine ⟨⟨W.toSubgroup.map (QuotientGroup.mk' N), QuotientGroup.isOpenMap_coe _ W.isOpen⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hVU (hW hx)⟩
  {}

theorem type_onto (μ : Δ →ₜ* Γ) (H : Subgroup Γ) (inj : Function.Injective μ) (h : ∀ ε, ε ∈ Set.range μ ↔ ε ∈ H) {g r : ℕ}
    {a b : Fin g → Δ} {c : Fin r → Δ} (ht : IsType a b c) : ∃ (a b : Fin g → H) (c' : Fin r → H), IsType a b c' ∧
      Subgroup.map μ.toMonoidHom '' cyc c = Subgroup.map H.subtype '' cyc c' := by
  let f : Δ →* H := μ.toMonoidHom.codRestrict H fun δ => (h _).1 ⟨δ, rfl⟩
  let e : Δ ≃* H := .ofBijective f ⟨fun x y hxy => inj (congrArg Subtype.val hxy), fun y => by
    obtain ⟨x, hx⟩ := (h _).2 y.2
    exact ⟨x, Subtype.ext hx⟩⟩
  have h1 : Continuous e := μ.continuous.subtype_mk _
  have h2 : Continuous e.symm := (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) h1).symm.continuous
  refine ⟨_, _, _, isType_map e h1 h2 ht, ?_⟩
  rw [cyc_map e h1, Set.image_image]
  refine Set.image_congr fun I _ => ?_
  rw [Subgroup.map_map]
  rfl

theorem exists_ext {K : Type} [Field K] [CharZero K] (ν : Δ →ₜ* Γ) (r₁ r₂ : Γ →ₜ* P) (p : P →ₜ* Gal K) (s : Gal K →ₜ* P)
    (𝒞 : Set (Subgroup Δ)) {g : ℕ} (a b : Fin g → Δ) (c : Fin 1 → Δ) (ht : IsType a b c) (hc : 𝒞 = cyc c)
    (inj : Function.Injective ν) (norm : ν.toMonoidHom.range.Normal) (centre : Subgroup.center Δ = ⊥)
    (ps : ∀ σ, p (s σ) = σ) (pr : ∀ γ, p (r₁ γ) = p (r₂ γ)) (rν : ∀ δ, r₁ (ν δ) = 1)
    (ker : ∀ γ, r₁ γ = 1 → ∃ δ, r₂ (ν δ * γ) = 1 ∧ ∀ σ, Commute (ν σ) (ν δ * γ))
    (onto : ∀ τ, p τ = 1 → ∃ δ, r₂ (ν δ) = τ)
    (conj : ∀ γ : Γ, ∀ I ∈ 𝒞, ∃ J ∈ 𝒞, (I.map ν.toMonoidHom).map (MulAut.conj γ).toMonoidHom = J.map ν.toMonoidHom)
    (sec : ∃ I ∈ 𝒞, ∀ τ, ∃ γ, r₁ γ = τ ∧ r₂ γ = τ ∧ (I.map ν.toMonoidHom).map (MulAut.conj γ).toMonoidHom = I.map ν.toMonoidHom) :
    ∃ (X : Ext K) (β : X.E →ₜ* P) (μ : Δ →ₜ* X.E), Function.Injective μ ∧ (∀ ε, ε ∈ Set.range μ ↔ X.pr ε = 1) ∧
      X.cusps = Subgroup.map μ.toMonoidHom '' 𝒞 ∧ X.HasType g 1 ∧ Function.Surjective β ∧ (∀ ε, p (β ε) = X.pr ε) ∧
      (∃ I ∈ X.cusps, ∀ σ, ∃ ε, β ε = s σ ∧ I.map (MulAut.conj ε).toMonoidHom = I) ∧
      ∀ γ σ, r₁ γ = s σ → ∃ ε, X.pr ε = σ ∧ ∀ δ δ', ν δ' * γ = γ * ν δ → μ δ' * ε = ε * μ δ := by
  let S : Subgroup Γ := MonoidHom.eqLocus r₁.toMonoidHom (s.comp (p.comp r₁)).toMonoidHom
  have hS (γ) : γ ∈ S ↔ r₁ γ = s (p (r₁ γ)) := Iff.rfl
  have : Pf S := profinite_closed_subgroup S (isClosed_eq r₁.continuous (s.comp (p.comp r₁)).continuous)
  let N₀ : Subgroup Γ := Subgroup.centralizer (ν.toMonoidHom.range : Set Γ) ⊓ r₁.toMonoidHom.ker ⊓ r₂.toMonoidHom.ker
  have hN₀ (γ) : γ ∈ N₀ ↔ ((∀ δ, ν δ * γ = γ * ν δ) ∧ r₁ γ = 1) ∧ r₂ γ = 1 := by
    refine and_congr (and_congr ⟨fun h δ => h _ ⟨δ, rfl⟩, ?_⟩ Iff.rfl) Iff.rfl
    rintro h _ ⟨δ, rfl⟩
    exact h δ
  have cN₀ : IsClosed (N₀ : Set Γ) := by
    have : (N₀ : Set Γ) = ((⋂ δ, {γ | ν δ * γ = γ * ν δ}) ∩ {γ | r₁ γ = 1}) ∩ {γ | r₂ γ = 1} := by
      ext γ; simp [hN₀]
    rw [this]
    exact ((isClosed_iInter fun δ => isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq r₁.continuous continuous_const)).inter
      (isClosed_eq r₂.continuous continuous_const)
  let N : Subgroup S := N₀.comap S.subtype
  have : Pf (S ⧸ N) := profinite_quotient_closed_normal N (cN₀.preimage continuous_subtype_val)
  let β : S ⧸ N →ₜ* P := ⟨QuotientGroup.lift N (r₂.toMonoidHom.comp S.subtype) fun γ h => ((hN₀ _).1 h).2,
    (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 (r₂.continuous.comp continuous_subtype_val)⟩
  have hβ (γ : S) : β γ = r₂ γ := rfl
  have hνS (δ) : ν δ ∈ S := by simp [hS, rν]
  let ν' : Δ →* S := ν.toMonoidHom.codRestrict S hνS
  let μ : Δ →ₜ* S ⧸ N := ⟨(QuotientGroup.mk' N).comp ν', QuotientGroup.continuous_mk.comp (ν.continuous.subtype_mk _)⟩
  have hμ (δ) : μ δ = (ν' δ : S) := rfl
  have hsS (γ σ) (h : r₁ γ = s σ) : γ ∈ S := by rw [hS, h, ps]
  have cj (γ : S) (I J : Subgroup Δ) (h : (I.map ν.toMonoidHom).map (MulAut.conj γ.1).toMonoidHom = J.map ν.toMonoidHom) :
      (I.map μ.toMonoidHom).map (MulAut.conj (γ : S ⧸ N)).toMonoidHom = J.map μ.toMonoidHom := by
    have h1 : (I.map ν').map (MulAut.conj γ).toMonoidHom = J.map ν' := by
      apply Subgroup.map_injective S.subtype_injective
      simp only [Subgroup.map_map] at h ⊢
      exact h
    have h2 := congrArg (Subgroup.map (QuotientGroup.mk' N)) h1
    simp only [Subgroup.map_map] at h2 ⊢
    exact h2
  obtain ⟨I, hI, hsec⟩ := sec
  have iμ : Function.Injective μ := (injective_iff_map_eq_one μ).2 fun δ h => by
    have h1 := ((hN₀ _).1 ((QuotientGroup.eq_one_iff (N := N) _).1 h)).1.1
    rw [← Subgroup.mem_bot, ← centre, Subgroup.mem_center_iff]
    exact fun δ' => inj (by rw [map_mul, map_mul]; exact h1 δ')
  have kμ (ε) : ε ∈ Set.range μ ↔ p (β ε) = 1 := by
    constructor
    · rintro ⟨δ, rfl⟩
      change p (r₂ (ν δ)) = 1
      rw [← pr, rν, map_one]
    · obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective ε
      intro h
      rw [hβ, ← pr] at h
      have h1 : r₁ γ = 1 := by rw [(hS _).1 γ.2, h, map_one]
      obtain ⟨δ, h2, h3⟩ := ker γ h1
      refine ⟨δ⁻¹, ?_⟩
      rw [hμ, QuotientGroup.eq, map_inv, inv_inv]
      refine (hN₀ _).2 ⟨⟨h3, ?_⟩, h2⟩
      change r₁ (ν δ * γ) = 1
      rw [map_mul, rν, h1, mul_one]
  have hs (σ) : ∃ ε, β ε = s σ ∧ (I.map μ.toMonoidHom).map (MulAut.conj ε).toMonoidHom = I.map μ.toMonoidHom := by
    obtain ⟨γ, h1, h2, h3⟩ := hsec (s σ)
    exact ⟨((⟨γ, hsS γ σ h1⟩ : S) : S ⧸ N), h2, cj _ I I h3⟩
  let X : Ext K :=
    { E := S ⧸ N
      pr := p.comp β
      onto := fun σ => by
        obtain ⟨ε, h, -⟩ := hs σ
        exact ⟨ε, (congrArg p h).trans (ps σ)⟩
      cusps := Subgroup.map μ.toMonoidHom '' 𝒞
      conj := by
        rintro ε _ ⟨J, hJ, rfl⟩
        obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective ε
        obtain ⟨J', hJ', h⟩ := conj γ J hJ
        exact ⟨J', hJ', (cj γ J J' h).symm⟩ }
  refine ⟨X, β, μ, iμ, kμ, rfl, ?_, fun τ => ?_, fun _ => rfl, ⟨_, ⟨I, hI, rfl⟩, hs⟩, fun γ σ h => ?_⟩
  · subst hc
    exact type_onto μ _ iμ kμ ht
  · obtain ⟨ε, h, -⟩ := hs (p τ)
    obtain ⟨δ, hδ⟩ := onto (τ * (s (p τ))⁻¹) (by simp [ps])
    refine ⟨μ δ * ε, ?_⟩
    rw [map_mul, h]
    change r₂ (ν δ) * _ = _
    rw [hδ, inv_mul_cancel_right]
  · refine ⟨((⟨γ, hsS γ σ h⟩ : S) : S ⧸ N), ?_, fun δ δ' h' => ?_⟩
    · change p (r₂ γ) = σ
      rw [← pr, h, ps]
    · exact congrArg (QuotientGroup.mk' N) (Subtype.ext h' : ν' δ' * ⟨γ, hsS γ σ h⟩ = ⟨γ, hsS γ σ h⟩ * ν' δ)

theorem glue {A B : Type} [Group A] [TopologicalSpace A] [Pf A] [Group B] [TopologicalSpace B] [Pf B]
    (ν : Δ →ₜ* Γ) (q : Γ →ₜ* A) (μ : Δ →ₜ* P) (p : P →ₜ* B) (res : A →ₜ* B) (centre : Subgroup.center Δ = ⊥)
    (iν : Function.Injective ν) (kν : ∀ γ, γ ∈ Set.range ν ↔ q γ = 1) (iμ : Function.Injective μ) (kμ : ∀ ε, ε ∈ Set.range μ ↔ p ε = 1)
    (onto : Function.Surjective q) (ires : Function.Injective res)
    (ex : ∀ γ, ∃ ε, p ε = res (q γ) ∧ ∀ δ, ∃ δ', μ δ' * ε = ε * μ δ ∧ ν δ' * γ = γ * ν δ) :
    ∃ α : Γ →ₜ* P, Function.Injective α ∧ (∀ ε, ε ∈ Set.range α ↔ p ε ∈ Set.range res) ∧ (∀ γ, p (α γ) = res (q γ)) ∧
      ∀ δ, α (ν δ) = μ δ := by
  let R (γ : Γ) (ε : P) : Prop := p ε = res (q γ) ∧ ∀ δ, ∃ δ', μ δ' = ε * μ δ * ε⁻¹ ∧ ν δ' = γ * ν δ * γ⁻¹
  have cen (δ : Δ) (h : ∀ δ', δ' * δ = δ * δ') : δ = 1 := by
    rwa [← Subgroup.mem_bot, ← centre, Subgroup.mem_center_iff]
  have uniq {γ ε ε'} (h : R γ ε) (h' : R γ ε') : ε = ε' := by
    obtain ⟨δ, hδ⟩ := (kμ (ε⁻¹ * ε')).2 (by rw [map_mul, map_inv, h.1, h'.1, inv_mul_cancel])
    have : δ = 1 := cen δ fun d => iμ (by
      obtain ⟨d₁, a1, a2⟩ := h.2 d
      obtain ⟨d₂, b1, b2⟩ := h'.2 d
      obtain rfl := iν (a2.trans b2.symm)
      have := a1.symm.trans b1
      rw [map_mul, map_mul, hδ]
      calc μ d * (ε⁻¹ * ε') = ε⁻¹ * (ε * μ d * ε⁻¹) * ε' := by group
        _ = _ := by rw [this]; group)
    rw [this, map_one] at hδ
    exact inv_mul_eq_one.1 hδ.symm
  have mul {γ ε γ' ε'} (h : R γ ε) (h' : R γ' ε') : R (γ * γ') (ε * ε') := by
    refine ⟨by rw [map_mul, map_mul, map_mul, h.1, h'.1], fun δ => ?_⟩
    obtain ⟨d, a1, a2⟩ := h'.2 δ
    obtain ⟨d', b1, b2⟩ := h.2 d
    exact ⟨d', by rw [b1, a1]; group, by rw [b2, a2]; group⟩
  have base (δ) : R (ν δ) (μ δ) :=
    ⟨by rw [(kμ _).1 ⟨δ, rfl⟩, (kν _).1 ⟨δ, rfl⟩, map_one], fun d => ⟨δ * d * δ⁻¹, by simp, by simp⟩⟩
  have ex' (γ) : ∃ ε, R γ ε := by
    obtain ⟨ε, h1, h2⟩ := ex γ
    refine ⟨ε, h1, fun δ => ?_⟩
    obtain ⟨d, a1, a2⟩ := h2 δ
    exact ⟨d, eq_mul_inv_of_mul_eq a1, eq_mul_inv_of_mul_eq a2⟩
  choose f hf using ex'
  have cont : Continuous f := by
    apply continuous_of_isClosed_graph
    have : f.graph = {x : Γ × P | p x.2 = res (q x.1)} ∩ ⋂ δ, (fun x : Γ × P => (x.2 * μ δ * x.2⁻¹, x.1 * ν δ * x.1⁻¹)) ⁻¹'
        Set.range fun d => (μ d, ν d) := by
      ext x
      have : x ∈ f.graph ↔ R x.1 x.2 := ⟨fun h => (show f x.1 = x.2 from h) ▸ hf x.1, fun h => uniq (hf _) h⟩
      rw [this]
      simp [R]
    rw [this]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun δ => (isCompact_range (by fun_prop)).isClosed.preimage (by fun_prop))
  let α : Γ →ₜ* P := ⟨MonoidHom.mk' f fun γ γ' => uniq (hf _) (mul (hf γ) (hf γ')), cont⟩
  have h1 (γ) : p (α γ) = res (q γ) := (hf γ).1
  have h2 (δ) : α (ν δ) = μ δ := uniq (hf _) (base δ)
  refine ⟨α, (injective_iff_map_eq_one α).2 fun γ h => ?_, fun ε => ⟨?_, ?_⟩, h1, h2⟩
  · obtain ⟨δ, rfl⟩ := (kν γ).2 (ires (by rw [← h1, h, map_one, map_one]))
    rw [h2] at h
    rw [(injective_iff_map_eq_one μ).1 iμ δ h, map_one]
  · rintro ⟨γ, rfl⟩
    exact ⟨_, (h1 γ).symm⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨γ, rfl⟩ := onto σ
    obtain ⟨δ, hδ⟩ := (kμ (ε * (α γ)⁻¹)).2 (by rw [map_mul, map_inv, h1, hσ, mul_inv_cancel])
    exact ⟨ν δ * γ, by rw [map_mul, h2, hδ, inv_mul_cancel_right]⟩
end

end SectionsAndComplements.FunctionField₂.SectionExtension₂
