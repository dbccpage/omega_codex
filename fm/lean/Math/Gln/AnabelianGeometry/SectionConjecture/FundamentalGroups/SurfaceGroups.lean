import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.SurfaceGroups₃
open scoped Classical Topology
open Filter

section groups
variable {G H : Type} [Group G] [Group H] {g r : ℕ} {a b : Fin g → G} {c : Fin r → G}

theorem map_rel (f : G →* H) : f (rel a b c) = rel (f ∘ a) (f ∘ b) (f ∘ c) := by
  simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]

theorem rel_comm {A : Type} [CommGroup A] (a b : Fin g → A) (c : Fin r → A) : rel a b c = ∏ j, c j := by
  simp [rel, List.prod_ofFn]

variable [TopologicalSpace G] [TopologicalSpace H]

theorem isType_congr (h : IsType a b c) (e : G ≃* H) (he : Continuous e) (he' : Continuous e.symm) :
    IsType (e ∘ a) (e ∘ b) (e ∘ c) := by
  refine ⟨?_, fun P _ _ a' b' c' hr => ?_⟩
  · have := map_rel (a := a) (b := b) (c := c) e.toMonoidHom
    rw [h.1, map_one] at this
    exact this.symm
  obtain ⟨t, ⟨h0, h1, h2, h3⟩, hu⟩ := h.2 P a' b' c' hr
  refine ⟨t.comp e.symm.toMonoidHom, ⟨h0.comp_continuous he', ?_, ?_, ?_⟩, fun t' ⟨k0, k1, k2, k3⟩ => ?_⟩
  · rw [← h1]; ext; simp
  · rw [← h2]; ext; simp
  · rw [← h3]; ext; simp
  · rw [← hu (t'.comp e.toMonoidHom) ⟨k0.comp_continuous he, k1, k2, k3⟩]
    ext; simp

theorem kill [IsTopologicalGroup G] {P : Type} [Group P] {t : G →* P} (ht : IsLocallyConstant t) {γ x : G} (h : t γ = 1)
    (hx : x ∈ (Subgroup.zpowers γ).topologicalClosure) : t x = 1 :=
  Subgroup.topologicalClosure_minimal (t := t.ker) _ ((Subgroup.zpowers_le).2 h) (ht.isClosed_fiber 1) hx

theorem eq_top [Pf G] (h : IsType a b c) (I : Subgroup G) (hI : IsClosed (I : Set G)) (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hc : ∀ j, c j ∈ I) : I = ⊤ := by
  refine eq_top_iff.2 fun x _ => by_contra fun hx => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := G)
    (U := (fun y => x * y) ⁻¹' (I : Set G)ᶜ) (hI.isOpen_compl.preimage (by fun_prop)) (by simpa using hx)
  have : Finite (G ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  let t := QuotientGroup.mk' N.toSubgroup
  have ht : IsLocallyConstant t := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have hr : rel (t ∘ a) (t ∘ b) (t ∘ c) = 1 := by rw [← map_rel, h.1, map_one]
  obtain ⟨t', ⟨h0, h1, h2, h3⟩, -⟩ := h.2 (I.map t) (fun i => ⟨t (a i), _, ha i, rfl⟩) (fun i => ⟨t (b i), _, hb i, rfl⟩)
    (fun i => ⟨t (c i), _, hc i, rfl⟩) ((I.map t).subtype_injective (by rw [map_rel, map_one]; exact hr))
  have e : (I.map t).subtype.comp t' = t := (h.2 _ _ _ _ hr).unique
    ⟨h0.comp (I.map t).subtype, congrArg ((I.map t).subtype ∘ ·) h1, congrArg ((I.map t).subtype ∘ ·) h2, congrArg ((I.map t).subtype ∘ ·) h3⟩
    ⟨ht, rfl, rfl, rfl⟩
  obtain ⟨y, hy, hxy⟩ := (t' x).2
  have : t x = t y := (DFunLike.congr_fun e x).symm.trans hxy.symm
  have := hN (QuotientGroup.eq.1 this)
  simp only [Set.mem_preimage, mul_inv_cancel_left] at this
  exact this hy

theorem eq_one [Pf G] {γ δ : G} (hδ : δ ∈ (Subgroup.zpowers γ).topologicalClosure)
    (h : ∀ (n : ℕ) [NeZero n], ∃ χ : G →* Multiplicative (ZMod n), IsLocallyConstant χ ∧ χ γ = .ofAdd 1 ∧ χ δ = 1) : δ = 1 := by
  by_contra hne
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := G)
    (U := {δ}ᶜ) isOpen_compl_singleton (by simpa using Ne.symm hne)
  have : Finite (G ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have : NeZero N.toSubgroup.index := ⟨Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨χ, h0, h1, h2⟩ := h N.toSubgroup.index
  have ho : IsOpen ((fun y => y⁻¹ * δ) ⁻¹' (N : Set G) ∩ {y | χ y = 1}) :=
    (N.isOpen.preimage (by fun_prop)).inter (h0.isOpen_fiber 1)
  obtain ⟨_, ⟨hy, hy'⟩, m, rfl⟩ := mem_closure_iff.1 hδ _ ho ⟨by simp, h2⟩
  have hm : (m : ZMod N.toSubgroup.index) = 0 := by
    have : χ (γ ^ m) = 1 := hy'
    rw [map_zpow, h1, ← ofAdd_zsmul] at this
    simpa using this
  obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hm
  have h3 : γ ^ ((N.toSubgroup.index : ℤ) * q) ∈ N.toSubgroup := by
    rw [zpow_mul, zpow_natCast]; exact zpow_mem (N.toSubgroup.pow_index_mem γ) q
  have h4 := N.toSubgroup.mul_mem h3 hy
  rw [mul_inv_cancel_left] at h4
  exact hN h4 rfl

theorem exists_char (h : IsType a b c) {A : Type} [CommGroup A] [Finite A] (u : A) {j₁ j₂ j₃ : Fin r} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃)
    (h23 : j₂ ≠ j₃) : ∃ χ : G →* A, IsLocallyConstant χ ∧ χ (c j₁) = u ∧ χ (c j₂) = 1 := by
  obtain ⟨χ, ⟨h0, -, -, h3⟩, -⟩ := h.2 A 1 1 (Pi.mulSingle j₁ u * Pi.mulSingle j₃ u⁻¹) (by simp [rel_comm, Finset.prod_mul_distrib])
  refine ⟨χ, h0, ?_, ?_⟩
  · simpa [h13] using congrFun h3 j₁
  · simpa [h12.symm, h23] using congrFun h3 j₂

theorem exists_char' (h : IsType a b c) {A : Type} [CommGroup A] [Finite A] (u : A) :
    ∃ χ : G →* A, IsLocallyConstant χ ∧ (∀ i, χ (a i) = u) ∧ ∀ j, χ (c j) = 1 := by
  obtain ⟨χ, ⟨h0, h1, -, h3⟩, -⟩ := h.2 A (fun _ => u) 1 1 (by simp [rel_comm])
  exact ⟨χ, h0, congrFun h1, congrFun h3⟩

theorem mem_closure_map [IsTopologicalGroup G] [IsTopologicalGroup H] (f : G →* H) (hf : Continuous f) {γ x : G}
    (hx : x ∈ (Subgroup.zpowers γ).topologicalClosure) : f x ∈ (Subgroup.zpowers (f γ)).topologicalClosure :=
  map_mem_closure hf hx (by rintro _ ⟨m, rfl⟩; exact ⟨m, by simp⟩)

theorem mem_closure_equiv [IsTopologicalGroup G] [IsTopologicalGroup H] (e : G ≃* H) (he : Continuous e) (he' : Continuous e.symm)
    {γ x : G} : e x ∈ (Subgroup.zpowers (e γ)).topologicalClosure ↔ x ∈ (Subgroup.zpowers γ).topologicalClosure :=
  ⟨fun h => by simpa using mem_closure_map e.symm.toMonoidHom he' h, mem_closure_map e.toMonoidHom he⟩
end groups

section galois
variable {F L L' : Type} [Field F] [Field L] [Field L'] [Algebra F L] [Algebra F L']

instance pf [IsGalois F L] : Pf (L ≃ₐ[F] L) := {}

theorem continuous_gal {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →* (L ≃ₐ[F] L))
    (h : ∀ x, ∀ᶠ y in 𝓝 (1 : H), φ y x = x) : Continuous φ := by
  refine continuous_of_continuousAt_one φ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, _, hE⟩ := hs
  let B := Module.finBasis F E
  refine Filter.mem_map.2 (Filter.mem_of_superset (eventually_all.2 fun i => h (B i)) fun y hy => hE ?_)
  have : (φ y).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := B.ext hy
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => DFunLike.congr_fun this ⟨x, hx⟩

theorem eventually_fix [Algebra.IsIntegral F L] (x : L) : ∀ᶠ σ in 𝓝 (1 : L ≃ₐ[F] L), σ x = x :=
  (stabilizer_isOpen_of_isIntegral x).mem_nhds (Subgroup.one_mem _)

theorem continuous_autCongr [Algebra.IsIntegral F L] (e : L ≃ₐ[F] L') : Continuous e.autCongr :=
  continuous_gal e.autCongr.toMonoidHom fun x => (eventually_fix (e.symm x)).mono fun σ hσ => by simp [hσ]
end galois

end SectionsAndComplements.FunctionField₂.SurfaceGroups₃
