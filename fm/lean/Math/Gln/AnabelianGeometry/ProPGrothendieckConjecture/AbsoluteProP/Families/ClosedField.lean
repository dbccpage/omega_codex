import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup

section
variable {E G : Type} [Group E] [TopologicalSpace E] [Pf E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

omit [IsTopologicalGroup G] in
theorem isClosed_map_of_isOpen_subgroup (r : E →* G) (hr : Continuous r) {U : Subgroup E} (hU : IsOpen (U : Set E)) : IsClosed (U.map r : Set G) :=
  ((U.isClosed_of_isOpen hU).isCompact.image hr).isClosed

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
theorem mem_map_of_forall_open_mem_map (r : E →* G) {H : Subgroup E} (hH : IsClosed (H : Set E)) (hk : r.ker ≤ H) (g : G)
    (h : ∀ U : Subgroup E, IsOpen (U : Set E) → H ≤ U → g ∈ U.map r) : g ∈ H.map r := by
  obtain ⟨x, -, rfl⟩ := h ⊤ isOpen_univ le_top
  refine ⟨x, (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨H, hH⟩).ge (mem_sInf.mpr fun U hU => ?_), rfl⟩
  have := h U hU.1 hU.2
  rwa [← mem_comap, comap_map_eq_self (hk.trans hU.2)] at this

theorem exists_open_subgroup_map_not_conj [CompactSpace G] (r r' : E →* G) (hr : Continuous r) (hr' : Continuous r') {H : Subgroup E} (hH : IsClosed (H : Set E))
    (hk : r.ker ≤ H) (hk' : r'.ker ≤ H) (h : ∀ σ, H.map r ≠ (H.map r').map (MulAut.conj σ).toMonoidHom) :
    ∃ U : Subgroup E, IsOpen (U : Set E) ∧ H ≤ U ∧ ∀ σ : G, (∀ a ∈ U.map r, σ⁻¹ * a * σ ∈ U.map r') → ¬ ∀ a ∈ U.map r', σ * a * σ⁻¹ ∈ U.map r := by
  by_contra! c
  let t : {U : Subgroup E // IsOpen (U : Set E) ∧ H ≤ U} → Set G := fun U =>
    (⋂ a ∈ H.map r, {σ | σ⁻¹ * a * σ ∈ U.1.map r'}) ∩ ⋂ a ∈ H.map r', {σ | σ * a * σ⁻¹ ∈ U.1.map r}
  have tc : ∀ U, IsClosed (t U) := fun U =>
    (isClosed_biInter fun a _ => (isClosed_map_of_isOpen_subgroup r' hr' U.2.1).preimage (f := fun σ : G => σ⁻¹ * a * σ) (by fun_prop)).inter
      (isClosed_biInter fun a _ => (isClosed_map_of_isOpen_subgroup r hr U.2.1).preimage (f := fun σ : G => σ * a * σ⁻¹) (by fun_prop))
  have tm : ∀ U V, U.1 ≤ V.1 → t U ⊆ t V := fun U V e σ hσ => by
    simp only [t, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hσ ⊢
    exact ⟨fun a ha => map_mono e (hσ.1 a ha), fun a ha => map_mono e (hσ.2 a ha)⟩
  have : Nonempty {U : Subgroup E // IsOpen (U : Set E) ∧ H ≤ U} := ⟨⟨⊤, isOpen_univ, le_top⟩⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun U V => ⟨⟨U.1 ⊓ V.1, U.2.1.inter V.2.1, le_inf U.2.2 V.2.2⟩, tm _ _ inf_le_left, tm _ _ inf_le_right⟩)
    (fun U => by
      obtain ⟨σ, a, b⟩ := c U.1 U.2.1 U.2.2
      refine ⟨σ, ?_⟩
      simp only [t, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun x hx => a x (map_mono U.2.2 hx), fun x hx => b x (map_mono U.2.2 hx)⟩)
    (fun U => (tc U).isCompact) tc
  simp only [t, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hσ
  refine h σ (le_antisymm (fun a ha => ⟨σ⁻¹ * a * σ, mem_map_of_forall_open_mem_map r' hH hk' _ fun U x y => (hσ ⟨U, x, y⟩).1 a ha, by simp [mul_assoc]⟩) ?_)
  rintro _ ⟨a, ha, rfl⟩
  exact mem_map_of_forall_open_mem_map r hH hk _ fun U x y => (hσ ⟨U, x, y⟩).2 a ha

omit [Pf E] in
theorem nonempty_continuousMulEquiv_map_map (z z' : E ≃ₜ* E) (U : Subgroup E) : Nonempty (U.map (z : E →* E) ≃ₜ* U.map (z' : E →* E)) :=
  ⟨{ toFun := fun x => ⟨z' (z.symm x), by obtain ⟨_, y, hy, rfl⟩ := x; exact ⟨y, hy, by simp⟩⟩
     invFun := fun x => ⟨z (z'.symm x), by obtain ⟨_, y, hy, rfl⟩ := x; exact ⟨y, hy, by simp⟩⟩
     left_inv := fun x => by simp
     right_inv := fun x => by simp
     map_mul' := fun x y => by simp
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop }⟩
end

section
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (ι : Qb p →+* Ω)

theorem exists_galois_extending_ringHom (hR : RingHomPreservesConstants) (hι : ∀ x, IsAlgebraic K x → x ∈ Set.range ι) (F₁ F₂ : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] F₁]
    [FiniteDimensional ℚ_[p] F₂] (M : IntermediateField K Ω) (hM : M.FG) (h : ∀ w, ι w ∈ M → w ∈ F₂) (θ : F₁ →+* M) :
    ∃ σ : G0 p, ∀ w : F₁, σ w ∈ F₂ ∧ ι (σ w) = θ w := by
  have h1 : ∀ w : F₁, ∃ u : F₂, ι u = θ w := fun w => by
    obtain ⟨u, hu⟩ := hι (θ w) (((hR p F₁).1 K M θ w
      (IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hM))).algHom M.val)
    exact ⟨⟨u, h u (hu ▸ (θ w).2)⟩, hu⟩
  choose u hu using h1
  have hi : ∀ a b : F₂, ι a = ι b → a = b := fun a b e => Subtype.ext (ι.injective e)
  let ψ : F₁ →+* F₂ :=
    { toFun := u
      map_one' := hi _ _ (by simp [hu])
      map_mul' := fun a b => hi _ _ (by simp [hu])
      map_zero' := hi _ _ (by simp [hu])
      map_add' := fun a b => hi _ _ (by simp [hu]) }
  let χ : F₁ →ₐ[ℚ_[p]] F₂ := ⟨ψ, (hR p F₁).2 F₂ ψ⟩
  refine ⟨AlgEquiv.ofBijective (χ.liftNormal (Qb p)) (AlgHom.normal_bijective _ _ _ _), fun w => ?_⟩
  have e : χ.liftNormal (Qb p) w = u w := χ.liftNormal_commutes (Qb p) w
  simp [e, hu]

theorem isEmpty_ringEquiv_of_not_conj (hR : RingHomPreservesConstants) (hι : ∀ x, IsAlgebraic K x → x ∈ Set.range ι) (F₁ F₂ : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] F₁]
    [FiniteDimensional ℚ_[p] F₂] (M₁ M₂ : IntermediateField K Ω) (g₁ : M₁.FG) (g₂ : M₂.FG) (h₁ : ∀ w, ι w ∈ M₁ ↔ w ∈ F₁) (h₂ : ∀ w, ι w ∈ M₂ ↔ w ∈ F₂)
    (h : ∀ σ : G0 p, (∀ a ∈ F₂.fixingSubgroup, σ⁻¹ * a * σ ∈ F₁.fixingSubgroup) → ¬ ∀ a ∈ F₁.fixingSubgroup, σ * a * σ⁻¹ ∈ F₂.fixingSubgroup) :
    IsEmpty (M₁ ≃+* M₂) := by
  refine ⟨fun θ => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_galois_extending_ringHom ι hR hι F₁ F₂ M₂ g₂ (fun w => (h₂ w).mp)
    (θ.toRingHom.comp ((ι.comp F₁.val.toRingHom).codRestrict M₁ fun w => (h₁ w).mpr w.2))
  obtain ⟨τ, hτ⟩ := exists_galois_extending_ringHom ι hR hι F₂ F₁ M₁ g₁ (fun w => (h₁ w).mp)
    (θ.symm.toRingHom.comp ((ι.comp F₂.val.toRingHom).codRestrict M₂ fun w => (h₂ w).mpr w.2))
  have k : ∀ w ∈ F₂, σ⁻¹ w ∈ F₁ := fun w hw => by
    have a := hτ ⟨w, hw⟩
    have b := (hσ ⟨_, a.1⟩).2
    have c : (⟨ι (τ w), (h₁ _).mpr a.1⟩ : M₁) = θ.symm ⟨ι w, (h₂ _).mpr hw⟩ := Subtype.ext a.2
    have d : ι (σ (τ w)) = θ ⟨ι (τ w), (h₁ _).mpr a.1⟩ := b
    rw [c, θ.apply_symm_apply] at d
    have e : σ (τ w) = w := ι.injective d
    have : σ⁻¹ w = τ w := σ.symm_apply_eq.mpr e.symm
    exact this ▸ a.1
  refine h σ (fun a ha => ?_) fun a ha => ?_ <;> rw [IntermediateField.mem_fixingSubgroup_iff] at ha ⊢ <;> intro x hx
  · simp [ha _ (hσ ⟨x, hx⟩).1]
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ha _ (k x hx)]
    simp
end

theorem exists_field_fixingSubgroup_eq_map {p : ℕ} [Fact p.Prime] {K Ω E : Type} [Field K] [Algebra ℚ_[p] K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
    [Group E] [TopologicalSpace E] [Pf E] (e : K →ₐ[ℚ_[p]] Qb p) (ι : Qb p →+* Ω) (j : (Ω ≃ₐ[L] Ω) →* E) (q : E →* G0 p)
    (ho : IsActionOnConstants e.toRingHom ι j q) (hj : Function.Surjective j) (hq : IsOpen (q.range : Set (G0 p))) (U : Subgroup E) (hU : IsOpen (U : Set E))
    (hk : q.ker ≤ U) : ∃ (F : IntermediateField ℚ_[p] (Qb p)) (K₁ : IntermediateField K Ω), FiniteDimensional ℚ_[p] F ∧ FiniteDimensional K K₁ ∧
      F.fixingSubgroup = U.map q ∧ (∀ w ∈ F, ι w ∈ K₁) ∧ (∀ w, ι w ∈ L ⊔ K₁ → w ∈ F) ∧ (fixingSubgroup (Ω ≃ₐ[L] Ω) (K₁ : Set Ω)).map j = U := by
  obtain ⟨hc, ha, he, hs, -, -⟩ := ho
  have c := isClosed_map_of_isOpen_subgroup q hc hU
  have f1 := U.quotient_finite_of_isOpen hU
  have f2 := q.range.quotient_finite_of_isOpen hq
  have : (U.map q).FiniteIndex := ⟨by
    rw [index_map, sup_eq_left.mpr hk]
    exact mul_ne_zero index_ne_zero_of_finite index_ne_zero_of_finite⟩
  have hF : (IntermediateField.fixedField (U.map q)).fixingSubgroup = U.map q := InfiniteGalois.fixingSubgroup_fixedField ⟨_, c⟩
  set F := IntermediateField.fixedField (U.map q) with dF
  have fd : FiniteDimensional ℚ_[p] F := (InfiniteGalois.isOpen_iff_finite F).mp (by
    rw [hF]; exact isOpen_of_isClosed_of_finiteIndex _ c)
  obtain ⟨T, hT⟩ : F.FG := IntermediateField.essFiniteType_iff.mp inferInstance
  have h1 : ∀ w ∈ F, ι w ∈ IntermediateField.adjoin K (ι '' T) := by
    have : F.toSubfield ≤ (IntermediateField.adjoin K (ι '' T)).toSubfield.comap ι := by
      rw [← hT, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨c, rfl⟩ | hw)
      · have : ι (algebraMap _ _ c) = algebraMap K Ω (algebraMap _ _ c) := by rw [← he]; simp
        show ι _ ∈ IntermediateField.adjoin K (ι '' T)
        rw [this]
        exact IntermediateField.algebraMap_mem _ _
      · exact IntermediateField.subset_adjoin K _ ⟨w, hw, rfl⟩
    exact fun w hw => this hw
  have h2 : ∀ s, j s ∈ U → ∀ x ∈ L ⊔ IntermediateField.adjoin K (ι '' T), s x = x := by
    have : L ⊔ IntermediateField.adjoin K (ι '' T) ≤ (IntermediateField.fixedField (U.comap j)).restrictScalars K := by
      refine sup_le (fun x hx => (IntermediateField.fixedField (U.comap j)).algebraMap_mem ⟨x, hx⟩) (IntermediateField.adjoin_le_iff.mpr ?_)
      rintro _ ⟨w, hw, rfl⟩
      refine (IntermediateField.mem_fixedField_iff _ _).mpr fun s h => ?_
      rw [← hs, (IntermediateField.mem_fixedField_iff _ _).mp (hT.le (IntermediateField.subset_adjoin _ _ hw)) _ ⟨_, h, rfl⟩]
    exact fun s h x hx => (IntermediateField.mem_fixedField_iff _ _).mp (this hx) s h
  refine ⟨F, _, fd, IntermediateField.finiteDimensional_adjoin ?_, hF, h1, fun w hw => ?_, le_antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact ((ha _).mp ⟨w, rfl⟩).isIntegral
  · refine (IntermediateField.mem_fixedField_iff _ _).mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨s, rfl⟩ := hj y
    exact ι.injective ((hs s w).trans (h2 s hy _ hw))
  · rintro _ ⟨s, h, rfl⟩
    rw [← comap_map_eq_self hk, mem_comap, ← hF, IntermediateField.mem_fixingSubgroup_iff]
    exact fun w hw => ι.injective ((hs s w).trans ((mem_fixingSubgroup_iff _).mp h _ (h1 w hw)))
  · obtain ⟨s, rfl⟩ := hj y
    exact ⟨s, (mem_fixingSubgroup_iff _).mpr fun x hx => h2 s hy x (le_sup_right (a := L) hx), rfl⟩

theorem groupDeterminesNeitherField_of_family : HyperbolicCurveGaloisComparison → GaloisGroupStatement → RingHomPreservesConstants → AutomorphismFamilyExists → GroupDeterminesNeitherField := by
  intro hB hG hR hZ p _ K Ω E _ _ _ _ _ _ L _ _ _ _ j hp hj
  let e : K →ₐ[ℚ_[p]] Qb p := IsAlgClosed.lift
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨_, _, ho, ι, q, hv⟩ := hB p K Ω E L j hp hj e
  have : Pf E := {}
  have hq : IsOpen (q.range : Set (G0 p)) := by rwa [hv.2.2.2.2.2]
  obtain ⟨Z, H, hc, hH, hk, hz, hw⟩ := hZ p E q hv.1 hq (by rw [hv.2.2.2.2.1]; exact hG p K Ω E L j hp ⟨e⟩ hj)
  obtain ⟨z, a, z', a', hn⟩ : Z.Nontrivial := by
    by_contra c
    exact hc (Set.not_nontrivial_iff.mp c).countable
  have k : ∀ z ∈ Z, (q.comp (z : E →* E)).ker ≤ H := fun z a y hy => by
    have b : z y ∈ q.ker := hy
    exact hk (z.injective (hz z a _ b) ▸ b)
  obtain ⟨U, hU, hHU, h⟩ := exists_open_subgroup_map_not_conj (q.comp (z : E →* E)) (q.comp (z' : E →* E)) (hv.1.comp z.continuous) (hv.1.comp z'.continuous) hH
    (k z a) (k z' a') (by simpa only [← map_map] using hw a a' hn)
  have f := fun z (a : z ∈ Z) => exists_field_fixingSubgroup_eq_map e ι j q hv hj.2.2.1 hq (U.map (z : E →* E)) (z.toHomeomorph.isOpenMap _ hU)
    fun y hy => ⟨y, hHU (hk hy), hz z a y hy⟩
  obtain ⟨F₂, K₂, _, _, b1, b2, b3, b4⟩ := f z a
  obtain ⟨F₁, K₁, _, _, c1, c2, c3, c4⟩ := f z' a'
  rw [← map_map, ← map_map, ← b1, ← c1] at h
  have g : ∀ M : IntermediateField K Ω, FiniteDimensional K M → M.FG := fun M _ => IntermediateField.essFiniteType_iff.mp inferInstance
  obtain ⟨C, hC, -⟩ := hj.1
  refine ⟨K₁, K₂, ‹_›, ‹_›, isEmpty_ringEquiv_of_not_conj ι hR (fun x => (hv.2.1 x).mpr) F₁ F₂ _ _ (g _ ‹_›) (g _ ‹_›)
    (fun w => ⟨fun x => c3 w (le_sup_right (a := L) x), c2 w⟩) (fun w => ⟨fun x => b3 w (le_sup_right (a := L) x), b2 w⟩) h,
    isEmpty_ringEquiv_of_not_conj ι hR (fun x => (hv.2.1 x).mpr) F₁ F₂ _ _ (IntermediateField.fg_sup hC.1 (g _ ‹_›)) (IntermediateField.fg_sup hC.1 (g _ ‹_›))
    (fun w => ⟨c3 w, fun x => le_sup_right (a := L) (c2 w x)⟩) (fun w => ⟨b3 w, fun x => le_sup_right (a := L) (b2 w x)⟩) h, ?_⟩
  rw [b4, c4]
  exact nonempty_continuousMulEquiv_map_map z' z U
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
