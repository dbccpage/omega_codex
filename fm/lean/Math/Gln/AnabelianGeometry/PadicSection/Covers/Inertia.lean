import Gln.AnabelianGeometry.PadicSection.Covers.Statements
import Gln.AnabelianGeometry.PadicSection.Covers.Basic
import Gln.AnabelianGeometry.PadicSection.Covers.PointReduction
import Gln.AnabelianGeometry.PadicSection.Basic.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part02

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ IsLocalRing Forms Curve ProPGrothendieck.CurveTowers.G
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {B Y : X.Cover} {v z : ValuationSubring X.Ω}
  {f : X.Ω} {δ : X.Galois} {g : ℕ} {Q : Type} [Group Q] {ρ : geometricGroup X B →* Q}

namespace Inertia

theorem exists_eq_act {κ R : Type} [Field κ] [Field R] [Algebra κ R] [Finite Q] (act : Q →* R ≃ₐ[κ] R)
    (e : R →+* R) (h : ∀ a, (∀ q, act q a = a) → e a = a) : ∃ q, ∀ a, act q a = e a := by
  have : Finite act.range := .of_surjective _ act.rangeRestrict_surjective
  obtain ⟨⟨_, q, rfl⟩, hq⟩ := (FixedPoints.toAlgHom_bijective act.range R).2
    { e with commutes' := fun a => h a fun q => a.2 ⟨_, q, rfl⟩ }
  exact ⟨q, AlgHom.congr_fun hq⟩

theorem exists_generators {κ R : Type} [Field κ] [Field R] [Algebra κ R] (h : IsCurve κ R) :
    ∃ T : Set R, T.Finite ∧ ∀ e : R →+* R, (∀ c, e (algebraMap κ R c) = algebraMap κ R c) →
      (∀ a ∈ T, e a = a) → ∀ a, e a = a := by
  obtain ⟨t, -, _⟩ := h.finite
  have : Algebra.EssFiniteType κ κ⟮t⟯ :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (Set.toFinite _))
  have := Algebra.EssFiniteType.comp κ κ⟮t⟯ R
  obtain ⟨T, hT⟩ := IntermediateField.fg_top κ R
  refine ⟨T, T.finite_toSet, fun e hκ he a => ?_⟩
  exact IntermediateField.adjoin_le_subfield κ (T : Set R) (K := e.eqLocusField (.id R))
    (Set.range_subset_iff.2 hκ) he (hT.ge (IntermediateField.mem_top (x := a)))

theorem apply_mem_iff (hY : IsGoodAt X Y v g) (δ : X.Galois) (hf : f ∈ Y ⊔ X.geometric) :
    δ f ∈ v ↔ f ∈ v :=
  ValuationSubring.mem_inv_pointwise_smul_iff.symm.trans (hY.unique δ⁻¹ f hf)

theorem apply_mem_nonunits_iff (hY : IsGoodAt X Y v g) (δ : X.Galois) (hf : f ∈ Y ⊔ X.geometric) :
    δ f ∈ v.nonunits ↔ f ∈ v.nonunits := by
  rw [v.mem_nonunits_iff_or, v.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀,
    apply_mem_iff hY δ (inv_mem hf)]

theorem exists_reduction (hY : IsGoodAt X Y v g) (hδ : ∀ f ∈ Y ⊔ X.geometric, δ f ∈ Y ⊔ X.geometric) :
    ∃ e : SpecialFibre X Y v →+* SpecialFibre X Y v, ∀ f ∈ Y ⊔ X.geometric, f ∈ v →
      ∀ h ∈ Y ⊔ X.geometric, h ∈ v → (e (reduce X Y v f) = reduce X Y v h ↔ δ f - h ∈ v.nonunits) := by
  let φ : integers X Y v →+* SpecialFibre X Y v := (residue _).comp
    (((δ : X.Ω →+* X.Ω).restrict (Y ⊔ X.geometric) (Y ⊔ X.geometric) hδ).restrict
      (integers X Y v) (integers X Y v) fun f => (apply_mem_iff hY δ f.2).2)
  have hφ (f : integers X Y v) : φ f = reduce X Y v (δ f.1.1) := (reduce_coe _).symm
  refine ⟨Ideal.Quotient.lift _ φ fun f hf => ?_, fun f hf hfv h hh hhv => ?_⟩
  · rwa [hφ, reduce_eq_zero_iff (hδ _ f.1.2) ((apply_mem_iff hY δ f.1.2).2 f.2),
      apply_mem_nonunits_iff hY δ f.1.2, ← reduce_eq_zero_iff f.1.2 f.2, reduce_coe,
      residue_eq_zero_iff]
  · rw [← reduce_eq_iff (hδ f hf) ((apply_mem_iff hY δ hf).2 hfv) hh hhv, reduce_eq hf hfv,
      ← hφ ⟨⟨f, hf⟩, hfv⟩]
    rfl

theorem isUnramified_conjugates (hB : IsGoodAt X B v g) (h : IsUnramified v ρ) :
    IsUnramified v (MonoidHom.pi fun δ : B.fixingSubgroup => ρ.comp (conj δ).toMonoidHom) := by
  obtain ⟨Z, hZ, hk⟩ := h.etale
  obtain ⟨N, hle, hN, _⟩ := hZ.exists_isGalois
  refine ⟨⟨N, hN, fun σ hσ => funext fun δ => hk (conj δ σ) ?_⟩, fun σ hσ => funext fun δ => ?_⟩
  · rw [coe_conj]
    exact le_iff_fixingSubgroup_le.1 hle ((normal_fixingSubgroup N).conj_mem _ hσ δ.1)
  obtain ⟨τ, hτ, e⟩ := mem_fibre_iff_smul.1 (mem_fibre_comm.1 (hB.unique δ.1))
  lift τ to geometricGroup X B using hτ
  have key : ρ (τ * conj δ σ * τ⁻¹) = 1 := h.inertia _ <| by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, coe_conj, ← e]
    exact inertial_conj (inertial_conj hσ δ.1) τ.1
  rw [map_mul, map_mul, map_inv, conj_eq_one_iff] at key
  exact key

theorem apply_mem_of_stable (cover : IsCoverOf ρ Y) (stable : ∀ δ σ, ρ σ = 1 → ρ (conj δ σ) = 1)
    (δ : B.fixingSubgroup) (f : X.Ω) (hf : f ∈ Y ⊔ X.geometric) : δ.1 f ∈ Y ⊔ X.geometric := by
  refine cover.mem_sup_iff.2 fun σ hσ => ?_
  have := cover.mem_sup_iff.1 hf _ (stable δ⁻¹ σ hσ)
  rwa [coe_conj, Subgroup.coe_inv, inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
    AlgEquiv.symm_apply_eq] at this

theorem finite_of_isCoverOf (cover : IsCoverOf ρ Y) (onto : Function.Surjective ρ) : Finite Q := by
  have := cover.isEtale.finite
  refine Nat.finite_of_card_ne_zero fun h => ?_
  rw [← cover.relIndex_eq onto] at h
  exact Module.finrank_pos.ne'
    (Y.finrank_eq_fixingSubgroup_index.trans (Subgroup.index_eq_zero_of_relIndex_eq_zero h))

theorem exists_deck (deck : DeckActionStep) (hs : IsSmoothAt X v B) (hY : IsGoodAt X Y v g)
    (hρ : IsUnramified v ρ) (onto : Function.Surjective ρ) (cover : IsCoverOf ρ Y)
    (hδ : ∀ f ∈ Y ⊔ X.geometric, δ f ∈ Y ⊔ X.geometric)
    (hδB : ∀ f ∈ B ⊔ X.geometric, f ∈ v → δ f - f ∈ v.nonunits) :
    ∃ τ : geometricGroup X B, ∀ f ∈ Y ⊔ X.geometric, f ∈ v → δ f - τ.1 f ∈ v.nonunits := by
  obtain ⟨-, act, -, hact, fixed⟩ := deck p X v B Y Q ρ hs hρ cover onto
  obtain ⟨e, he⟩ := exists_reduction hY hδ
  have := finite_of_isCoverOf cover onto
  obtain ⟨q, hq⟩ := exists_eq_act act e fun a ha => by
    obtain ⟨f, hf, hv, rfl⟩ := fixed a ha
    have hfY : f ∈ Y ⊔ X.geometric := sup_le_sup_right cover.le _ hf
    exact (he f hfY hv f hfY hv).2 (hδB f hf hv)
  obtain ⟨τ, rfl⟩ := onto q
  exact ⟨τ, fun f hf hv => (he f hf hv _ (cover.apply_mem τ hf) ((apply_mem_iff hY _ hf).2 hv)).1
    ((hq _).symm.trans (hact τ f))⟩

variable [Algebra (PadicAlgCl p) X.Ω] (Φ : Frame X v)

theorem exists_isEtale (special : SpecialFibreStep) (hs : Φ.IsSmooth B) (hB : IsGoodAt X B v g) :
    ∃ Z, X.IsEtale Z ∧ Φ.x ∈ Z ∧ ∀ δ ∈ B.fixingSubgroup, δ ∈ Z.fixingSubgroup →
      (∀ a ∈ v, IsAlgebraic X.k a → δ a - a ∈ v.nonunits) →
      ∀ f ∈ B ⊔ X.geometric, f ∈ v → δ f - f ∈ v.nonunits := by
  obtain ⟨curve, r, d, hr, hd⟩ := special p X v Φ B hs
  obtain ⟨T, hT, generate⟩ := exists_generators curve
  choose s hsB hsv hs' using reduce_surjective (X := X) (Y := B) (v := v)
  refine ⟨.adjoin X.F (insert Φ.x (s '' T)), isEtale_adjoin ((hT.image s).insert _) ?_,
    IntermediateField.subset_adjoin _ _ (.inl rfl), fun δ hδ hZ inertial f hf hv => ?_⟩
  · exact Set.insert_subset (X.geometric_le_universalCover Φ.x_mem) (Set.image_subset_iff.2
      fun a _ => sup_le hs.isEtale.le X.geometric_le_universalCover (hsB a))
  obtain ⟨e, he⟩ := exists_reduction hB fun f => apply_mem_sup hδ
  refine (he f hf hv f hf hv).1 (generate e (fun c => ?_) (fun a ha => ?_) _)
  · obtain ⟨c, hc, rfl⟩ := hr.2 c
    have hcB : algebraMap _ X.Ω c ∈ B ⊔ X.geometric := (Φ.field B).algebraMap_mem c
    have hcv := (Φ.mem_iff _).2 ((Φ.abs_algebraMap c).trans_le hc)
    rw [← hd.2.1 c hc, he _ hcB hcv _ hcB hcv]
    exact inertial _ hcv ((Φ.isAlgebraic_iff _).2 ⟨c, rfl⟩)
  · rw [← hs' a, he _ (hsB a) (hsv a) _ (hsB a) (hsv a),
      mem_fixingSubgroup_adjoin.1 hZ _ (.inr ⟨a, ha, rfl⟩), sub_self]
    exact zero_mem _

theorem exists_point (generic : GenericFibreStep) (hs : Φ.IsSmooth Y) (hY : IsGoodAt X Y v g)
    (hz : IsPlace X.k z) : ∃ W, IsSpecialFibrePoint₂ p Φ.abs W ∧ ∀ δ : X.Galois, δ • z = z → δ Φ.x = Φ.x →
      (∀ f ∈ Y ⊔ X.geometric, δ f ∈ Y ⊔ X.geometric) → ∀ f ∈ Y ⊔ X.geometric, f ∈ W → δ f ∈ W := by
  obtain ⟨galois, g, -, -, genus, -⟩ := generic p X v Φ Y hs.isEtale
  have place : ProPGrothendieck.IsPlaceTrivialOnConstants (PadicAlgCl p) z := ⟨hz.ne, fun a ha => hz.mem_of_isAlgebraic
    ((Φ.isAlgebraic_iff a).2 (minpoly.mem_range_of_degree_eq_one _ _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible ha.isIntegral))))⟩
  obtain ⟨W, hW, hzW⟩ := (ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar.d0_holds p X.Ω Φ.abs Φ.D (Φ.field Y) Φ.ne_two
    Φ.isNonarchimedean Φ.abs_algebraMap g Φ.x genus galois Φ.D_x hs.good).1 z place
  refine ⟨W, hW, fun δ hδz hδx hδ f => PointReduction.apply_mem (δ := (δ : X.Ω →+* X.Ω))
    (L := Φ.field Y) (fun c => ?_) hδ Φ.abs_algebraMap hs.good hW hzW hδx (fun a ha => ?_)
    fun a => (valuation_apply_of_smul_eq hδz a).trans_lt⟩
  · obtain ⟨c', e⟩ := (Φ.isAlgebraic_iff _).1
      ((isAlgebraic_apply_iff δ).2 ((Φ.isAlgebraic_iff _).2 ⟨c, rfl⟩))
    have hc : algebraMap _ X.Ω c ∈ Y ⊔ X.geometric := (Φ.field Y).algebraMap_mem c
    refine ⟨c', e.symm, ?_⟩
    simp only [← Φ.abs_algebraMap, ← Φ.mem_iff, ← Φ.mem_nonunits_iff, e]
    exact ⟨(apply_mem_iff hY δ hc).2, (apply_mem_nonunits_iff hY δ hc).1⟩
  · simp only [← Φ.mem_nonunits_iff]
    exact (apply_mem_nonunits_iff hY δ ha).2

theorem eq_one_of_fixed_point (free : ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar.MapsFixNoPoint Φ.abs (Φ.field B) (Φ.field Y))
    (hY : IsGoodAt X Y v g) (cover : IsCoverOf ρ Y) {W : ValuationSubring X.Ω} (hW : IsSpecialFibrePoint₂ p Φ.abs W)
    (hδW : ∀ f ∈ Y ⊔ X.geometric, δ f ∈ W ↔ f ∈ W) (τ : geometricGroup X B)
    (hτ : ∀ f ∈ Y ⊔ X.geometric, f ∈ v → δ f - τ.1 f ∈ v.nonunits) : ρ τ = 1 := by
  have near (f) (hf : f ∈ Y ⊔ X.geometric) (ε : X.Galois) (h : ε f ∈ W) : δ f - τ.1 f ∈ W :=
    hW.2.1 _ (Φ.mem_nonunits_iff.1
      (hτ f hf ((apply_mem_iff hY ε hf).1 ((Φ.mem_iff _).2 (hW.1 _ h)))))
  obtain ⟨σ, hσ⟩ : ∃ σ : X.Ω ≃ₐ[Φ.field B] X.Ω, ∀ f, σ f = τ.1 f :=
    ⟨{ τ.1.toRingEquiv with commutes' := fun a => τ.2 ⟨a.1, (Φ.mem_field B).1 a.2⟩ }, fun _ => rfl⟩
  have key := (free.2 σ).2 W hW
  simp only [hσ, Φ.mem_field] at key
  rw [← cover.mem_geometricGroup_iff, IntermediateField.mem_fixingSubgroup_iff]
  exact key fun f hf => Iff.trans ⟨fun h => by simpa using add_mem (near f hf _ h) h,
    fun h => by simpa using sub_mem h (near f hf _ h)⟩ (hδW f hf)

theorem acts_trivially (generic : GenericFibreStep) (good : GoodAtStep) (smooth : SmoothCoverStep)
    (deck : DeckActionStep) (hs : Φ.IsSmooth B) (hρ : IsUnramified v ρ) (onto : Function.Surjective ρ)
    (cover : IsCoverOf ρ Y) (stable : ∀ δ σ, ρ σ = 1 → ρ (conj δ σ) = 1) (hz : IsPlace X.k z)
    (δ : B.fixingSubgroup) (hδz : δ.1 • z = z) (hδx : δ.1 Φ.x = Φ.x)
    (hδB : ∀ f ∈ B ⊔ X.geometric, f ∈ v → δ.1 f - f ∈ v.nonunits) :
    (∀ σ, ρ (conj δ σ) = ρ σ) ∧ ∀ f ∈ Y ⊔ X.geometric, f ∈ v → δ.1 f - f ∈ v.nonunits := by
  obtain ⟨hsY, free⟩ := smooth p X v Φ B Y Q ρ hs hρ cover
  obtain ⟨-, -, g, -, hY⟩ := good p X v Y ⟨_, Φ, hsY⟩
  obtain ⟨W, hW, fixW⟩ := exists_point Φ generic hsY hY hz
  have hδ := apply_mem_of_stable cover stable δ
  have hδ' := apply_mem_of_stable cover stable δ⁻¹
  rw [Subgroup.coe_inv] at hδ'
  have cancel (ε : X.Galois) (f : X.Ω) : ε⁻¹ (ε f) = f := ε.symm_apply_apply f
  have hδW (f) (hf : f ∈ Y ⊔ X.geometric) : δ.1 f ∈ W ↔ f ∈ W := by
    refine ⟨fun h => ?_, fixW δ.1 hδz hδx hδ f hf⟩
    rw [← cancel δ.1 f]
    exact fixW δ.1⁻¹ (inv_smul_eq_iff.2 hδz.symm) (by simpa only [hδx] using cancel δ.1 Φ.x) hδ' _
      (hδ f hf) h
  obtain ⟨τ, hτ⟩ := exists_deck deck ⟨_, Φ, hs⟩ hY hρ onto cover hδ hδB
  have near (f) (hf : f ∈ Y ⊔ X.geometric) (hv : f ∈ v) : δ.1 f - f ∈ v.nonunits := by
    have := hτ f hf hv
    rwa [cover.mem_sup_iff.1 hf τ (eq_one_of_fixed_point Φ free hY cover hW hδW τ hτ)] at this
  refine ⟨fun σ => ?_, near⟩
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  refine eq_one_of_fixed_point Φ free hY cover hW hδW _ fun f hf hv => ?_
  have h₁ := cover.apply_mem σ⁻¹ hf
  rw [Subgroup.coe_inv] at h₁
  have h₂ := hδ' _ h₁
  have h₃ := sub_mem (hδ _ h₂) h₂
  have := (apply_mem_nonunits_iff hY (δ.1 * σ.1) h₃).2
    (near _ h₂ ((apply_mem_iff hY _ h₁).2 ((apply_mem_iff hY _ hf).2 hv)))
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, coe_conj, map_sub, AlgEquiv.mul_apply,
    AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] using this

end Inertia

theorem inertiaStep_of (generic : GenericFibreStep) (special : SpecialFibreStep) (good : GoodAtStep)
    (smooth : SmoothCoverStep) (deck : DeckActionStep) : InertiaStep := by
  intro p _ X v z B hs hz
  obtain ⟨-, -, g, -, hB⟩ := good p X v B hs
  obtain ⟨_, Φ, hs⟩ := hs
  obtain ⟨Z, hZ, hx, base⟩ := Inertia.exists_isEtale Φ special hs hB
  refine ⟨Z, hZ, fun Q _ ρ δ hρ hδZ hδz inertial => ?_⟩
  let ρ' := MonoidHom.pi fun δ : B.fixingSubgroup => ρ.comp (conj δ).toMonoidHom
  have eq_iff (σ τ) : ρ'.rangeRestrict σ = ρ'.rangeRestrict τ ↔ ∀ δ, ρ (conj δ σ) = ρ (conj δ τ) :=
    Subtype.ext_iff.trans funext_iff
  have ker (σ) : ρ'.rangeRestrict σ = 1 ↔ ∀ δ, ρ (conj δ σ) = 1 := Subtype.ext_iff.trans funext_iff
  have hρ' : IsUnramified v ρ'.rangeRestrict :=
    (Inertia.isUnramified_conjugates hB hρ).mono fun σ h => Subtype.ext h
  obtain ⟨Y, cover⟩ := hρ'.exists_isCoverOf hs.isEtale
  obtain ⟨group, fibre⟩ := Inertia.acts_trivially Φ generic good smooth deck hs hρ'
    ρ'.rangeRestrict_surjective cover
    (fun δ σ h => (ker _).2 fun ε => by simpa using (ker σ).1 h (ε * δ)) hz δ hδz (hδZ ⟨_, hx⟩)
    (base δ.1 δ.2 hδZ inertial)
  exact ⟨fun σ => by simpa using (eq_iff _ _).1 (group σ) 1, fun f hv hf =>
    fibre f (cover.mem_sup_iff.2 fun σ h => hf σ (by simpa using (ker σ).1 h 1)) hv⟩

end MainClauses.AnabelianReciprocity.PadicSection.Covers
