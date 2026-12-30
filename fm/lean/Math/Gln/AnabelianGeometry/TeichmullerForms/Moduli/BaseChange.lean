import Gln.AnabelianGeometry.TeichmullerForms.Moduli.ConstantExtension
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Generic
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.NodalFibre
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Traits

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Polynomial

theorem BaseChange.isSmooth_of_isLocalHom {A k G : Type} [CommRing A] [Algebra ℚ A] [Field k] [CharZero k] [Group G]
    [Fintype G] {g n : ℕ} {W : Cover G n A} (t : A →+* k) [IsLocalHom t] (h : (W.map t).IsSmooth g) : W.IsSmooth g := by
  obtain ⟨Δ₀, h₀, hs⟩ := h
  obtain ⟨Δ, hΔ⟩ := Cover.exists_isStable_of_isLocalHom t h₀
  obtain rfl := (hΔ.map t).toIsAdmissible.unique h₀.toIsAdmissible
  refine ⟨Δ, hΔ, (isUnit_resultant_iff_isCoprime hΔ.monic).1 (.of_map t _ ?_)⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := t) (p := Δ.derivative))
  rw [← resultant_map_map, hd, resultant_add_right_deg _ _ _ _ _ le_rfl, ← hΔ.monic.natDegree_map t,
    h₀.monic.coeff_natDegree, one_pow, one_mul, ← derivative_map]
  exact (isUnit_resultant_iff_isCoprime h₀.monic).2 hs

namespace GaloisCurve

variable {k K L A : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [IsAlgClosed K] [CharZero K]
  [Field L] [IsAlgClosed L] [CharZero L] [CommRing A] {g n n' : ℕ} {G : Type} [Group G]
  {C C₁ : GaloisCurve k g G} {C' : GaloisCurve K g G} {C'' : GaloisCurve L g G} {σ : k →+* K} {τ : K →+* L}

theorem mapsTo_equiv_iff (σ : k ≃+* K) : C.MapsTo (σ : k →+* K) C' ↔ ∃ ε : C.F ≃+* C'.F,
    (∀ c, ε (algebraMap k _ c) = algebraMap K _ (σ c)) ∧ ∀ (γ : G) f, ε (γ • f) = γ • ε f := by
  refine ⟨fun ⟨ε, hσ, hG, hε⟩ => ⟨.ofBijective ε ⟨ε.injective, ?_⟩, hσ, hG⟩, fun ⟨ε, hσ, hG⟩ =>
    ⟨ε, hσ, hG, top_unique fun f _ => IntermediateField.subset_adjoin _ _ (ε.surjective f)⟩⟩
  exact IsConstantExtension.mem_subfield ⟨hσ, hε⟩ ε.fieldRange (σ.surjective.forall.2 fun c => ⟨_, hσ c⟩) fun f => ⟨f, rfl⟩

theorem mapsTo_id_iff : C.MapsTo (.id k) C₁ ↔ ∃ ε : C.F ≃ₐ[k] C₁.F, ∀ (γ : G) f, ε (γ • f) = γ • ε f :=
  (mapsTo_equiv_iff (.refl k)).trans ⟨fun ⟨_, hσ, hG⟩ => ⟨.ofRingEquiv hσ, hG⟩, fun ⟨ε, hG⟩ => ⟨ε, ε.commutes, hG⟩⟩

variable (C) in
theorem MapsTo.refl : C.MapsTo (.id k) C := mapsTo_id_iff.2 ⟨.refl, fun _ _ => rfl⟩

theorem MapsTo.symm {σ : k ≃+* K} (h : C.MapsTo (σ : k →+* K) C') : C'.MapsTo (σ.symm : K →+* k) C := by
  obtain ⟨ε, hσ, hG⟩ := (mapsTo_equiv_iff σ).1 h
  exact (mapsTo_equiv_iff _).2 ⟨ε.symm, by simp [ε.symm_apply_eq, hσ], by simp [ε.symm_apply_eq, hG]⟩

theorem MapsTo.trans (h : C.MapsTo σ C') (h' : C'.MapsTo τ C'') : C.MapsTo (τ.comp σ) C'' := by
  obtain ⟨ε, hσ, hG, hε⟩ := h
  obtain ⟨ε', hτ, hG', hε'⟩ := h'
  refine ⟨ε'.comp ε, by simp [hσ, hτ], by simp [hG, hG'], ?_⟩
  rw [eq_top_iff, ← hε', IntermediateField.adjoin_le_iff, Set.range_subset_iff]
  exact IsConstantExtension.mem_subfield ⟨hσ, hε⟩ ((IntermediateField.adjoin L _).toSubfield.comap ε')
    (fun c => Subfield.mem_comap.2 (hτ c ▸ IntermediateField.algebraMap_mem _ _))
    fun f => IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩

private theorem equivariant [MulSemiringAction G A] {ε : C.F →+* C'.F} (h : IsConstantExtension σ ε) (φ : C'.F →+* A)
    (hK : ∀ (γ : G) c, φ (γ • algebraMap K _ c) = γ • φ (algebraMap K _ c))
    (hε : ∀ (γ : G) f, φ (γ • ε f) = γ • φ (ε f)) (γ : G) : ∀ f, φ (γ • f) = γ • φ f :=
  h.mem_subfield ((φ.comp (MulSemiringAction.toRingHom G _ γ)).eqLocusField ((MulSemiringAction.toRingHom G A γ).comp φ))
    (hK γ) (hε γ)

theorem MapsTo.of_comp (h : C.MapsTo σ C') (h' : C.MapsTo (τ.comp σ) C'') : C'.MapsTo τ C'' := by
  obtain ⟨ε, hσ, hG, hε⟩ := h
  obtain ⟨ε', hτ, hG', hε'⟩ := h'
  obtain ⟨x, hx⟩ := IsConstantExtension.exists_transcendental ⟨hτ, hε'⟩
  obtain ⟨φ, hK, hφ⟩ := IsConstantExtension.exists_lift ⟨hσ, hε⟩ ε' ((algebraMap L _).comp τ) hτ (x := x)
    fun ⟨c, hc⟩ => hx (hc ▸ isAlgebraic_algebraMap _)
  exact ⟨φ, hK, equivariant ⟨hσ, hε⟩ φ (by simp [hK]) (by simp [← hG, hφ, hG']),
    top_unique (hε'.ge.trans (IntermediateField.adjoin.mono _ _ _ (Set.range_subset_iff.2 fun f => ⟨_, hφ f⟩)))⟩

theorem Presentation.injective_expand {W : Cover G n k} (j : C.Presentation W) (hn : 0 < n) :
    Function.Injective j.expand :=
  have := (Series.sheet (G := G) (A := k) (1, ⟨0, hn⟩)).domain_nontrivial
  j.expand.injective

theorem Presentation.exists_expand_eq {W : Cover G n k} (j : C.Presentation W) {w : Series G n k} (hw : w ∈ W.ring) :
    ∃ f, j.expand f = w := j.range_eq.ge ⟨1, monic_one, by simpa⟩

theorem Presentation.exists_algEquiv {W : Cover G n k} (j : C.Presentation W) (j₁ : C₁.Presentation W) (hn : 0 < n) :
    ∃ ε : C.F ≃ₐ[k] C₁.F, (∀ (γ : G) f, ε (γ • f) = γ • ε f) ∧ ∀ f, j₁.expand (ε f) = j.expand f := by
  let e := AlgEquiv.ofInjective _ (j₁.injective_expand hn)
  obtain ⟨ε, hε⟩ : ∃ ε : C.F ≃ₐ[k] C₁.F, ∀ f, j₁.expand (ε f) = j.expand f :=
    ⟨((AlgEquiv.ofInjective _ (j.injective_expand hn)).trans
      (Subalgebra.equivOfEq _ _ (j.range_eq.trans j₁.range_eq.symm))).trans e.symm,
      fun _ => congrArg Subtype.val (e.apply_symm_apply _)⟩
  exact ⟨ε, fun γ f => j₁.injective_expand hn (by simp only [hε, expand_smul]), hε⟩

variable [Fintype G]

omit [IsAlgClosed K] [CharZero K] in
private theorem Presentation.map_expand_mem {W : Cover G n k} (j : C.Presentation W) (σ : k →+* K) (f : C.F) :
    Series.map σ (j.expand f) ∈ (W.map σ).fractions :=
  let ⟨p, hp, h⟩ := j.range_eq.le ⟨f, rfl⟩
  ⟨p.map σ, hp.map σ, by simpa [Series.map_poly] using W.map_mem σ h⟩

omit [IsAlgClosed K] [CharZero K] in
private theorem Presentation.fractions_le {W : Cover G n k} (j : C.Presentation W) {E : Type} [Field E] [Algebra K E]
    (φ : E →ₐ[K] Series G n K) (h : ∀ f, Series.map σ (j.expand f) ∈ φ.range) : (W.map σ).fractions ≤ φ.range := by
  have le : (W.map σ).ring ≤ φ.range :=
    Algebra.adjoin_le (Set.image_subset_iff.2 fun _ hw => (j.exists_expand_eq hw).elim fun f e => e ▸ h f)
  rintro f ⟨p, hp, hf⟩
  obtain ⟨x, hx : φ x = _⟩ := le (W.map σ).coord_mem
  obtain ⟨a, ha : φ a = _⟩ := le hf
  have e : φ (aeval x p) = Series.poly p := by rw [← aeval_algHom_apply, hx]
  refine φ.mem_range.2 ⟨(aeval x p)⁻¹ * a, (Series.isUnit_poly hp).mul_left_cancel ?_⟩
  rw [map_mul, ha, ← e, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_inv_mul_cancel]

private theorem inv_mem_fractions {W : Cover G n K} (φ : C'.F →ₐ[K] Series G n K) {f : C'.F} (h : φ f ∈ W.fractions) :
    φ f⁻¹ ∈ W.fractions := by
  obtain rfl | h₀ := eq_or_ne f 0
  · simp
  let a : W.fractions := ⟨_, h⟩
  obtain ⟨b, hb⟩ := Nodal.exists_restrict_eq (k := K) fun c => (c.restrict a)⁻¹
  have e : φ f * φ f * b = φ f := congrArg Subtype.val (Nodal.ext_restrict K (f := a * a * b) (h := a) (by simp [hb]))
  have : b = φ f⁻¹ := ((h₀.isUnit.map φ).mul (h₀.isUnit.map φ)).mul_left_cancel <| by
    rw [e, ← map_mul, ← map_mul, mul_self_mul_inv]
  exact this ▸ b.2

theorem Presentation.exists_baseChange {W : Cover G n k} (j : C.Presentation W) (ε : C.F →+* C'.F)
    (hσ : ∀ c, ε (algebraMap k _ c) = algebraMap K _ (σ c)) (hG : ∀ (γ : G) f, ε (γ • f) = γ • ε f)
    (hε : IntermediateField.adjoin K (Set.range ε) = ⊤) :
    ∃ j' : C'.Presentation (W.map σ), ∀ f, j'.expand (ε f) = Series.map σ (j.expand f) := by
  have h : IsConstantExtension σ ε := ⟨hσ, hε⟩
  obtain ⟨x, hx⟩ := j.exists_expand_eq W.coord_mem
  choose φ hK hφ using fun i => h.exists_lift ((Series.sheet i).comp ((Series.map σ).comp j.expand.toRingHom))
    HahnSeries.C (by simp) (x := x) fun ⟨c, hc⟩ => by simpa [hx] using congr(($hc).coeff (-1))
  obtain ⟨φ, hφ⟩ : ∃ φ : C'.F →ₐ[K] Series G n K, ∀ f, φ (ε f) = Series.map σ (j.expand f) :=
    ⟨⟨Series.mk.toRingHom.comp (RingHom.pi φ), fun c => Series.ext_sheet (hK · c)⟩, fun f => Series.ext_sheet (hφ · f)⟩
  refine ⟨⟨φ, equivariant h φ.toRingHom (by simp) (by simp [← hG, hφ, expand_smul]),
    le_antisymm ?_ (j.fractions_le φ fun f => ⟨_, hφ f⟩)⟩, hφ⟩
  rintro _ ⟨f, rfl⟩
  exact h.mem_subfield ⟨((W.map σ).fractions.comap φ).toSubring, fun _ => inv_mem_fractions φ⟩
    (Subalgebra.algebraMap_mem _) (fun f => show φ _ ∈ (W.map σ).fractions from hφ f ▸ j.map_expand_mem σ f) f

theorem MapsTo.nonempty_presentation (h : C.MapsTo σ C') {W : Cover G n k} (j : C.Presentation W) :
    Nonempty (C'.Presentation (W.map σ)) :=
  let ⟨ε, hσ, hG, hε⟩ := h
  (j.exists_baseChange ε hσ hG hε).nonempty

theorem Presentation.exists_ringHom {W : Cover G n k} (j : C.Presentation W) (j' : C'.Presentation (W.map σ))
    (hn : 0 < n) : ∃ ε : C.F →+* C'.F, (∀ f, j'.expand (ε f) = Series.map σ (j.expand f)) ∧
      (∀ c, ε (algebraMap k _ c) = algebraMap K _ (σ c)) ∧ (∀ (γ : G) f, ε (γ • f) = γ • ε f) ∧
      IntermediateField.adjoin K (Set.range ε) = ⊤ := by
  have injective := j'.injective_expand hn
  let e := AlgEquiv.ofInjective _ injective
  obtain ⟨ε, hε⟩ : ∃ ε : C.F →+* C'.F, ∀ f, j'.expand (ε f) = Series.map σ (j.expand f) :=
    ⟨e.symm.toRingHom.comp (((Series.map σ).comp j.expand.toRingHom).codRestrict _ fun f =>
      j'.range_eq.ge (j.map_expand_mem σ f)), fun _ => congrArg Subtype.val (e.apply_symm_apply _)⟩
  refine ⟨ε, hε, fun c => injective (by simp [hε]), fun γ f => injective (by simp [hε, expand_smul]),
    top_unique fun f _ => ?_⟩
  obtain ⟨f', hf⟩ := j.fractions_le (j'.expand.comp (IntermediateField.adjoin K (Set.range ε)).val)
    (fun f => ⟨⟨_, IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩⟩, hε f⟩) (j'.range_eq.le ⟨f, rfl⟩)
  exact injective hf ▸ f'.2

theorem Presentation.mapsTo_iff {W : Cover G n k} (j : C.Presentation W) (hn : 0 < n) :
    C.MapsTo σ C' ↔ Nonempty (C'.Presentation (W.map σ)) :=
  ⟨(·.nonempty_presentation j), fun ⟨j'⟩ => (j.exists_ringHom j' hn).imp fun _ => And.right⟩

variable (C σ) in
theorem exists_mapsTo (hg : 2 ≤ g) : ∃ C' : GaloisCurve K g G, C.MapsTo σ C' := by
  obtain ⟨n, W, hW, ⟨j⟩⟩ := C.exists_presentation hg
  exact (hW.map σ).exists_galoisCurve.imp fun _ => (j.mapsTo_iff hW.choose_spec.1.pos).2

theorem Presentation.specialize (hg : 2 ≤ g) {W : Cover G n A} {W' : Cover G n' A} {η : A →+* K} {t : A →+* k}
    (h : ∀ a, η a = 0 → t a = 0) (j : C'.Presentation (W.map η)) (j' : C'.Presentation (W'.map η))
    (hW : (W.map t).IsSmooth g) {Δ : k[X]} (hW' : (W'.map t).IsStable g Δ) (j₀ : C.Presentation (W.map t)) :
    Δ.Separable ∧ Nonempty (C.Presentation (W'.map t)) := by
  obtain ⟨T, ψ, σ, generic, rfl⟩ := exists_trait η t h
  let _ := Algebra.compHom T.O (Rat.castHom k)
  obtain ⟨C'', hσ⟩ := C'.exists_mapsTo σ hg
  obtain ⟨J⟩ := hσ.nonempty_presentation j
  obtain ⟨J'⟩ := hσ.nonempty_presentation j'
  rw [Cover.map_map, ← generic] at J J'
  rw [← Cover.map_map] at J J' hW hW' j₀ ⊢
  obtain ⟨r, -⟩ := exists_reduction (BaseChange.isSmooth_of_isLocalHom _ hW) J j₀
  obtain ⟨Δ', hΔ⟩ := Cover.exists_isStable_of_isLocalHom _ hW'
  obtain ⟨separable, j₁, -⟩ := r.isSmooth hg hΔ J'
  exact ⟨(hΔ.map _).toIsAdmissible.unique hW'.toIsAdmissible ▸ separable.map, ⟨j₁⟩⟩

theorem MapsTo.descend (hg : 2 ≤ g) (h : C.MapsTo (τ.comp σ) C'') (h' : C'.MapsTo τ C'') : C.MapsTo σ C' := by
  obtain ⟨n, W, ⟨Δ, hW, -⟩, ⟨j⟩⟩ := C.exists_presentation hg
  obtain ⟨n', W', hW', ⟨j'⟩⟩ := C'.exists_presentation hg
  obtain ⟨J⟩ := W.map_map σ τ ▸ h.nonempty_presentation j
  obtain ⟨J'⟩ := h'.nonempty_presentation j'
  rw [j.mapsTo_iff hW.pos, ← (W.map σ).map_id]
  exact (J'.specialize hg (by simp) J (hW'.map _) ((hW.map σ).map _) (W'.map_id.symm ▸ j')).2

end GaloisCurve
end MainClauses.AnabelianReciprocity.Forms.Moduli
