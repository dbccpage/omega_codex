import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.Cocycles
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.Retraction
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.NodalFibre

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families.Etale
open Moduli Series Polynomial Topology Filter

variable {G : Type} [Group G] {n : ℕ} {A : Type} [CommRing A] (W : Cover G n A) (Δ : A[X])

def lineMap : A[X] →+* etaleRing W Δ :=
  (poly.codRestrict (etaleRing W Δ) fun q => ring_le_etaleRing W Δ (poly_mem_ring W q)).toRingHom

@[simp] theorem coe_lineMap (q : A[X]) : (lineMap W Δ q : Series G n A) = poly q := rfl

def deckMap (γ : G) : etaleRing W Δ →+* etaleRing W Δ :=
  (MulSemiringAction.toRingHom G (Series G n A) γ).restrict _ _ fun _ => smul_mem_etaleRing γ

theorem deckMap_comp (γ : G) : (deckMap W Δ γ).comp (lineMap W Δ) = lineMap W Δ :=
  RingHom.ext fun q => Subtype.ext (Series.smul_poly γ q)

variable {Δ}

theorem isUnit_lineMap (hΔ : Δ.Monic) : IsUnit (lineMap W Δ Δ) := by
  obtain ⟨v, hv⟩ := (isUnit_poly (G := G) (n := n) hΔ).exists_right_inv
  exact isUnit_iff_exists_inv.2 ⟨⟨v, 1, by simp [hv]⟩, Subtype.ext hv⟩

theorem isLocalization (hΔ : Δ.Monic) (s : W.ring) (hs : s.1 = poly Δ) :
    letI := (Subalgebra.inclusion (ring_le_etaleRing W Δ)).toRingHom.toAlgebra
    IsLocalization.Away s (etaleRing W Δ) := by
  let _ := (Subalgebra.inclusion (ring_le_etaleRing W Δ)).toRingHom.toAlgebra
  have e : algebraMap _ (etaleRing W Δ) s = lineMap W Δ Δ := Subtype.ext hs
  refine .mk _ (e ▸ isUnit_lineMap W hΔ) (fun b => ?_) fun a b h => ⟨0, by rw [Subalgebra.inclusion_injective _ h]⟩
  obtain ⟨m, hm⟩ := b.2
  exact ⟨m, ⟨_, hm⟩, by rw [e, mul_comm]; rfl⟩

variable [Fintype G] {W}

theorem etale_lineMap [Algebra ℚ A] (hW : W.IsAdmissible Δ) : (lineMap W Δ).Etale := by
  let f := (aeval (R := A) (⟨coord, W.coord_mem⟩ : W.ring)).toRingHom
  have hf (q) : (f q).1 = poly q := (aeval_algHom_apply W.ring.val _ q).symm
  let _ := (Subalgebra.inclusion (ring_le_etaleRing W Δ)).toRingHom.toAlgebra
  have := isLocalization W hW.monic _ (hf Δ)
  let e := IsLocalization.algEquiv (.powers (f Δ)) (Localization.Away (f Δ)) (etaleRing W Δ)
  have h₁ : (algebraMap A[X] (Localization.Away Δ)).Etale :=
    RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway Δ)
  have h₂ : (Localization.awayMap f Δ).Etale := hW.finite_etale.2
  have h := RingHom.Etale.respectsIso.1 _ e.toRingEquiv (RingHom.Etale.stableUnderComposition _ _ h₁ h₂)
  have h₃ : (Localization.awayMap f Δ).comp (algebraMap _ _) = (algebraMap _ _).comp f := IsLocalization.map_comp _
  have h₄ : e.toRingEquiv.toRingHom.comp ((algebraMap _ _).comp f) = lineMap W Δ :=
    RingHom.ext fun q => (e.commutes _).trans (Subtype.ext (hf q))
  rwa [h₃, h₄] at h

theorem exists_isIntegralElem (b : etaleRing W Δ) :
    ∃ m : ℕ, (lineMap W Δ).IsIntegralElem (lineMap W Δ Δ ^ m * b) := by
  obtain ⟨m, hm⟩ := b.2
  obtain ⟨q, hq, e⟩ := W.exists_charpoly hm
  refine ⟨m, q, hq, Subtype.ext (ext_sheet fun i => ?_)⟩
  let g := (sheet i).comp (etaleRing W Δ).val.toRingHom
  have : g.comp (lineMap W Δ) = _ := RingHom.ext (sheet_poly i)
  change g _ = 0
  rw [hom_eval₂, this, ← eval_map, e, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub, eval_X, eval_C]; exact sub_self _)

variable (t : A →+* ℂ)

def toFibre : etaleRing W Δ →+* etaleRing (W.map t) (Δ.map t) :=
  (Series.map t).restrict _ _ fun _ ⟨m, h⟩ => ⟨m, by simpa only [map_mul, map_pow, map_poly] using W.map_mem t h⟩

@[simp] theorem coe_toFibre (b : etaleRing W Δ) : (toFibre t b).1 = Series.map t b := rfl

theorem toFibre_lineMap (q : A[X]) : toFibre t (lineMap W Δ q) = lineMap _ _ (q.map t) :=
  Subtype.ext (map_poly t q)

theorem mem_span_toFibre (hΔ : Δ.Monic) (b : etaleRing (W.map t) (Δ.map t)) :
    b ∈ Submodule.span ℂ (Set.range (toFibre t)) := by
  obtain ⟨m, hm⟩ := b.2
  obtain ⟨v, hv⟩ := ((isUnit_lineMap W hΔ).pow m).exists_left_inv
  have : (W.map t).ring.toSubmodule ≤ ((Submodule.span ℂ (Set.range (toFibre t))).map
      (etaleRing (W.map t) (Δ.map t)).val.toLinearMap).comap (LinearMap.mulLeft ℂ (Series.map t v)) := by
    rw [(W.ring_map t).eq_span, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨toFibre t (v * ⟨w, ring_le_etaleRing W Δ hw⟩), Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    simp
  obtain ⟨b', h, e⟩ := this hm
  have hv : Series.map t v * poly (Δ.map t) ^ m = (1 : Series G n ℂ) := by
    simpa [map_poly] using congrArg (fun b : etaleRing W Δ => Series.map t b.1) hv
  rw [LinearMap.mulLeft_apply, ← mul_assoc, hv, one_mul] at e
  exact Subtype.ext e ▸ h

def ofFibre (φ : Point (W.map t) (Δ.map t)) : etaleRing W Δ →+* ℂ := φ.toRingHom.comp (toFibre t)

variable {t} {c : ℂ}

theorem ofFibre_apply (φ : Point (W.map t) (Δ.map t)) (b : etaleRing W Δ) :
    ofFibre t φ b = value φ (Series.map t b) := (value_eq φ (toFibre t b).2).symm

@[simp] theorem ofFibre_X (φ : Point (W.map t) (Δ.map t)) : ofFibre t φ (lineMap W Δ X) = value φ coord := by
  simp [ofFibre_apply]

theorem ofFibre_deck (γ : G) (φ : Point (W.map t) (Δ.map t)) :
    ofFibre t (deck γ φ) = (ofFibre t φ).comp (deckMap W Δ γ) := by
  ext b
  rw [RingHom.comp_apply, ofFibre_apply, ofFibre_apply, value_deck, ← map_group_smul]
  rfl

omit [Fintype G] in
theorem lineMap_C (a : A) : lineMap W Δ (C a) = algebraMap A _ a := Subtype.ext (aeval_C _ a)

theorem over_ofFibre {φ : Point (W.map t) (Δ.map t)} : Over (lineMap W Δ) t c (ofFibre t φ) ↔ value φ coord = c := by
  refine ⟨fun h => by simpa using h.apply_X, fun h => ringHom_ext (fun a => ?_) (by simpa)⟩
  change φ (toFibre t _) = _
  rw [toFibre_lineMap, Polynomial.map_C, lineMap_C]
  simp

theorem ofFibre_injective (hΔ : Δ.Monic) : Function.Injective (ofFibre (W := W) (Δ := Δ) t) := fun φ φ' h =>
  AlgHom.ext fun b => LinearMap.eqOn_span (f := φ.toLinearMap) (g := φ'.toLinearMap)
    (s := Set.range (toFibre t)) (by rintro _ ⟨b, rfl⟩; exact (RingHom.congr_fun h b :)) (mem_span_toFibre t hΔ b)

theorem Over.exists_ofFibre (hΔ : Δ.Monic) {ψ : etaleRing W Δ →+* ℂ} (h : Over (lineMap W Δ) t c ψ) :
    ∃ φ, ofFibre t φ = ψ := by
  let ψ₁ := ψ.comp (Subalgebra.inclusion (ring_le_etaleRing W Δ)).toRingHom
  have hc (a) : ψ₁ (algebraMap A _ a) = t a := by simpa [ψ₁, lineMap_C] using RingHom.congr_fun h (C a)
  obtain ⟨l, hl⟩ := (W.ring_map t).exists_extension
    { toFun := fun w => ψ₁ w
      map_add' := map_add ψ₁
      map_smul' := fun a (w : W.ring) => show ψ₁ (a • w) = t a * ψ₁ w by rw [Algebra.smul_def, map_mul, hc] }
  obtain ⟨L, rfl⟩ := l.exists_extend
  have hL (w : W.ring) : L (Series.map t w) = ψ₁ w := hl w (W.map_mem t w.2)
  have hm (v w) (hv : v ∈ (W.map t).ring.toSubmodule) (hw : w ∈ (W.map t).ring.toSubmodule) :
      L (v * w) = L v * L w := by
    rw [(W.ring_map t).eq_span] at hv hw
    induction hv, hw using Submodule.span_induction₂ with
    | mem_mem _ _ hv hw =>
      obtain ⟨v, hv, rfl⟩ := hv
      obtain ⟨w, hw, rfl⟩ := hw
      rw [hL ⟨v, hv⟩, hL ⟨w, hw⟩, ← map_mul, ← map_mul, ← hL]
      rfl
    | zero_left | zero_right => simp
    | add_left _ _ _ _ _ _ h h' | add_right _ _ _ _ _ _ h h' => simp [add_mul, mul_add, h, h']
    | smul_left _ _ _ _ _ h | smul_right _ _ _ _ _ h => simp [h]; ring
  let φ₁ : (W.map t).ring →ₐ[ℂ] ℂ :=
    .ofLinearMap (L ∘ₗ (W.map t).ring.val.toLinearMap) (by simpa using hL 1) fun v w => hm _ _ v.2 w.2
  let s : (W.map t).ring := ⟨_, W.map_mem t (poly_mem_ring W Δ)⟩
  have hs : IsUnit (φ₁.toRingHom s) := by
    rw [show φ₁.toRingHom s = _ from hL ⟨_, poly_mem_ring W Δ⟩]
    exact (isUnit_lineMap W hΔ).map ψ
  let _ := (Subalgebra.inclusion (ring_le_etaleRing (W.map t) (Δ.map t))).toRingHom.toAlgebra
  let _ := (Subalgebra.inclusion (ring_le_etaleRing W Δ)).toRingHom.toAlgebra
  have := isLocalization (W.map t) (hΔ.map t) s (map_poly t Δ)
  have := isLocalization W hΔ ⟨_, poly_mem_ring W Δ⟩ rfl
  obtain ⟨φ, e⟩ : ∃ φ : etaleRing (W.map t) (Δ.map t) →+* ℂ, ∀ w, φ (algebraMap _ _ w) = φ₁ w :=
    ⟨_, IsLocalization.Away.lift_eq s hs⟩
  exact ⟨⟨φ, fun a => (e (algebraMap ℂ _ a)).trans (φ₁.commutes a)⟩,
    IsLocalization.ringHom_ext (.powers (⟨_, poly_mem_ring W Δ⟩ : W.ring))
      (RingHom.ext fun w => (e ⟨_, W.map_mem t w.2⟩).trans (hL w))⟩

theorem isSection_ofFibre (hΔ : Δ.Monic) {s : ℂ → Point (W.map t) (Δ.map t)} :
    IsSection (lineMap W Δ) t (fun y => ofFibre t (s y)) c ↔ IsSheet s c := by
  refine ⟨fun h => ⟨h.1.mono fun _ => over_ofFibre.1, fun u => ?_⟩,
    fun h => ⟨h.1.mono fun _ => over_ofFibre.2, fun b => by simpa only [ofFibre_apply] using (h.2 _).tendsto⟩⟩
  by_cases hu : u ∈ etaleRing (W.map t) (Δ.map t)
  swap
  · simp [value, hu, continuousAt_const]
  simp only [value_eq _ hu]
  generalize (⟨u, hu⟩ : etaleRing (W.map t) (Δ.map t)) = b
  induction mem_span_toFibre t hΔ b using Submodule.span_induction with
  | mem _ hb => obtain ⟨b, rfl⟩ := hb; exact h.2 b
  | zero => simp [continuousAt_const]
  | add _ _ _ _ h h' => simp only [map_add]; exact h.add h'
  | smul a _ _ h => simp only [map_smul]; exact h.const_smul a

theorem IsSection.exists_isSheet (hΔ : Δ.Monic) {σ : ℂ → etaleRing W Δ →+* ℂ} (h : IsSection (lineMap W Δ) t σ c) :
    ∃ s, IsSheet s c ∧ ∀ᶠ y in 𝓝 c, σ y = ofFibre t (s y) := by
  obtain ⟨s, hs⟩ := (h.1.mono fun _ h => h.exists_ofFibre hΔ).choice
  have hs := hs.mono fun _ => Eq.symm
  exact ⟨s, (isSection_ofFibre hΔ).1 (h.congr hs), hs⟩

theorem finsum_ofFibre (hΔ : Δ.Monic) (F : (etaleRing W Δ →+* ℂ) → ℂ) :
    ∑ᶠ (φ) (_ : value φ coord = c), F (ofFibre t φ) = ∑ᶠ (ψ) (_ : Over (lineMap W Δ) t c ψ), F ψ := by
  refine finsum_mem_eq_of_bijOn (s := {φ | value φ coord = c}) (t := {ψ | Over (lineMap W Δ) t c ψ}) (ofFibre t)
    ⟨fun _ => over_ofFibre.2, (ofFibre_injective hΔ).injOn, fun ψ h => ?_⟩ fun _ _ => rfl
  obtain ⟨φ, rfl⟩ := Over.exists_ofFibre hΔ h
  exact ⟨φ, over_ofFibre.1 h, rfl⟩

variable [Algebra ℚ A] (hW : W.IsAdmissible Δ) {δ : A →+ ℂ} (hδ : ∀ a b, δ (a * b) = δ a * t b + t a * δ b)
include hW hδ

theorem mapCoeff_mem (b : etaleRing W Δ) : mapCoeff δ b.1 ∈ etaleRing (W.map t) (Δ.map t) :=
  mem_of_leibniz (etale_lineMap hW) ((Series.map t).comp (etaleRing W Δ).val.toRingHom)
    (etaleRing (W.map t) (Δ.map t)).toSubring.toAddSubgroup (fun b _ h => Subalgebra.mul_mem _ (toFibre t b).2 h)
    ((mapCoeff δ).comp (etaleRing W Δ).val.toRingHom.toAddMonoidHom) (fun a b => mapCoeff_mul t δ hδ a.1 b.1)
    (fun q => show mapCoeff δ (poly q) ∈ etaleRing _ _ by rw [mapCoeff_poly]; exact (lineMap _ _ _).2) b

theorem eq_value_mapCoeff (φ : Point (W.map t) (Δ.map t)) (d : etaleRing W Δ →+ ℂ)
    (hd : ∀ a b, d (a * b) = d a * ofFibre t φ b + ofFibre t φ a * d b)
    (h : ∀ m a, d (lineMap W Δ (monomial m a)) = δ a * value φ coord ^ m) (b : etaleRing W Δ) :
    d b = value φ (mapCoeff δ b.1) := by
  let D : etaleRing W Δ →+ etaleRing (W.map t) (Δ.map t) :=
    .mk' (fun b => ⟨_, mapCoeff_mem hW hδ b⟩) fun a b => Subtype.ext (map_add (mapCoeff δ) a.1 b.1)
  have hD (a b) : D (a * b) = D a * toFibre t b + toFibre t a * D b := Subtype.ext (mapCoeff_mul t δ hδ a.1 b.1)
  rw [value_eq _ (mapCoeff_mem hW hδ b), ← sub_eq_zero]
  refine mem_of_leibniz (etale_lineMap hW) (ofFibre t φ) ⊥ (by simp) (d - φ.toRingHom.toAddMonoidHom.comp D)
    (fun a b => by simp [hd, hD, ofFibre]; ring) (fun q => ?_) b
  induction q using Polynomial.induction_on' with
  | add q q' h h' => rw [map_add, map_add]; exact add_mem h h'
  | monomial m a =>
    have : D (lineMap W Δ (monomial m a)) = δ a • toFibre t (lineMap W Δ X) ^ m :=
      Subtype.ext ((mapCoeff_poly δ _).trans (by simp [Algebra.smul_def]))
    change d _ - φ (D _) = 0
    rw [h, this, map_smul, map_pow, ← ofFibre_X]
    exact sub_self _

end MainClauses.AnabelianReciprocity.Forms.Prym.Families.Etale
