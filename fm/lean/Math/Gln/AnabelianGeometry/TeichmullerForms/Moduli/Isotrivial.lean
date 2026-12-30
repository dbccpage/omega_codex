import Gln.AnabelianGeometry.TeichmullerForms.Moduli.BaseChange
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Horizontal

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Rigidity WithZero

variable {k K A : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [IsAlgClosed K] [CharZero K]
  [CommRing A] {g n : ℕ} {G : Type} [Group G] [Fintype G]

namespace Isotrivial
variable {C : GaloisCurve K g G} {W : Cover G n K} (j : C.Presentation W) {x : C.F} {D : Derivation ℤ C.F C.F}

section
omit [IsAlgClosed K] [CharZero K] [Group G] [Fintype G]
variable (δ : Derivation ℤ K K)

private theorem leibniz (f h : Series G n K) : mapCoeff δ.toLinearMap.toAddMonoidHom (f * h) =
    mapCoeff δ.toLinearMap.toAddMonoidHom f * h + f * mapCoeff δ.toLinearMap.toAddMonoidHom h :=
  mapCoeff_mul (.id K) _ (by simp [add_comm, mul_comm]) f h

private theorem apply_coord : mapCoeff δ.toLinearMap.toAddMonoidHom (coord : Series G n K) = 0 := by
  simpa using mapCoeff_poly (G := G) (n := n) δ.toLinearMap.toAddMonoidHom .X

private theorem apply_const (c : K) :
    mapCoeff δ.toLinearMap.toAddMonoidHom (algebraMap K (Series G n K) c) = algebraMap K _ (δ c) := by
  simpa using mapCoeff_poly (G := G) (n := n) δ.toLinearMap.toAddMonoidHom (.C c)

private theorem deriv_constant (c : K) : Series.deriv (algebraMap K (Series G n K) c) = 0 := by
  simpa using deriv_poly (G := G) (n := n) (.C c)

end

variable {δ : Derivation ℤ K K}

omit [IsAlgClosed K] [CharZero K] in
theorem lifts_iff {W : Cover G n A} {η : A →+* K} {ξ : Series G n K} : W.Lifts η (δ.toLinearMap.toAddMonoidHom.comp η) ξ ↔
    ∀ w ∈ (W.map η).ring, mapCoeff δ.toLinearMap.toAddMonoidHom w + ξ * Series.deriv w ∈ (W.map η).ring := by
  refine ⟨fun h w hw => ?_, fun h w hw => h _ (W.map_mem η hw)⟩
  induction hw using Algebra.adjoin_induction with
  | mem _ hw => obtain ⟨w, hw, rfl⟩ := hw; exact h w hw
  | algebraMap c => simp [apply_const, deriv_constant]
  | add v w _ _ hv hw => simpa only [map_add, mul_add, add_add_add_comm] using add_mem hv hw
  | mul v w mv mw hv hw =>
    convert add_mem (mul_mem hv mw) (mul_mem hw mv) using 1
    rw [leibniz, Series.deriv_mul]
    ring

omit [Fintype G] in
theorem transcendental (hn : 0 < n) (hx : j.expand x = coord) : Transcendental K x :=
  transcendental_iff_notMem_range.2 fun ⟨c, hc⟩ => by simpa [← hc] using congr((sheet (1, ⟨0, hn⟩) $hx).coeff (-1))

omit [Fintype G] in
theorem expand_apply (tr : Transcendental K x) (hx : j.expand x = coord)
    (hD : ∀ c, D (algebraMap K C.F c) = algebraMap K C.F (δ c)) (f : C.F) :
    j.expand (D f) = mapCoeff δ.toLinearMap.toAddMonoidHom (j.expand f) + j.expand (D x) * Series.deriv (j.expand f) := by
  have h₁ := derivation_sub_eq (j.expand : C.F →+* Series G n K) D _ (leibniz δ) (by simp [apply_const, hD]) tr f
  have h₂ := derivation_map (j.expand : C.F →+* Series G n K) Series.deriv.toAddMonoidHom Series.deriv_mul
    (by simp [deriv_constant]) tr f
  simp only [RingHom.coe_coe, hx, apply_coord, LinearMap.toAddMonoidHom_coe, deriv_coord] at h₁ h₂
  linear_combination h₁ - j.expand (D x) * h₂

theorem expand_mem_degreeLE (hn : 0 < n) (hx : j.expand x = coord) {f : C.F} {m : ℤ} :
    j.expand f ∈ degreeLE G n K m ↔ ∀ v : Place K C.F, x ∉ v.ring → v.valuation f ≤ exp m := by
  obtain ⟨c, hc⟩ := W.exists_coordinate j.expand (j.injective_expand hn) j.expand_smul j.range_eq
  obtain rfl : c.x = x := c.injective (by rw [c.expand_x, hc, hx])
  simp only [mem_degreeLE, ← hc, ← c.mem_stalk_pole, Nodal.Point.mem_stalk, ← Place.valuation_le_one_iff]
  have onto : Function.Surjective (AlgHom.id K C.F) := Function.surjective_id
  refine ⟨fun h v hv => ?_, fun h i => ?_⟩
  · obtain ⟨i, hi⟩ := c.exists_pole (.ofPlace _ onto v) <| by
      rwa [Nodal.Point.mem_stalk, Nodal.Point.valuation_ofPlace]
    exact (Nodal.Point.valuation_ofPlace ..).ge.trans (hi ▸ h i :)
  · obtain ⟨v, hv⟩ := (c.pole i).exists_ofPlace_eq (hπ := onto) (Nodal.Component.eq_of_restrict (by simp))
    have pole := c.valuation_pole i
    rw [← hv, Nodal.Point.valuation_ofPlace] at pole ⊢
    exact h v (pole.ge.trans_lt' (exp_lt_exp.2 one_pos)).not_ge

theorem keepsPlaces_iff (hW : W.IsSmooth g) (hx : j.expand x = coord)
    (hD : ∀ c, D (algebraMap K C.F c) = algebraMap K C.F (δ c)) :
    KeepsPlaces K D ↔ j.expand (D x) ∈ degreeLE G n K 2 ∧ ∀ f, j.expand f ∈ W.ring → j.expand (D f) ∈ W.ring := by
  have hn := hW.choose_spec.1.pos
  have pole (v : Place K C.F) (hv : x ∉ v.ring) : v.valuation x = exp 1 :=
    ((expand_mem_degreeLE j hn hx).1 (by simpa [hx] using poly_mem_degreeLE (G := G) (n := n) (A := K) .X) v hv).antisymm
      (not_lt.1 fun h => hv (v.mem_stalk_zero.1 (v.mem_stalk_iff_lt.2 h)))
  simp only [expand_mem_degreeLE j hn hx, hW.mem_ring j hx]
  refine ⟨fun h => ⟨fun v hv => (h.valuation_le v x).trans (by rw [pole v hv]; rfl), fun f hf v hv => h v f (hf v hv)⟩,
    fun ⟨h₁, h₂⟩ v f => ?_⟩
  by_cases hv : x ∈ v.ring
  · obtain ⟨w, hw⟩ := Place.exists_notMem (transcendental j hn hx)
    obtain ⟨t, ht, e⟩ := exists_mem_sections_valuation_eq (D := .single w (2 * genus K C.F + 1) - .single v 1)
      (by simp only [map_sub, Finsupp.degree_single]; omega) v
    have ne {u : Place K C.F} (hu : x ∈ u.ring) : w ≠ u := fun e => hw (e ▸ hu)
    refine derivation_mem_of_uniformizer hD (by simp [Place.ord, e, ne hv]) (h₂ t (fun u hu => ?_) v hv)
    exact u.valuation_le_one_iff.1 (by simpa [ne hu] using sections_mono (sub_le_self _ (by simp)) ht u)
  · refine derivation_mem_of_uniformizer hD (t := x⁻¹) (by simp [Place.ord, pole v hv]) (v.valuation_le_one_iff.1 ?_)
    rw [Derivation.leibniz_inv, smul_eq_mul, map_mul, Valuation.map_neg, map_pow, map_inv₀, pole v hv]
    exact mul_le_mul' le_rfl (h₁ v hv)

end Isotrivial

open Isotrivial

theorem GaloisCurve.Presentation.exists_keepsPlaces_iff {C : GaloisCurve K g G} {W : Cover G n A} {η : A →+* K}
    (j : C.Presentation (W.map η)) (hW : (W.map η).IsSmooth g) (δ : Derivation ℤ K K) :
    (∃ D, KeepsPlaces K D ∧ ∀ c, D (algebraMap K C.F c) = algebraMap K C.F (δ c)) ↔
      ∃ ξ ∈ degreeLE G n K 2, W.Lifts η (δ.toLinearMap.toAddMonoidHom.comp η) ξ := by
  obtain ⟨x, hx⟩ := j.exists_expand_eq (W.map η).coord_mem
  have tr := transcendental j hW.choose_spec.1.pos hx
  have key {D : Derivation ℤ C.F C.F} (hD : ∀ c, D (algebraMap K C.F c) = algebraMap K C.F (δ c)) : KeepsPlaces K D ↔
      j.expand (D x) ∈ degreeLE G n K 2 ∧ W.Lifts η (δ.toLinearMap.toAddMonoidHom.comp η) (j.expand (D x)) := by
    simp only [keepsPlaces_iff j hW hx hD, lifts_iff, and_congr_right_iff]
    refine fun _ => ⟨fun h w hw => ?_, fun h f hf => expand_apply j tr hx hD f ▸ h _ hf⟩
    obtain ⟨f, rfl⟩ := j.exists_expand_eq hw
    exact expand_apply j tr hx hD f ▸ h f hw
  refine ⟨fun ⟨D, h, hD⟩ => ⟨_, (key hD).1 h⟩, fun ⟨ξ, h⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := j.exists_expand_eq (w := ξ) <| by
    simpa only [apply_coord, deriv_coord, zero_add, mul_one] using lifts_iff.1 h.2 _ (W.map η).coord_mem
  obtain ⟨D, hD, rfl⟩ := exists_derivation_apply_eq δ tr y
  exact ⟨D, (key hD).2 h, hD⟩

variable [Algebra k A]

variable (k g) in
def Cover.IsIsotrivial (W : Cover G n A) : Prop :=
  ∃ C₀ : GaloisCurve k g G, ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (t : A →+* K),
    (W.map t).IsSmooth g → ∀ C : GaloisCurve K g G,
      C₀.MapsTo (t.comp (algebraMap k A)) C ↔ Nonempty (C.Presentation (W.map t))

variable {W : Cover G n A}

theorem Isotrivial.of_derivations (hg : 2 ≤ g) {η : A →+* K} (hη : Function.Injective η) (hW : (W.map η).IsSmooth g)
    {ι : Type} (δ : ι → Derivation ℤ K K)
    (h : ∀ i, ∃ ξ ∈ degreeLE G n K 2, W.Lifts η ((δ i).toLinearMap.toAddMonoidHom.comp η) ξ)
    (hδ : ∀ a, (∀ i, δ i a = 0) ↔ a ∈ Set.range (η.comp (algebraMap k A))) : W.IsIsotrivial k g := by
  obtain ⟨C, ⟨j⟩⟩ := hW.exists_galoisCurve
  choose D keeps hD using fun i => (j.exists_keepsPlaces_iff hW (δ i)).2 (h i)
  obtain ⟨C₀, h₀⟩ := C.exists_descent hg (η.comp (algebraMap k A)) D keeps (by simpa only [hD, map_eq_zero] using hδ)
  obtain ⟨n₀, W₀, hW₀, ⟨j₀⟩⟩ := C₀.exists_presentation hg
  obtain ⟨j'⟩ := h₀.nonempty_presentation j₀
  refine ⟨C₀, fun L _ _ _ t ht C' => ?_⟩
  have ht₀ := hW₀.map (t.comp (algebraMap k A))
  have le (a) (ha : η a = 0) : t a = 0 := by rw [(map_eq_zero_iff η hη).1 ha, map_zero]
  rw [j₀.mapsTo_iff hW₀.choose_spec.1.pos]
  rw [← W₀.map_map] at j' ht₀ ⊢
  exact ⟨fun ⟨J⟩ => (j'.specialize hg le j ht₀ ht.choose_spec.1 J).2, fun ⟨J⟩ => (j.specialize hg le j' ht ht₀.choose_spec.1 J).2⟩

variable [IsDomain A]

theorem Cover.IsSmooth.isIsotrivial (hg : 2 ≤ g) (hW : W.IsSmooth g) {ι : Type} (δ : ι → Derivation k A A)
    (h : ∀ i, ∃ ξ ∈ degreeLE G n A 2, W.Lifts (.id A) (δ i).toLinearMap.toAddMonoidHom ξ)
    (hδ : ∀ a b : A, b ≠ 0 → (∀ i, δ i a * b = a * δ i b) → ∃ c : k, a = c • b) : W.IsIsotrivial k g := by
  let _ := Algebra.compHom A (Rat.castHom k)
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra A L), IsFractionRing A L :=
    ⟨FractionRing A, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨K, _, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra L K), IsAlgClosure L K :=
    ⟨AlgebraicClosure L, inferInstance, inferInstance, inferInstance⟩
  algebraize [(algebraMap A L).comp (algebraMap k A)]
  algebraize [(algebraMap L K).comp (algebraMap k L)]
  have := Algebra.charZero_of_charZero k L
  have := Algebra.charZero_of_charZero k K
  have injective := IsFractionRing.injective A L
  choose d hd using fun i => exists_derivation_over injective (δ i)
  choose D hD using fun i => exists_derivation_over (algebraMap L K).injective (d i)
  let η := (algebraMap L K).comp (algebraMap A L)
  have hη (i a) : D i (η a) = η (δ i a) := by simp only [η, RingHom.comp_apply, hD, hd]
  refine of_derivations hg (η := η) ((algebraMap L K).injective.comp injective) (hW.map η) D (fun i => ?_) fun a =>
    ⟨fun ha => by_contra fun tr => ?_, by rintro ⟨c, rfl⟩ i; rw [RingHom.comp_apply, hη]; simp⟩
  · obtain ⟨ξ, hξ, lifts⟩ := h i
    refine ⟨_, map_mem_degreeLE η hξ, fun w hw => ?_⟩
    convert W.map_mem η (W.map_id ▸ lifts w hw :) using 1
    rw [map_add, map_mul, Series.map_deriv, Series.map_id, add_left_inj]
    exact Series.ext fun _ _ => hη i _
  refine (Horizontal.algebraicIndependent (k := k) D (fun i c => ⟨_, hD i c⟩) (fun c hc => ?_) (u := fun _ : Unit => a)
    (fun i _ => ha i) (algebraicIndependent_unique_type_iff.2 (transcendental_iff_notMem_range.2 tr))).transcendental ()
    (Algebra.IsAlgebraic.isAlgebraic a)
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors A) c
  obtain ⟨c', rfl⟩ := hδ a b (nonZeroDivisors.coe_ne_zero b) fun i => injective <| by
    have : d i c = 0 := by simpa [hD] using hc i
    simp only [map_mul, ← hd, ← e, Derivation.leibniz, this, smul_eq_mul]
    ring
  exact ⟨c', (IsLocalization.map_units L b).mul_right_cancel (by rw [e, Algebra.smul_def, map_mul]; rfl)⟩

omit [IsDomain A] in
theorem Cover.isIsotrivial_of_generic (hg : 2 ≤ g) [Algebra k K] {η : A →ₐ[k] K} (hη : Function.Injective η)
    (hW : (W.map (η : A →+* K)).IsSmooth g) (h : ∀ δ : Derivation k K K, ∃ ξ ∈ degreeLE G n K 2,
      W.Lifts (η : A →+* K) (δ.toLinearMap.toAddMonoidHom.comp (η : A →+* K)) ξ) : W.IsIsotrivial k g := by
  refine of_derivations hg (η := (η : A →+* K)) hη hW (fun δ : Derivation k K K => δ.restrictScalars ℤ) h fun a =>
    ⟨fun ha => by_contra fun tr => ?_, by rintro ⟨c, rfl⟩; simp⟩
  obtain ⟨δ, hδ⟩ := exists_derivation_eq_one (transcendental_iff_notMem_range.2 (η.comp_algebraMap ▸ tr))
  exact one_ne_zero (hδ.symm.trans (ha δ))

theorem Cover.IsSmooth.isIsotrivial_of_finiteType (hg : 2 ≤ g) [Algebra.FiniteType k A] (hW : W.IsSmooth g)
    (h : ∀ δ : Derivation k A A, ∃ ξ ∈ degreeLE G n A 2, W.Lifts (.id A) δ.toLinearMap.toAddMonoidHom ξ) :
    W.IsIsotrivial k g := by
  refine hW.isIsotrivial hg id h fun a b hb hab => by_contra fun ne => ?_
  let L := FractionRing A
  have := Algebra.charZero_of_charZero k L
  have := Algebra.FiniteType.isNoetherianRing k A
  have := Module.finitePresentation_of_finite A Ω[A⁄k]
  obtain ⟨D, hD⟩ := exists_derivation_eq_one (K := k) (x := algebraMap A L a / algebraMap A L b) <|
    transcendental_iff_notMem_range.2 fun ⟨c, hc⟩ => ne ⟨c, IsFractionRing.injective A L <| by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, hc, div_mul_cancel₀ _ (by simpa)]⟩
  obtain ⟨l, s, hl⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule (nonZeroDivisors A)
    (Algebra.linearMap A L) (D.compAlgebraMap A).liftKaehlerDifferential
  have e (a) : algebraMap A L (l.compDer (KaehlerDifferential.D k A) a) = algebraMap A L s * D (algebraMap A L a) := by
    simpa [Submonoid.smul_def, Algebra.smul_def (A := L)] using congr($hl (.D k A a))
  have := congrArg (algebraMap A L) (hab (l.compDer (KaehlerDifferential.D k A)))
  simp only [id, map_mul, e] at this
  rw [Derivation.leibniz_div] at hD
  refine right_ne_zero_of_mul_eq_one hD ((IsLocalization.map_units L s).mul_left_cancel ?_)
  simp only [smul_eq_mul]
  linear_combination this

end MainClauses.AnabelianReciprocity.Forms.Moduli
