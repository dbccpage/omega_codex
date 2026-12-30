import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Statements
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Gauss
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Differentials

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise
open PowerSeries (coeff)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y : X.Cover} {v z : ValuationSubring X.Ω} {f : X.Ω}

structure ResidueDisc (Y : X.Cover) (v z : ValuationSubring X.Ω) where
  ring : Subring X.Ω
  coord : X.Ω
  place : ValuationSubring (SpecialFibre X Y v)
  isEtale : X.IsEtale Y
  isPadic : X.IsPadic v
  isParameter : IsParameter z coord
  coord_mem : coord ∈ ring
  mem_iff : ∀ {f}, f ∈ ring ↔ f ∈ Y ⊔ X.geometric ∧ f ∈ z ∧ ∀ i, ‖coeff i (expansion z coord f)‖ ≤ 1
  gauss : ∀ w, IsGaussPoint isParameter w → w ∈ X.fibre (Y ⊔ X.geometric) v
  fraction : ∀ f ∈ Y ⊔ X.geometric, ∃ a ∈ ring, ∃ b ∈ ring, f = a / b
  mem_of_pow_mem : ∀ f ∈ Y ⊔ X.geometric, ∀ n ≠ 0, f ^ n ∈ ring → f ∈ ring
  normalize : ∀ s ∈ X.universalCover, s ≠ 0 → ∀ n ≠ 0, s ^ n ∈ Y ⊔ X.geometric →
    ∃ f ∈ Y ⊔ X.geometric, (s * f) ^ n ∈ ring ∧ s * f - 1 ∈ z.nonunits
  apply_mem : ∀ σ ∈ Y.fixingSubgroup, σ • z = z → ∀ f ∈ ring, σ f ∈ ring
  isPlace : IsPlace (primeClosure (SpecialFibre X Y v)) place
  residue_mem : ∀ f : integers X Y v, (f.1 : X.Ω) ∈ ring → IsLocalRing.residue _ f ∈ place
  residue_coord : ∀ f : integers X Y v, (f.1 : X.Ω) = coord → IsLocalRing.residue _ f ∈ place.nonunits

structure HasResidueDiscs (Y : X.Cover) (v : ValuationSubring X.Ω) : Prop where
  nonempty : ∀ z : ValuationSubring X.Ω, IsPlace X.k z → Nonempty (ResidueDisc Y v z)
  surjective : ∀ P : ValuationSubring (SpecialFibre X Y v), IsPlace (primeClosure (SpecialFibre X Y v)) P →
    ∃ (z : ValuationSubring X.Ω) (D : ResidueDisc Y v z), D.place = P

theorem charP_primeClosure (Y : X.Cover) (hv : X.IsPadic v) :
    CharP (primeClosure (SpecialFibre X Y v)) p := by
  have : CharP (SpecialFibre X Y v) p := by
    rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (IsLocalRing.residue _),
      IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff,
      ValuationSubring.mem_nonunits_iff_or]
    simpa [ValuationSubring.mem_nonunits_iff_or] using hv.natCast_mem_nonunits.2 (dvd_refl p)
  exact (algebraMap _ (SpecialFibre X Y v)).charP Subtype.val_injective p

theorem isAlgClosed_primeClosure (Y : X.Cover) (hv : X.IsPadic v) :
    IsAlgClosed (primeClosure (SpecialFibre X Y v)) := by
  have key (R : Type) [Field R] [CharP (primeClosure R) p]
      (h : ∀ P : Polynomial ℤ, P.Monic → P.degree ≠ 0 → ∃ x : R, P.eval₂ (Int.castRingHom R) x = 0) :
      IsAlgClosed (primeClosure R) := by
    have : CharP R p := charP_of_injective_algebraMap' (primeClosure R) p
    refine (IsAlgClosure.of_exists_root (F := (⊥ : Subfield R)) fun P hP hi => ?_).isAlgClosed
    obtain ⟨Q, rfl, hd, hQ⟩ := Polynomial.lifts_and_degree_eq_and_monic
      (Polynomial.mem_lifts_of_surjective (f := Int.castRingHom (⊥ : Subfield R))
        (fun a => ((mem_bot_iff_intCast p R).1 a.2).imp fun n hn => Subtype.ext hn) P) hP
    obtain ⟨x, hx⟩ := h Q hQ (hd ▸ (Polynomial.degree_pos_of_irreducible hi).ne')
    have hx' : (Q.map (Int.castRingHom (⊥ : Subfield R))).aeval x = 0 := by
      rwa [Polynomial.aeval_def, Polynomial.eval₂_map, RingHom.eq_intCast' (RingHom.comp _ _)]
    exact ⟨⟨x, _, hP, hx'⟩, Subtype.ext ((IntermediateField.aeval_coe _ _ _).symm.trans hx')⟩
  have := charP_primeClosure Y hv
  refine key _ fun P hP hd => ?_
  have hom {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
      φ (P.eval₂ (Int.castRingHom A) a) = P.eval₂ (Int.castRingHom B) (φ a) := by
    rw [Polynomial.hom_eval₂, RingHom.eq_intCast' (φ.comp _)]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (Int.castRingHom X.Ω)
    Int.cast_injective P hd
  have hi : IsIntegral ℤ x := ⟨P, hP, hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hi.tower_top (A := v))
  let a : integers X Y v := ⟨⟨y, le_sup_right (a := Y)
    (mem_geometric_of_isAlgebraic (hi.tower_top (A := X.k)).isAlgebraic)⟩, y.2⟩
  have ha : P.eval₂ (Int.castRingHom _) a = 0 := Subtype.ext <| Subtype.ext <|
    (hom ((algebraMap _ X.Ω).comp (integers X Y v).subtype) a).trans hx
  exact ⟨IsLocalRing.residue _ a, by rw [← hom, ha, map_zero]⟩

theorem residue_integers_eq_zero {a : integers X Y v} :
    IsLocalRing.residue _ a = 0 ↔ (a.1 : X.Ω) ∈ v.nonunits := by
  rw [IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or]
  exact or_congr_left Subtype.ext_iff

theorem residue_integers_eq {a b : integers X Y v} (h : (a.1 : X.Ω) - b.1 ∈ v.nonunits) :
    IsLocalRing.residue _ a = IsLocalRing.residue _ b := by
  rw [← sub_eq_zero, ← RingHom.map_sub]
  exact residue_integers_eq_zero.2 h

namespace ResidueDisc
variable (D : ResidueDisc Y v z)

theorem mem_cover (hf : f ∈ D.ring) : f ∈ Y ⊔ X.geometric := (D.mem_iff.1 hf).1

theorem norm_coeff_le (hf : f ∈ D.ring) (i : ℕ) : ‖coeff i (expansion z D.coord f)‖ ≤ 1 :=
  (D.mem_iff.1 hf).2.2 i

theorem mem_germs (hf : f ∈ D.ring) : f ∈ germs z :=
  ⟨sup_le D.isEtale.le X.geometric_le_universalCover (D.mem_cover hf), (D.mem_iff.1 hf).2.1⟩

theorem mem_bounded (hf : f ∈ D.ring) : f ∈ D.isParameter.bounded :=
  ⟨D.mem_germs hf, 1, D.norm_coeff_le hf⟩

theorem mem_closure_bounded (hf : f ∈ Y ⊔ X.geometric) :
    f ∈ Subfield.closure (D.isParameter.bounded : Set X.Ω) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := D.fraction f hf
  exact div_mem (Subfield.subset_closure (D.mem_bounded ha)) (Subfield.subset_closure (D.mem_bounded hb))

theorem valuation_le_iff_of_isGaussPoint {w : ValuationSubring X.Ω} (hw : IsGaussPoint D.isParameter w)
    {f' : X.Ω} (hf : f ∈ Y ⊔ X.geometric) (hf' : f' ∈ Y ⊔ X.geometric) :
    v.valuation f ≤ v.valuation f' ↔ w.valuation f ≤ w.valuation f' := by
  obtain ⟨σ, hσ, rfl⟩ := mem_fibre_iff_smul.1 (D.gauss w hw)
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  rw [← valuation_smul_le_iff (σ := σ) (v := v), hσ f hf, hσ f' hf']

theorem mem_valuationSubring (hf : f ∈ D.ring) : f ∈ v := by
  obtain ⟨w, hw⟩ := D.isParameter.exists_isGaussPoint
  exact (D.gauss w hw f (D.mem_cover hf)).1 ((hw.mem_iff (D.mem_bounded hf)).2 (D.norm_coeff_le hf))

theorem constant_mul_mem {a : X.Ω} (ha : IsAlgebraic X.k a) (hf : f ∈ D.ring) (h : a * f ∈ v) :
    a * f ∈ D.ring := by
  obtain ⟨w, hw⟩ := D.isParameter.exists_isGaussPoint
  have hb : a * f ∈ D.isParameter.bounded :=
    mul_mem (D.isParameter.constant_mem_bounded ⟨a, mem_algebraicClosure_iff.2 ha⟩) (D.mem_bounded hf)
  have hY : a * f ∈ Y ⊔ X.geometric :=
    mul_mem (le_sup_right (a := Y) (mem_geometric_of_isAlgebraic ha)) (D.mem_cover hf)
  exact D.mem_iff.2 ⟨hY, hb.1.2, (hw.mem_iff hb).1 ((D.gauss w hw _ hY).2 h)⟩

theorem inv_mem (hf : f ∈ D.ring) (h : f - 1 ∈ z.nonunits) : f⁻¹ ∈ D.ring := by
  have h₁ : z.valuation f = 1 := by simpa using z.valuation.map_one_add_of_lt h
  have h₀ : f ≠ 0 := by rintro rfl; simp at h₁
  have hg : f⁻¹ ∈ germs z :=
    ⟨X.universalCover.inv_mem (D.mem_germs hf).1, (z.valuation_le_one_iff _).1 (by simp [h₁])⟩
  refine D.mem_iff.2 ⟨IntermediateField.inv_mem _ (D.mem_cover hf), hg.2,
    norm_coeff_le_one_of_mul_eq_one (D.norm_coeff_le hf) ?_ ?_⟩
  · rw [constantCoeff_expansion, value_eq D.isParameter.isPlace (a := 1) h, map_one]
  · rw [← D.isParameter.expansion_mul (D.mem_germs hf) hg, mul_inv_cancel₀ h₀, D.isParameter.expansion_one]

theorem derivation_mem (hf : f ∈ D.ring) : derivation D.coord f ∈ D.ring := by
  refine D.mem_iff.2 ⟨Forms.derivation_mem (D.mem_cover D.coord_mem) (D.mem_cover hf),
    (D.isParameter.derivation_mem_germs (D.mem_germs hf)).2, fun i => ?_⟩
  rw [expansion_derivation]
  exact (norm_coeff_derivative_le_succ _ i).trans (D.norm_coeff_le hf _)

include D in
theorem exists_valuation_eq (hf : f ∈ Y ⊔ X.geometric) :
    ∃ a : X.constants, v.valuation f = v.valuation a := by
  have key {f : X.Ω} (hf : f ∈ D.ring) : ∃ a : X.constants, v.valuation f = v.valuation a := by
    obtain ⟨w, hw⟩ := D.isParameter.exists_isGaussPoint
    obtain ⟨i, hi⟩ := (hw.isGreatest f (D.mem_bounded hf)).1
    have ha := le_sup_right (a := Y)
      (mem_geometric_of_isAlgebraic (mem_algebraicClosure_iff.1 (taylorCoeff z D.coord f i).2))
    exact ⟨_, le_antisymm ((D.valuation_le_iff_of_isGaussPoint hw (D.mem_cover hf) ha).2 hi.ge)
      ((D.valuation_le_iff_of_isGaussPoint hw ha (D.mem_cover hf)).2 hi.le)⟩
  obtain ⟨f₁, h₁, f₂, h₂, rfl⟩ := D.fraction f hf
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (key h₁) (key h₂)
  exact ⟨a / b, by rw [map_div₀, ha, hb, ← map_div₀]; rfl⟩

theorem valuation_derivation_le (hf : f ∈ Y ⊔ X.geometric) :
    v.valuation (derivation D.coord f) ≤ v.valuation f := by
  obtain ⟨w, hw⟩ := D.isParameter.exists_isGaussPoint
  exact (D.valuation_le_iff_of_isGaussPoint hw (Forms.derivation_mem (D.mem_cover D.coord_mem) hf) hf).2
    (hw.valuation_derivation_le (D.mem_closure_bounded hf))

theorem logDerivative_mem (hf : f ∈ Y ⊔ X.geometric) : logDerivative D.coord f ∈ v := by
  rw [← v.valuation_le_one_iff, logDerivative, map_div₀]
  exact div_le_one_of_le₀ (D.valuation_derivation_le hf) zero_le

def integralCoord : integers X Y v :=
  ⟨⟨D.coord, D.mem_cover D.coord_mem⟩, D.mem_valuationSubring D.coord_mem⟩

def reducedForm (a : integers X Y v) : Ω[SpecialFibre X Y v⁄primeClosure (SpecialFibre X Y v)] :=
  IsLocalRing.residue _ a • KaehlerDifferential.D _ _ (IsLocalRing.residue _ D.integralCoord)

def integralDerivation (f : integers X Y v) : integers X Y v :=
  ⟨⟨derivation D.coord f.1, Forms.derivation_mem (D.mem_cover D.coord_mem) f.1.2⟩,
    v.mem_of_valuation_le_one _ ((D.valuation_derivation_le f.1.2).trans
      ((v.valuation_le_one_iff _).2 f.2))⟩

theorem exists_reducedDerivation :
    ∃ d : Derivation (primeClosure (SpecialFibre X Y v)) (SpecialFibre X Y v) (SpecialFibre X Y v),
      d (IsLocalRing.residue _ D.integralCoord) = 1 ∧
      ∀ f, d (IsLocalRing.residue _ f) = IsLocalRing.residue _ (D.integralDerivation f) := by
  have := charP_primeClosure Y D.isPadic
  have := isAlgClosed_primeClosure Y D.isPadic
  obtain ⟨d, hd⟩ := exists_derivation_of_surjective (primeClosure (SpecialFibre X Y v)) p
    (IsLocalRing.residue (integers X Y v)) IsLocalRing.residue_surjective D.integralDerivation
    (fun a b => Subtype.ext (Subtype.ext ((derivation D.coord).map_add a.1 b.1)))
    (fun a b => Subtype.ext (Subtype.ext ((derivation D.coord).leibniz a.1 b.1)))
    (fun a h => residue_integers_eq_zero.2 <| v.mem_nonunits_iff.2 <|
      (D.valuation_derivation_le a.1.2).trans_lt (v.mem_nonunits_iff.1 (residue_integers_eq_zero.1 h)))
  have h₁ : D.integralDerivation D.integralCoord = 1 :=
    Subtype.ext (Subtype.ext (derivation_self D.isParameter.transcendental))
  exact ⟨d, by rw [hd, h₁, RingHom.map_one], hd⟩

theorem reducedForm_eq_zero {a : integers X Y v} : D.reducedForm a = 0 ↔ (a.1 : X.Ω) ∈ v.nonunits := by
  obtain ⟨d, h₁, -⟩ := D.exists_reducedDerivation
  exact (smul_D_eq_zero h₁).trans residue_integers_eq_zero

theorem reducedForm_derivation {g : ℕ} (hY : IsGoodAt X Y v g) {f a : integers X Y v}
    (h : (a.1 : X.Ω) = derivation D.coord f.1) :
    D.reducedForm a = KaehlerDifferential.D _ _ (IsLocalRing.residue _ f) := by
  have := isAlgClosed_primeClosure Y D.isPadic
  obtain ⟨d, h₁, hd⟩ := D.exists_reducedDerivation
  obtain rfl : a = D.integralDerivation f := Subtype.ext (Subtype.ext h)
  exact smul_D_eq_D hY.isCurve h₁ (hd f)

theorem reducedForm_surjective {g : ℕ} (hY : IsGoodAt X Y v g) : Function.Surjective D.reducedForm := by
  have := isAlgClosed_primeClosure Y D.isPadic
  obtain ⟨d, h₁, -⟩ := D.exists_reducedDerivation
  intro ω
  obtain ⟨a, ha⟩ := exists_smul_D_eq hY.isCurve h₁ ω
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective a
  exact ⟨b, ha⟩

end ResidueDisc

end MainClauses.AnabelianReciprocity.PadicSection.Forms
