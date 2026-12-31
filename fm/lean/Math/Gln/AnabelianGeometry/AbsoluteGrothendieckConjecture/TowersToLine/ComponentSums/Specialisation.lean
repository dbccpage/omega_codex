import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.ComponentSums.ClassPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.SpecialisationHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

namespace AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isAlgebraicOverSubfield_iff_isAlgebraic {CC : Type} [Field CC] {K : Subfield CC} {s : CC} : isAlgebraicOverSubfield K s ↔ IsAlgebraic K s := by
  constructor
  · rintro ⟨q, hq0, hqK, hqs⟩
    have hl : q ∈ Polynomial.lifts (algebraMap K CC) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨q.coeff n, hqK n⟩, rfl⟩
    obtain ⟨q', hq'⟩ := hl
    replace hq' : q'.map (algebraMap K CC) = q := hq'
    refine ⟨q', ?_, ?_⟩
    · rintro rfl; apply hq0; rw [← hq', Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq', hqs]
  · rintro ⟨q', hq0, hqs⟩
    refine ⟨q'.map (algebraMap K CC), ?_, fun n => ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (algebraMap K CC).injective).2 hq0
    · rw [Polynomial.coeff_map]; exact (q'.coeff n).2
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def, hqs]

theorem isAlgebraicOverSubfield_iff_mem_algebraicClosure {CC : Type} [Field CC] {K : Subfield CC} {s : CC} :
    isAlgebraicOverSubfield K s ↔ s ∈ algebraicClosure K CC := by
  rw [mem_algebraicClosure_iff, isAlgebraicOverSubfield_iff_isAlgebraic]

theorem isAlgebraicOverSubfield_div {CC : Type} [Field CC] {K : Subfield CC} {a b : CC} (ha : isAlgebraicOverSubfield K a) (hb : isAlgebraicOverSubfield K b) :
    isAlgebraicOverSubfield K (a / b) := by
  rw [isAlgebraicOverSubfield_iff_mem_algebraicClosure] at *
  exact div_mem ha hb

theorem isAlgebraicOverSubfield_of_genOver {n : ℕ} (G : GaussField₂ p n) {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x F) {a : G.CC} (ha : a ∈ L) : isAlgebraicOverSubfield G.FF a := by
  rw [isAlgebraicOverSubfield_iff_mem_algebraicClosure]
  have hx : isAlgebraicOverSubfield G.FF x := ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩
  rw [isAlgebraicOverSubfield_iff_mem_algebraicClosure] at hx
  rw [hL.2.2.2.2] at ha
  refine (Subfield.closure_le (t := (algebraicClosure G.FF G.CC).toSubfield)).mpr ?_ ha
  rintro s (hs | hs)
  · exact (algebraicClosure G.FF G.CC).algebraMap_mem ⟨s, hs⟩
  · rw [Set.mem_singleton_iff.mp hs]
    exact hx

theorem exists_ratio_notMem_constants_of_trdeg_eq_one {n : ℕ} (G : GaussField₂ p n) {m : ℕ} (y : Fin m → G.CC) (htr : Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1) :
    ∃ j i, y j / y i ∉ G.C' := by
  by_contra hc
  push Not at hc
  have hle : L0.Rat p y ≤ ⊥ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨j, i, rfl⟩
    obtain ⟨a, ha⟩ := (G.memIffMemRangeEmbedding _).mp (hc j i)
    exact IntermediateField.mem_bot.mpr ⟨a, ha⟩
  have halg : Algebra.IsAlgebraic ℂ_[p] (L0.Rat p y) := ⟨fun r => by
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp (hle r.2)
    have : r = algebraMap ℂ_[p] (L0.Rat p y) a := Subtype.ext ha.symm
    rw [this]
    exact isAlgebraic_algebraMap a⟩
  rw [trdeg_eq_zero] at htr
  exact zero_ne_one htr

theorem transcendental_of_notMem_constants {n : ℕ} (G : GaussField₂ p n) (R : IntermediateField ℂ_[p] G.CC) (u : R) (hu : (u : G.CC) ∉ G.C') :
    Transcendental ℂ_[p] u := by
  intro ha
  have hi : IsIntegral ℂ_[p] u := ha.isIntegral
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible ℂ_[p] (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ_[p] u h1
  apply hu
  rw [← hc]
  exact (G.memIffMemRangeEmbedding _).mpr ⟨c, rfl⟩

theorem ratioField_fg {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {m : ℕ} (y : Fin m → Ω) : (L0.Rat p y).FG := by
  classical
  refine ⟨Finset.univ.image fun jk : Fin m × Fin m => y jk.1 / y jk.2, ?_⟩
  unfold L0.Rat
  congr 1
  ext r
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, Prod.exists, Set.mem_setOf_eq]
  exact ⟨fun ⟨j, k, h⟩ => ⟨j, k, h.symm⟩, fun ⟨j, k, h⟩ => ⟨j, k, h.symm⟩⟩

theorem div_mem_ratioField {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {m : ℕ} (y : Fin m → Ω) (j k : Fin m) :
    y j / y k ∈ L0.Rat p y := IntermediateField.subset_adjoin _ _ ⟨j, k, rfl⟩

theorem spec_smul_right_iff {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ_[p] Ω] [Algebra ℂ_[p] Ω'] {m : ℕ}
    (y : Fin m → Ω) (y' : Fin m → Ω') {c : Ω'} (hc : c ≠ 0) : Spec p y (c • y') ↔ Spec p y y' := by
  have e : c • y' = fun j => y' j * c := funext fun j => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  constructor
  · intro h k f hf h0
    have := h k f hf h0
    rw [e, KY.aeval_mul_const_of_isHomogeneous y' c hf] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hc)
  · intro h k f hf h0
    rw [e, KY.aeval_mul_const_of_isHomogeneous y' c hf, h k f hf h0, zero_mul]

theorem spec_smul_left_iff {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ_[p] Ω] [Algebra ℂ_[p] Ω'] {m : ℕ}
    (y : Fin m → Ω) (y' : Fin m → Ω') {c : Ω} (hc : c ≠ 0) : Spec p (c • y) y' ↔ Spec p y y' := by
  have e : c • y = fun j => y j * c := funext fun j => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  constructor
  · intro h k f hf h0
    refine h k f hf ?_
    rw [e, KY.aeval_mul_const_of_isHomogeneous y c hf, h0, zero_mul]
  · intro h k f hf h0
    rw [e, KY.aeval_mul_const_of_isHomogeneous y c hf] at h0
    exact h k f hf ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hc))

theorem spec_refl₂ {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {m : ℕ} (y : Fin m → Ω) : Spec p y y :=
  fun _ _ _ h => h

theorem spec_trans₂ {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {m : ℕ} {y y' y'' : Fin m → Ω}
    (h : Spec p y y') (h' : Spec p y' y'') : Spec p y y'' :=
  fun k f hf h0 => h' k f hf (h k f hf h0)

theorem exists_sum_rankOne_eq_of_mem_line {α K : Type} [Field K] {m : ℕ} (s : Finset α) (a : α → K) (w : α → Fin m → K) (v : Fin m → K)
    (hw : ∀ x ∈ s, ∃ c : K, w x = c • v) : ∃ Kc : K, ∀ j k, ∑ x ∈ s, a x * (w x j * w x k) = Kc * (v j * v k) := by
  choose! c hc using hw
  refine ⟨∑ x ∈ s, a x * c x ^ 2, fun j k => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hc x hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring
end
end AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
