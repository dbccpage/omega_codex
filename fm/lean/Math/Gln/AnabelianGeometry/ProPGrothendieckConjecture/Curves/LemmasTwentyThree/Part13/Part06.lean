import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField PowerSeries IsLocalRing ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F]
theorem c1_abs {x : F} (t : Transcendental (Qb p) x) (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) {R : ValuationSubring F} (G : SurfaceActionWeightCriterion.LiesOverGaussPoint (unitBallValuationSubring₂ p) x R) :
    ∃ w : AbsoluteValue F ℝ, IsNonarchimedean w ∧ (∀ c : Qb p, w (algebraMap _ F c) = ‖c‖) ∧ ∀ z, w z ≤ 1 ↔ z ∈ R := by
  obtain ⟨-, -, h2⟩ := (MarkedExtensions₂.M.gaussPoints_holds (Qb p) F x t (unitBallValuationSubring₂ p)).2 R G
  have ex : ∀ z, ∃ a, R.valuation z = R.valuation (algebraMap (Qb p) F a) := fun z => by
    by_cases o : z = 0
    · exact ⟨0, by simp [o]⟩
    obtain ⟨a, e⟩ := h2 z (al.1 z) o
    exact ⟨a⁻¹, by rw [map_inv₀, map_inv₀]; exact eq_inv_of_mul_eq_one_right (by rwa [← map_mul])⟩
  have le : ∀ a b : Qb p, R.valuation (algebraMap _ F a) ≤ R.valuation (algebraMap _ F b) ↔ ‖a‖ ≤ ‖b‖ := fun a b => by
    by_cases o : b = 0
    · simp [o]
    rw [← div_le_one (norm_pos_iff.2 o), ← norm_div, ← mem_unitBallValuationSubring_iff, ← G.1, ← R.valuation_le_one_iff, map_div₀, map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using o)]
  choose c hc using ex
  have l2 : ∀ a b, ‖c a‖ ≤ ‖c b‖ ↔ R.valuation a ≤ R.valuation b := fun a b => by rw [← le, ← hc, ← hc]
  have eq : ∀ z a, R.valuation z = R.valuation (algebraMap (Qb p) F a) → ‖c z‖ = ‖a‖ := fun z a e => le_antisymm ((le _ _).1 ((hc z).symm.trans e).le) ((le _ _).1 ((hc z).symm.trans e).ge)
  have na : ∀ a b, ‖c (a + b)‖ ≤ max ‖c a‖ ‖c b‖ := fun a b => by simp [l2]
  have o1 : ‖c 1‖ = 1 := (eq 1 1 (by simp)).trans norm_one
  refine ⟨⟨⟨fun z => ‖c z‖, fun a b => (eq _ (c a * c b) (by rw [map_mul, map_mul, map_mul, ← hc, ← hc])).trans (norm_mul _ _)⟩, fun _ => norm_nonneg _,
    fun z => by simpa using (congrArg (· = 0) (hc z)).symm.to_iff, fun a b => (na a b).trans (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))⟩, na, fun a => eq _ a rfl, fun z => ?_⟩
  change ‖c z‖ ≤ 1 ↔ _
  rw [← o1, l2, map_one, R.valuation_le_one_iff]
theorem c1_ring {s : F} (A : Subring F) (φ : A →+* (Qb p)⟦X⟧) (hc : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ A) (hC : ∀ (a : A) c, a.1 = algebraMap _ _ c → φ a = C c) (hs : s ∈ A)
    (hX : φ ⟨s, hs⟩ = X) (bd : ∀ (a : A) n, ‖coeff n (φ a)‖ ≤ 1) {ϖ : Qb p} (ϖ0 : ϖ ≠ 0) (ϖ1 : ‖ϖ‖ ≤ 1) {x : F} (hx : ϖ • x = s) :
    ∃ R : ValuationSubring F, SurfaceActionWeightCriterion.LiesOverGaussPoint (unitBallValuationSubring₂ p) x R ∧ ∀ a ∈ A, a ∈ R := by
  let m : (unitBallValuationSubring₂ p)⟦X⟧ →+* (Qb p)⟦X⟧ := map (unitBallValuationSubring₂ p).subtype
  have mi : Function.Injective m := map_injective _ Subtype.val_injective
  have rC : ∀ d : Qb p, rescale ϖ (C d) = C d := fun d => by ext n; rw [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]
  let cA : unitBallValuationSubring₂ p → A := fun d => ⟨algebraMap _ F d.1, hc _ d.2⟩
  have cφ : ∀ d, φ (cA d) = C d.1 := fun d => hC _ _ rfl
  let G : Subring (F × (unitBallValuationSubring₂ p)⟦X⟧) :=
    { carrier := {z | ∃ (d : unitBallValuationSubring₂ p) (a : A), d ≠ 0 ∧ a.1 = d.1 • z.1 ∧ rescale ϖ (φ a) = C d.1 * m z.2}
      mul_mem' := fun {y z} ⟨d, a, o, u, w⟩ ⟨d', a', o', u', w'⟩ => ⟨d * d', a * a', mul_ne_zero o o', by
        simp only [Subring.coe_mul, u, u', Prod.fst_mul, smul_mul_smul_comm]; rfl, by
        simp only [map_mul, w, w', Prod.snd_mul]
        rw [show ((d * d' : unitBallValuationSubring₂ p) : Qb p) = d.1 * d'.1 from rfl, map_mul]; ring⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp, by simp⟩
      add_mem' := fun {y z} ⟨d, a, o, u, w⟩ ⟨d', a', o', u', w'⟩ => ⟨d * d', cA d' * a + cA d * a', mul_ne_zero o o', by
        simp only [Subring.coe_mul, Subring.coe_add, u, u', Prod.fst_add, cA, Algebra.smul_def]
        rw [show ((d * d' : unitBallValuationSubring₂ p) : Qb p) = d.1 * d'.1 from rfl, map_mul]; ring, by
        simp only [map_mul, map_add, w, w', Prod.snd_add, cφ, rC]
        rw [show ((d * d' : unitBallValuationSubring₂ p) : Qb p) = d.1 * d'.1 from rfl, map_mul]; ring⟩
      zero_mem' := ⟨1, 0, one_ne_zero, by simp, by simp⟩
      neg_mem' := fun {z} ⟨d, a, o, u, w⟩ => ⟨d, -a, o, by simp [u], by simp [w]⟩ }
  let π₁ : G →+* F := (RingHom.fst _ _).comp G.subtype
  let π₂ : G →+* (ResidueField (unitBallValuationSubring₂ p))⟦X⟧ := (map (residue (unitBallValuationSubring₂ p))).comp ((RingHom.snd _ _).comp G.subtype)
  let P := RingHom.ker π₂
  have : P.IsPrime := RingHom.ker_isPrime _
  have u : ∀ y : P.primeCompl, IsUnit (π₁ y) := fun y => Ne.isUnit fun e => y.2 (by
    obtain ⟨d, a, o, u, w⟩ := y.1.2
    have a0 : a = 0 := Subtype.ext (by rw [u, show y.1.1.1 = 0 from e, smul_zero]; rfl)
    rw [a0, map_zero, map_zero] at w
    have : y.1.1.2 = 0 := mi ((mul_eq_zero.1 w.symm).resolve_left (by simpa using fun k : d.1 = 0 => o (Subtype.ext k)) |>.trans (map_zero m).symm)
    show π₂ y.1 = 0
    simp only [π₂, RingHom.comp_apply]
    rw [show (RingHom.snd F (unitBallValuationSubring₂ p)⟦X⟧) (G.subtype y.1) = 0 from this, map_zero])
  obtain ⟨R, mR, l⟩ := exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime P) u)
  have k : ∀ z : G, R.valuation (π₁ z) = 1 ↔ z ∉ P := fun z => by
    rw [← IsLocalization.lift_eq (S := Localization.AtPrime P) u]
    exact (R.valuation_eq_one_iff ⟨_, mR _⟩).symm.trans ((isUnit_map_iff (RingHom.codRestrict _ R.toSubring mR) _).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ P z))
  have iR : ∀ z : G, π₁ z ∈ R := fun z => by
    have := mR (algebraMap _ _ z)
    rwa [IsLocalization.lift_eq] at this
  have gc : ∀ d : unitBallValuationSubring₂ p, (algebraMap _ F d.1, C d) ∈ G := fun d => ⟨1, cA d, one_ne_zero, by simp [cA], by rw [cφ, rC]; simp [m]⟩
  have gx : (x, (X : (unitBallValuationSubring₂ p)⟦X⟧)) ∈ G := ⟨⟨ϖ, ϖ1⟩, ⟨s, hs⟩, fun e => ϖ0 (congrArg Subtype.val e), hx.symm, by rw [hX, rescale_X]; simp [m]⟩
  refine ⟨R, ⟨fun a => ⟨fun h => by_contra fun n => ?_, fun h => iR ⟨_, gc ⟨a, h⟩⟩⟩, fun a h => ?_⟩, fun a h => ?_⟩
  · have i := ((unitBallValuationSubring₂ p).mem_or_inv_mem a).resolve_left n
    have := (k ⟨_, gc ⟨_, i⟩⟩).1 (by
      rw [show π₁ _ = algebraMap (Qb p) F a⁻¹ from rfl, NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉]
      exact ⟨by simpa using fun e : a = 0 => n (e ▸ (unitBallValuationSubring₂ p).zero_mem), iR ⟨_, gc ⟨_, i⟩⟩, by simpa using h⟩)
    refine this (RingHom.mem_ker.2 ?_)
    change map (residue (unitBallValuationSubring₂ p)) (C (⟨a⁻¹, i⟩ : unitBallValuationSubring₂ p)) = 0
    rw [map_C, map_eq_zero_iff (C : _ →+* (ResidueField (unitBallValuationSubring₂ p))⟦X⟧) C_injective, residue_eq_zero_iff, (unitBallValuationSubring₂ p).valuation_lt_one_iff, ← (unitBallValuationSubring₂ p).mem_nonunits_iff, (unitBallValuationSubring₂ p).mem_nonunits_iff_or]
    exact .inr (by simpa using n)
  · have := (k ⟨_, G.sub_mem gx (gc ⟨a, h⟩)⟩).2 fun e => by
      have := congrArg (coeff 1) (show map (residue (unitBallValuationSubring₂ p)) (X - C ⟨a, h⟩) = 0 from e)
      simp at this
    exact this
  · refine iR ⟨(a, PowerSeries.mk fun n => ⟨ϖ ^ n * coeff n (φ ⟨a, h⟩), ?_⟩), 1, ⟨a, h⟩, one_ne_zero, by simp, ?_⟩
    · rw [mem_unitBallValuationSubring_iff, norm_mul, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ϖ1) (norm_nonneg _) (bd _ n)
    · ext n
      simp [m, coeff_rescale]
end ProPGrothendieck.CurveTowers.W
