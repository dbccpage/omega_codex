import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.FrobeniusOnBase
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.ResidueFieldAlgClosed
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.RankOne

noncomputable section
open Classical

namespace PadicSections.G.FunctionFieldLanglands.ArcValuationRing

open PadicSections.G.FunctionFieldLanglands.RankOneNormInvariance PadicSections.G.FunctionFieldLanglands.FrobeniusOnBase

variable (F : Type) [Field F] (K : Type) [Field K] [Algebra K (LaurentSeriesAlgClosure F)]

def ι : AlgebraicClosure K →ₐ[K] LaurentSeriesAlgClosure F := IsAlgClosed.lift

def O : ValuationSubring (AlgebraicClosure K) := (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F)).comap (ι F K).toRingHom

variable {F K}

theorem mem_O (y : AlgebraicClosure K) : y ∈ O F K ↔ ‖ι F K y‖ ≤ 1 := Iff.rfl

theorem ι_inj : Function.Injective (ι F K) := (ι F K).toRingHom.injective

theorem val_lt (y : AlgebraicClosure K) (hy : y ∈ O F K) :
    (O F K).valuation y < 1 ↔ ‖ι F K y‖ < 1 :=
  PadicSections.G.FunctionFieldLanglands.RankOneValuationNorm.val_lt_one_iff _ (fun x => ‖ι F K x‖) (fun x => mem_O x)
    (fun x y => by simp [norm_mul]) (fun x hx => norm_pos_iff.2 (fun h => hx (ι_inj (F := F) (K := K) (by simpa using h))))
    (by simp) y hy

theorem max_iff (b : O F K) : b ∈ IsLocalRing.maximalIdeal (O F K) ↔ ‖ι F K b‖ < 1 := by
  rw [ValuationSubring.valuation_lt_one_iff]
  exact val_lt _ b.2

theorem rank_one : ∀ x : O F K, x ≠ 0 → ∀ y ∈ IsLocalRing.maximalIdeal (O F K),
    ∃ n : ℕ, y ^ n ∈ Ideal.span {x} :=
  PadicSections.G.FunctionFieldLanglands.RankOneValuationNorm.rank_one _ (fun x => ‖ι F K x‖) (fun x => mem_O x)
    (fun x y => by simp [norm_mul]) (fun x hx => norm_pos_iff.2 (fun h => hx (ι_inj (F := F) (K := K) (by simpa using h))))
    (by simp)

theorem ne_top (k : K) (hk : k ≠ 0) (hlt : ‖algebraMap K (LaurentSeriesAlgClosure F) k‖ < 1) : O F K ≠ ⊤ := by
  intro h
  have hmem : (algebraMap K (AlgebraicClosure K) k)⁻¹ ∈ O F K := by rw [h]; trivial
  rw [mem_O, map_inv₀, (ι F K).commutes, norm_inv] at hmem
  have hpos : 0 < ‖algebraMap K (LaurentSeriesAlgClosure F) k‖ := norm_pos_iff.2 (by
    rw [map_ne_zero_iff _ (algebraMap K (LaurentSeriesAlgClosure F)).injective]; exact hk)
  have := (one_le_inv₀ hpos).2 hlt.le
  linarith [(one_lt_inv₀ hpos).2 hlt]

section res

theorem charP_closure_embedding_field (F : Type) [Field F] (p : ℕ) [CharP F p] : CharP (LaurentSeriesAlgClosure F) p :=
  charP_of_injective_algebraMap (algebraMap F (LaurentSeriesAlgClosure F)).injective p

theorem charP_K (F K : Type) [Field F] [Field K] [Algebra K (LaurentSeriesAlgClosure F)] (p : ℕ) [CharP F p] :
    CharP K p :=
  haveI := charP_closure_embedding_field F p
  (Algebra.charP_iff K (LaurentSeriesAlgClosure F) p).2 inferInstance

theorem charP_algebraicClosure_of_algebra (F K : Type) [Field F] [Field K] [Algebra K (LaurentSeriesAlgClosure F)] (p : ℕ) [CharP F p] :
    CharP (AlgebraicClosure K) p :=
  haveI := charP_K F K p
  charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p

theorem charP_res {E : Type} [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    (B : ValuationSubring E) : CharP (IsLocalRing.ResidueField B) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have h0 : (p : B) = 0 := Subtype.ext (by rw [SubringClass.coe_natCast]; exact CharP.cast_eq_zero E p)
  rw [← map_natCast (IsLocalRing.residue B), h0, map_zero]

theorem norm_F (c : F) : ‖algebraMap F (LaurentSeriesAlgClosure F) c‖ ≤ 1 := by
  rw [alg_C, norm_alg]; exact norm_coe_le _

theorem resid_alg_K (p : ℕ) [hp : Fact p.Prime] [CharP F p] [Finite F]
    [Algebra (ZMod p) (IsLocalRing.ResidueField (O F K))] :
    ∀ r : IsLocalRing.ResidueField (O F K), IsAlgebraic (ZMod p) r := by
  haveI := charP_closure_embedding_field F p
  haveI := charP_res p (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F))
  letI : Algebra (ZMod p) (IsLocalRing.ResidueField (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F))) :=
    ZMod.algebra _ p
  intro r
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
  let ιO : O F K →+* (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F)) :=
    { toFun := fun b => ⟨ι F K b, b.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  have hloc : IsLocalRing.maximalIdeal (O F K) ≤
      (IsLocalRing.maximalIdeal (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F))).comap ιO := by
    intro b hb
    rw [Ideal.mem_comap, mem_max_iff]
    exact (max_iff b).1 hb
  let h : IsLocalRing.ResidueField (O F K) →+* IsLocalRing.ResidueField (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F)) :=
    Ideal.quotientMap _ ιO hloc
  have hcomm : ∀ c : ZMod p, h (algebraMap (ZMod p) _ c) = algebraMap (ZMod p) _ c := fun c =>
    congrArg (fun f : ZMod p →+* _ => f c) (Subsingleton.elim (h.comp (algebraMap _ _)) _)
  let hZ : IsLocalRing.ResidueField (O F K) →ₐ[ZMod p]
      IsLocalRing.ResidueField (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F)) :=
    { toRingHom := h, commutes' := hcomm }
  rw [← isAlgebraic_algHom_iff hZ h.injective]
  have hw : ‖ι F K y‖ ≤ 1 := y.2
  obtain ⟨q, hq0, hq⟩ := resid_alg (ι F K y) hw
  let φF : F →+* (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F)) :=
    { toFun := fun c => ⟨algebraMap F (LaurentSeriesAlgClosure F) c, norm_F c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  letI : Algebra F (IsLocalRing.ResidueField (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F))) :=
    ((IsLocalRing.residue _).comp φF).toAlgebra
  haveI : CharP F p := inferInstance
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  haveI : IsScalarTower (ZMod p) F (IsLocalRing.ResidueField (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F))) :=
    IsScalarTower.of_algebraMap_eq (fun c => congrArg (fun f : ZMod p →+* _ => f c)
      (Subsingleton.elim (algebraMap (ZMod p) (IsLocalRing.ResidueField (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F))))
        ((algebraMap F _).comp (algebraMap (ZMod p) F))))
  haveI : Algebra.IsAlgebraic (ZMod p) F := Algebra.IsIntegral.isAlgebraic
  apply IsAlgebraic.restrictScalars (R := ZMod p) (S := F)
  refine ⟨q, hq0, ?_⟩
  have e1 : hZ (IsLocalRing.residue (O F K) y) =
      IsLocalRing.residue (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F)) ⟨ι F K y, hw⟩ := rfl
  rw [e1, Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, ← Polynomial.hom_eval₂]
  rw [IsLocalRing.residue_eq_zero_iff, mem_max_iff]
  convert hq using 2
  rw [Polynomial.aeval_def]
  exact Polynomial.hom_eval₂ q φF (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F)).subtype _
end res

end PadicSections.G.FunctionFieldLanglands.ArcValuationRing
