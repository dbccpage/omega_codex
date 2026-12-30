import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.MinimalRank.Statement
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords

noncomputable section

namespace PadicSections
namespace G
namespace CornerMapPowers

open KummerReductionSourceData HE DigitBackgroundSet WordOperatorStatements TruncatedWittModel

theorem nrm_eq {p : ℕ} [Fact p.Prime] {a b : PadicAlgCl p} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (a - b) b
  have h2 : ‖b‖ ≤ max ‖a - b‖ ‖a‖ := by
    have := IsUltrametricDist.norm_add_le_max (b - a) a
    rw [norm_sub_rev] at this
    simpa using this
  rcases le_total ‖a - b‖ ‖b‖ with h3 | h3
  · rw [max_eq_right h3] at h1
    rcases le_total ‖a - b‖ ‖a‖ with h4 | h4
    · rw [max_eq_right h4] at h2; linarith
    · rw [max_eq_left h4] at h2; linarith
  · linarith

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem wordFamily_mono {Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
    {Sl Sl' : Set (LetterTuple X)} (hS : Sl ⊆ Sl') {B : SourceLatticeEndFamily Md} {Bv : TargetLatticeEndFamily X Mv} (h : FFm Md Mv Sl B Bv) :
    FFm Md Mv Sl' B Bv := by
  intro κ₀
  obtain ⟨u, hu, hS', hw⟩ := h κ₀
  exact ⟨u, hu, fun d hd => hS (hS' d hd), hw⟩

theorem family_mul₂ {Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
    {Sl : Set (LetterTuple X)} {B B' : SourceLatticeEndFamily Md} {Bv Bv' : TargetLatticeEndFamily X Mv}
    (hB : FFm Md Mv Sl B Bv) (hB' : FFm Md Mv Sl B' Bv') :
    FFm Md Mv Sl (fun κ => B κ * B' κ) (fun j κ => Bv j κ * Bv' j κ) := by
  intro κ₀
  obtain ⟨u, hu, hS, hw⟩ := hB κ₀
  obtain ⟨u', -, hS', hw'⟩ := hB' κ₀
  refine ⟨u' ++ u, by simp [hu], fun d hd => ?_, fun κ hκ => ⟨fun x => ?_, fun j x => ?_⟩⟩
  · rcases List.mem_append.1 hd with h | h
    · exact hS' d h
    · exact hS d h
  · show ((B κ (B' κ x) : Md.L κ) : Md.A κ) = _
    rw [(hw κ hκ).1, (hw' κ hκ).1, WordOperatorAppend.tw_append]; rfl
  · show ((Bv j κ (Bv' j κ x) : Mv.L κ) : Mv.A κ) = _
    rw [(hw κ hκ).2, (hw' κ hκ).2, List.map_append, WordOperatorAppend.tw_append]; rfl

theorem wordFamily_pow {Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
    {Sl : Set (LetterTuple X)} {B : SourceLatticeEndFamily Md} {Bv : TargetLatticeEndFamily X Mv}
    (hB : FFm Md Mv Sl B Bv) : ∀ i, 1 ≤ i →
    FFm Md Mv Sl (fun κ => B κ ^ i) (fun j κ => Bv j κ ^ i) := by
  intro i hi
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simpa using hB
    · have := family_mul₂ (ih h0) hB
      simpa [pow_succ] using this

section eg
variable {W : Type} [CommRing W] {pw : W} {Sg : Type}

theorem cornerMap_coe (Md : Model W pw Sg) (κ : ℕ) (e g e' : Md.L κ →ₗ[PowerQuotientRing W pw κ] Md.L κ)
    (x : LinearMap.range e') : ((IdempotentCornerMaps.cornerMap Md κ e g e' x : LinearMap.range e) : Md.L κ) = e (g x) :=
  rfl

theorem cornerMap_mul (Md : Model W pw Sg) (κ : ℕ) (e g1 g2 : Md.L κ →ₗ[PowerQuotientRing W pw κ] Md.L κ)
    (h : e * g2 = g2) :
    IdempotentCornerMaps.cornerMap Md κ e (g1 * g2) e = IdempotentCornerMaps.cornerMap Md κ e g1 e * IdempotentCornerMaps.cornerMap Md κ e g2 e := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  rw [Module.End.mul_apply, cornerMap_coe, cornerMap_coe, cornerMap_coe]
  have := congrArg (fun f => f (x : Md.L κ)) h
  simp only [Module.End.mul_apply] at this
  rw [Module.End.mul_apply, this]

theorem cornerMap_pow (Md : Model W pw Sg) (κ : ℕ) (e g : Md.L κ →ₗ[PowerQuotientRing W pw κ] Md.L κ)
    (he : e * e = e) (h : e * g = g) (m : ℕ) :
    IdempotentCornerMaps.cornerMap Md κ e (g ^ m) e = (IdempotentCornerMaps.cornerMap Md κ e g e) ^ m := by
  have hg : ∀ y, e (g y) = g y := fun y => by
    have := congrArg (fun f => f y) h; simpa using this
  have hr : ∀ x : LinearMap.range e, e (x : Md.L κ) = x := by
    rintro ⟨x, y, rfl⟩
    have := congrArg (fun f => f y) he; simpa using this
  have key : ∀ m (x : LinearMap.range e),
      ((((IdempotentCornerMaps.cornerMap Md κ e g e) ^ m) x : LinearMap.range e) : Md.L κ) = (g ^ m) (x : Md.L κ) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, cornerMap_coe, ih, hg, pow_succ', Module.End.mul_apply]
  apply LinearMap.ext; intro x; apply Subtype.ext
  rw [cornerMap_coe, key]
  rcases m with _ | m
  · simpa using hr x
  · rw [pow_succ', Module.End.mul_apply, hg]

end eg

end CornerMapPowers
end G
end PadicSections
