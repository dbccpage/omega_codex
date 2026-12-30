import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.FixedPointExistence
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.Statements
noncomputable section
open Classical
namespace PadicSections.G.ResidueMapToTilt
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions PadicSections.G.SharpMapEstimates PadicSections.G.TiltFrobeniusLifting

section S
variable {l : ℕ} [hl : Fact l.Prime] {B : Type} [Field B] [CharP B l] {O : ValuationSubring B}
  {sh : B →*₀ ℂ_[l]} {θ₀ : WittVector l O →+* ℂ_[l]} {k : FinitePadicSubfield l}

def P (sh : B →*₀ ℂ_[l]) (q : ℕ) (c : ℂ_[l]) (b : O) : Prop := b ^ q = b ∧ ‖sh (b : B) - c‖ < 1

variable (hT : IsTiltOf O sh θ₀) (f : ℕ) (hf : 0 < f) (hq : ∀ a ∈ k.1, ‖a‖ ≤ 1 → ‖a ^ (l ^ f) - a‖ < 1)

include hT hf hq in
theorem ex (c : LocalFieldIntegerSubring k) : ∃ b : O, P sh (l ^ f) ((c : k.1) : ℂ_[l]) b :=
  exist hT k f hf _ (c : k.1).2 c.2 (hq _ (c : k.1).2 c.2)

include hT hf in
theorem un (c : ℂ_[l]) (b b' : O) (h : P sh (l ^ f) c b) (h' : P sh (l ^ f) c b') : b = b' :=
  uniq hT f hf b b' h.1 h'.1 c h.2 h'.2

def r0 (c : LocalFieldIntegerSubring k) : O := (ex hT f hf hq c).choose

theorem r0P (c : LocalFieldIntegerSubring k) : P sh (l ^ f) ((c : k.1) : ℂ_[l]) (r0 hT f hf hq c) := (ex hT f hf hq c).choose_spec

theorem hl1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.out.one_lt)

include hT in
theorem residueRelation_add (c c' : ℂ_[l]) (b b' : O) (h : P sh (l ^ f) c b) (h' : P sh (l ^ f) c' b') : P sh (l ^ f) (c + c') (b + b') := by
  have := PadicSections.G.TiltIntegersPerfect.valuationSubring_charP₂ (l := l) O
  refine ⟨by rw [add_pow_char_pow, h.1, h'.1], ?_⟩
  have hs := norm_sharp_add_sub_le hT b b'
  have e : sh ((b + b' : O) : B) - (c + c') = (sh ((b + b' : O) : B) - (sh b + sh b')) + ((sh (b : B) - c) + (sh (b' : B) - c')) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt hs hl1) ?_)
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h.2 h'.2)

include hT in
theorem Pmul (c c' : ℂ_[l]) (hc' : ‖c'‖ ≤ 1) (b b' : O) (h : P sh (l ^ f) c b) (h' : P sh (l ^ f) c' b') :
    P sh (l ^ f) (c * c') (b * b') := by
  refine ⟨by rw [mul_pow, h.1, h'.1], ?_⟩
  have e : sh ((b * b' : O) : B) - c * c' = sh (b : B) * (sh (b' : B) - c') + (sh (b : B) - c) * c' := by
    push_cast; rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]
    calc ‖sh (b : B)‖ * ‖sh (b' : B) - c'‖ ≤ 1 * ‖sh (b' : B) - c'‖ :=
          mul_le_mul_of_nonneg_right (norm_sharp_le_one hT b) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h'.2
  · rw [norm_mul]
    calc ‖sh (b : B) - c‖ * ‖c'‖ ≤ ‖sh (b : B) - c‖ * 1 := mul_le_mul_of_nonneg_left hc' (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h.2

def rho : LocalFieldIntegerSubring k →+* O where
  toFun := r0 hT f hf hq
  map_one' := (un hT f hf _ _ _ (r0P hT f hf hq 1) ⟨one_pow _, by simp⟩)
  map_mul' x y := (un hT f hf _ _ _ (r0P hT f hf hq (x * y))
    (by
      have := Pmul hT f _ _ y.2 _ _ (r0P hT f hf hq x) (r0P hT f hf hq y)
      simpa using this))
  map_zero' := (un hT f hf _ _ _ (r0P hT f hf hq 0) ⟨zero_pow (by have := hl.out.pos; positivity), by simp⟩)
  map_add' x y := (un hT f hf _ _ _ (r0P hT f hf hq (x + y))
    (by
      have := residueRelation_add hT f _ _ _ _ (r0P hT f hf hq x) (r0P hT f hf hq y)
      simpa using this))

theorem rhoP (c : LocalFieldIntegerSubring k) : P sh (l ^ f) ((c : k.1) : ℂ_[l]) (rho hT f hf hq c) := r0P hT f hf hq c

theorem rho_eq (c : LocalFieldIntegerSubring k) (b : O) (h : P sh (l ^ f) ((c : k.1) : ℂ_[l]) b) : rho hT f hf hq c = b :=
  un hT f hf _ _ _ (rhoP hT f hf hq c) h
end S
end PadicSections.G.ResidueMapToTilt
