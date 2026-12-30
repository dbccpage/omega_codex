import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.LocalOrder

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem neg_add_single_apply_of_ne {D : HDiv k F} {x V : HPlace k F} (h : V ≠ x) :
    (-(D + Finsupp.single x 1) : HDiv k F) V = (-D) V := by
  simp [Finsupp.single_apply, Ne.symm h]

theorem neg_neg_add_single_apply {D : HDiv k F} {x : HPlace k F} :
    -((-(D + Finsupp.single x 1) : HDiv k F) x) = D x + 1 := by
  simp

theorem neg_add_single_apply_le {D : HDiv k F} {x : HPlace k F} :
    ∀ V, (-(D + Finsupp.single x 1) : HDiv k F) V ≤ (-D) V := by
  intro V
  classical
  have h0 : (0 : ℤ) ≤ (Finsupp.single x (1 : ℤ)) V := by
    rw [Finsupp.single_apply]
    split_ifs <;> omega
  simp only [Finsupp.neg_apply, Finsupp.add_apply]
  omega

theorem hasOrderGeOn_add_single_of_notMem {S' : Set (HPlace k F)} {D : HDiv k F} {x : HPlace k F} (hx' : x ∉ S') {b : F}
    (hb : HasOrderGeOn S' (-D) b) : HasOrderGeOn S' (-(D + Finsupp.single x 1)) b := by
  intro V t hV ht
  have hne : V ≠ x := fun h => hx' (h ▸ hV)
  rw [neg_add_single_apply_of_ne hne]
  exact hb V t hV ht

theorem eq_zero_of_hasOrderGeOn_cover [IsAlgClosed k] (hF : IsFunField k F) {S S' : Set (HPlace k F)}
    (hcov : ∀ V, V ∈ S ∨ V ∈ S') {D : HDiv k F} (hD : 0 < D.deg) (o : F)
    (h1 : HasOrderGeOn S (-D) o) (h2 : HasOrderGeOn S' (-D) o) : o = 0 := by
  have hin : InL (-D) o := by
    intro V t ht
    rcases hcov V with h | h
    · exact h1 V t h ht
    · exact h2 V t h ht
  have hbot := LSp_eq_bot_of_deg_neg₂ hF (X := -D) (by rw [divisor_deg_neg₂]; omega)
  have := mem_LSp_iff_inL.2 hin
  rw [hbot] at this
  exact (Submodule.mem_bot k).1 this

section
variable {M : HDiv k F → Submodule k F} {S S' : Set (HPlace k F)}
  (hM : ∀ E f, f ∈ M E ↔ ∃ a b, HasOrderGeOn S E a ∧ HasOrderGeOn S' E b ∧ a + b = f)
include hM

theorem mul_frobenius_pow_mem_localSubmodule (p al : ℕ) (hp : p.Prime) [CharP F p] {D E : HDiv k F} {H : F}
    (hH : InL ((((p ^ al : ℕ) : ℤ) - 1) • D) H) (hDE : ∀ V, D V ≤ E V) {f : F} (hf : f ∈ M (-E)) :
    H * f ^ (p ^ al) ∈ M (-E) := by
  haveI := Fact.mk hp
  obtain ⟨a, b, ha, hb, rfl⟩ := (hM _ _).1 hf
  have hq : 1 ≤ p ^ al := Nat.one_le_pow _ _ hp.pos
  refine (hM _ _).2 ⟨H * a ^ (p ^ al), H * b ^ (p ^ al), hasOrderGeOn_mul_pow hq hH hDE ha,
    hasOrderGeOn_mul_pow hq hH hDE hb, ?_⟩
  rw [add_pow_char_pow, mul_add]

theorem exists_hasOrderGeOn_sub_mem_add_single {D : HDiv k F} {x : HPlace k F} (hx' : x ∉ S') {f : F} (hf : f ∈ M (-D)) :
    ∃ a, HasOrderGeOn S (-D) a ∧ f - a ∈ M (-(D + Finsupp.single x 1)) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := (hM _ _).1 hf
  exact ⟨a, ha, (hM _ _).2 ⟨0, b, hasOrderGeOn_zero, hasOrderGeOn_add_single_of_notMem hx' hb, by ring⟩⟩

theorem mul_pow_mem_add_single_of_not_hasPoleOrderAt {D : HDiv k F} {x : HPlace k F} {H a : F} {q : ℕ} (hq : 1 ≤ q)
    (hH : InL (((q : ℤ) - 1) • D) H) (hP : ¬ HasPoleOrderAt x H (((q : ℤ) - 1) * D x))
    (ha : HasOrderGeOn S (-D) a) : H * a ^ q ∈ M (-(D + Finsupp.single x 1)) := by
  unfold HasPoleOrderAt at hP
  push_neg at hP
  obtain ⟨u, hu, hne⟩ := hP
  have h1 := hH x u hu
  simp only [Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 := valuation_le_zpow_succ_of_lt hu (lt_of_le_of_ne h1 hne)
  have h4 := hasOrderGeOn_mul_pow hq hH (fun V => le_refl (D V)) ha
  refine (hM _ _).2 ⟨H * a ^ q, 0, ?_, hasOrderGeOn_zero, add_zero _⟩
  intro V t hV ht
  by_cases hVx : V = x
  · subst hVx
    rw [neg_neg_add_single_apply, valuation_uniformizer_eq ht hu, map_mul, map_pow]
    have h3 := ha V u hV hu
    rw [Finsupp.neg_apply, neg_neg] at h3
    have hv0 := Voc_unif_ne_zero V hu
    calc V.1.valuation H * V.1.valuation a ^ q
        ≤ V.1.valuation u ^ (-(((q : ℤ) - 1) * D V) + 1) * (V.1.valuation u ^ (D V)) ^ q :=
          mul_le_mul' h2 (pow_le_pow_left' h3 q)
      _ = V.1.valuation u ^ (D V + 1) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hv0]
          congr 1
          ring
  · rw [neg_add_single_apply_of_ne hVx]
    exact h4 V t hV ht

theorem mem_add_single_of_mul_pow_mem {D : HDiv k F} {x : HPlace k F} (hx : x ∈ S)
    (hL : ∀ o, HasOrderGeOn S (-D) o → HasOrderGeOn S' (-D) o → o = 0) {u : F} (hu : IsUnif x u)
    {H a : F} {q : ℕ} (hq : 1 ≤ q) (hH : InL (((q : ℤ) - 1) • D) H)
    (hP : HasPoleOrderAt x H (((q : ℤ) - 1) * D x)) (ha : HasOrderGeOn S (-D) a)
    (hm : H * a ^ q ∈ M (-(D + Finsupp.single x 1))) : a ∈ M (-(D + Finsupp.single x 1)) := by
  obtain ⟨r, o, hr, ho, hro⟩ := (hM _ _).1 hm
  have h4 := hasOrderGeOn_mul_pow hq hH (fun V => le_refl (D V)) ha
  have hoe : o = H * a ^ q - r := by rw [← hro]; ring
  have hoS : HasOrderGeOn S (-D) o := by
    rw [hoe]
    exact hasOrderGeOn_sub h4 (hasOrderGeOn_mono neg_add_single_apply_le hr)
  have ho0 : o = 0 := hL o hoS (hasOrderGeOn_mono neg_add_single_apply_le ho)
  rw [ho0, add_zero] at hro
  have hv0 := Voc_unif_ne_zero x hu
  have hrx := hr x u hx hu
  rw [hro, neg_neg_add_single_apply, map_mul, map_pow, hP u hu] at hrx
  have hax : x.1.valuation a ≤ x.1.valuation u ^ (D x + 1) := by
    by_contra hc
    push_neg at hc
    have h5 : x.1.valuation u ^ (D x) ≤ x.1.valuation a := by
      by_contra h6
      push_neg at h6
      exact absurd (valuation_le_zpow_succ_of_lt hu h6) (not_le.2 hc)
    have h7 : x.1.valuation u ^ (-(((q : ℤ) - 1) * D x)) * (x.1.valuation u ^ (D x)) ^ q ≤
        x.1.valuation u ^ (D x + 1) := (mul_le_mul' le_rfl (pow_le_pow_left' h5 q)).trans hrx
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hv0] at h7
    have h8 : -(((q : ℤ) - 1) * D x) + D x * (q : ℤ) = D x := by ring
    rw [h8] at h7
    exact absurd h7 (not_le.2 (zpow_lt_zpow_right_of_lt_one₀ (zero_lt_iff.2 hv0) hu.1 (by omega)))
  refine (hM _ _).2 ⟨a, 0, ?_, hasOrderGeOn_zero, add_zero _⟩
  intro V t hV ht
  by_cases hVx : V = x
  · subst hVx
    rw [neg_neg_add_single_apply, valuation_uniformizer_eq ht hu]
    exact hax
  · rw [neg_add_single_apply_of_ne hVx]
    exact ha V t hV ht

end

end G
end PadicSections
