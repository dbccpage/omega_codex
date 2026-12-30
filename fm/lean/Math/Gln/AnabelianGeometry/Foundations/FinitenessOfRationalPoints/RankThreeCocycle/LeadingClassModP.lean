import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.NormalFormElement

namespace PadicSections
namespace B
namespace DigitInduction

open BracketStrictness

section Lead
variable {p : ℕ} [Fact p.Prime] {w₁ : ℕ} {Λ : WeightedWordData p w₁}

theorem lead_add (hl : LeadingClassProperties) (n : ℕ) {A B : WordCombination₃ Λ.E} (hA : A ∈ Fil p Λ.wt n)
    (hB : B ∈ Fil p Λ.wt n) : lead p Λ.wt n (A + B) = lead p Λ.wt n A + lead p Λ.wt n B :=
  (hl p w₁ Λ n).2.1 A hA B hB

theorem lead_sub (hl : LeadingClassProperties) (n : ℕ) {A B : WordCombination₃ Λ.E} (hA : A ∈ Fil p Λ.wt n)
    (hB : B ∈ Fil p Λ.wt n) : lead p Λ.wt n (A - B) = lead p Λ.wt n A - lead p Λ.wt n B := by
  have := lead_add hl n hB (AddSubgroup.sub_mem _ hA hB)
  rw [add_sub_cancel] at this
  rw [this]; abel

theorem lead_eq (hl : LeadingClassProperties) (n : ℕ) {A B : WordCombination₃ Λ.E} (hA : A ∈ Fil p Λ.wt n)
    (hB : B ∈ Fil p Λ.wt n) (hAB : A - B ∈ Fil p Λ.wt (n + 1)) :
    lead p Λ.wt n A = lead p Λ.wt n B := by
  have h0 := ((hl p w₁ Λ n).1 (A - B) (AddSubgroup.sub_mem _ hA hB)).2 hAB
  rw [lead_sub hl n hA hB] at h0
  exact sub_eq_zero.1 h0

theorem lead_zero (hl : LeadingClassProperties) (n : ℕ) : lead p Λ.wt n (0 : WordCombination₃ Λ.E) = 0 :=
  ((hl p w₁ Λ n).1 0 (AddSubgroup.zero_mem _)).2 (AddSubgroup.zero_mem _)

end Lead

theorem cast_eq {p : ℕ} (r : ℕ) (hr : 1 ≤ r) (x y : ℤ) (h : (p : ℤ) ^ r ∣ x - y) :
    (x : ZMod p) = (y : ZMod p) := by
  have h1 : (p : ℤ) ∣ x - y := (dvd_pow_self (p : ℤ) (by omega)).trans h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) p).2 h1
  push_cast at this
  exact sub_eq_zero.1 this

theorem cast_ne {p : ℕ} (x : ℤ) : (x : ZMod p) ≠ 0 ↔ ¬ (p : ℤ) ∣ x := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

section A0
variable {p : ℕ} [Fact p.Prime] {w₁ r : ℕ} {Λ : WeightedWordData p w₁} {δ : WordDerivationPair Λ r}

theorem a0_dvd {i i₁ : ℕ} (hδ : CConst δ i i₁) (hir : i + 1 ≤ r) (b : Fin 2 → ℤ)
    (h : ∀ e e', (p : ℤ) ^ r ∣ ∑ k, b k * δ.A k e e') : (p : ℤ) ∣ b 0 := by
  by_contra hb
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 (Fact.out)
  have hprim : Prim p (Pi.single 0 1) := ⟨0, by simpa using hp.not_dvd_one⟩
  obtain ⟨e, he⟩ := hδ.A0 _ hprim
  have hAu : LetterImage Λ.x (δ.A 0) (Pi.single 0 1) e = δ.A 0 e (Λ.x 0) := by
    simp [LetterImage, Fin.sum_univ_three, Pi.single_apply]
  rw [hAu] at he
  have h1 := (pow_dvd_pow (p : ℤ) hir).trans (h e (Λ.x 0))
  rw [Fin.sum_univ_two] at h1
  have h2 : (p : ℤ) ^ (i + 1) ∣ b 0 * δ.A 0 e (Λ.x 0) := by
    have := dvd_sub h1 (dvd_mul_of_dvd_right (hδ.A1 e (Λ.x 0)) (b 1))
    rwa [add_sub_cancel_right] at this
  exact he ((coprime_pow (i + 1) (b 0) hb).dvd_of_dvd_mul_left h2)

end A0

section Tests
variable {p : ℕ} [Fact p.Prime] {w₁ r v j : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F]
  {Φ : WordSymbolFiltration Λ r F} {δ : WordDerivationPair Λ r} {G : Type} [Group G] {α : G →* MulAut F}

def vectorModP (s : PencilAction Φ δ v j G α) (g : G) : Fin 3 → ZMod p := fun k => (s.u g k : ZMod p)

theorem ubar_mul_eq_add (s : PencilAction Φ δ v j G α) (hr : 1 ≤ r) (g h : G) :
    vectorModP s (g * h) = vectorModP s g + vectorModP s h := by
  funext k
  simp only [vectorModP, Pi.add_apply]
  rw [cast_eq r hr (s.u (g * h) k) (s.u g k + s.u h k) (by
    have := s.u_mul g h k; rwa [sub_sub] at this)]
  push_cast; rfl

theorem a0_mul {i i₁ : ℕ} (s : PencilAction Φ δ v j G α) (hδ : CConst δ i i₁) (hir : i + 1 ≤ r)
    (g h : G) : (s.a (g * h) 0 : ZMod p) = s.a g 0 + s.a h 0 := by
  have := a0_dvd hδ hir (fun k => s.a (g * h) k - s.a g k - s.a h k) (s.a_mul g h)
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 this
  push_cast at h2
  linear_combination h2

theorem test_of (s : PencilAction Φ δ v j G α) (g : G) :
    s.Test g ↔ vectorModP s g ≠ 0 ∧ (s.a g 0 : ZMod p) ≠ 0 := by
  unfold PencilAction.Test Prim
  rw [cast_ne]
  constructor
  · rintro ⟨⟨k, hk⟩, ha⟩
    refine ⟨fun h0 => hk ?_, ha⟩
    have := congrFun h0 k
    simp only [vectorModP, Pi.zero_apply] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 this
  · rintro ⟨hu, ha⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
    exact ⟨⟨k, (cast_ne _).1 (by simpa [vectorModP] using hk)⟩, ha⟩

end Tests

end DigitInduction
end B
end PadicSections
