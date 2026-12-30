import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.SubfieldDerivation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem iterate_char_derivation_leibniz {R : Type} [Field R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (S : Subfield R) (δ : R → R) (hd : DerOn S δ) (x y : R) (hx : x ∈ S) (hy : y ∈ S) :
    δ^[p] (x * y) = x * δ^[p] y + y * δ^[p] x := by
  set X : S := ⟨x, hx⟩
  set Y : S := ⟨y, hy⟩
  have hS : (SubfieldDerivationOfFunction S δ hd)^[p] (X * Y) = X * (SubfieldDerivationOfFunction S δ hd)^[p] Y + (SubfieldDerivationOfFunction S δ hd)^[p] X * Y := by
    rw [derivation_iterate_mul_leibniz₂ (SubfieldDerivationOfFunction S δ hd) p X Y, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_eq_add (0 : ℕ) p (hp.out.ne_zero.symm)]
    · simp
    · intro c hc hc0
      rw [Finset.mem_range] at hc
      have hdv : p ∣ p.choose c := hp.out.dvd_choose_self hc0.1 (by omega)
      simp only
      rw [nsmul_eq_mul, (show ((p.choose c : ℕ) : S) = 0 from Subtype.ext (by simpa using (CharP.cast_eq_zero_iff R p _).2 hdv)), zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have h2 := congrArg (fun z : S => (z : R)) hS
  simp only [Subfield.coe_add, Subfield.coe_mul, coe_subfieldDerivation_iterate S δ hd] at h2
  have h3 : δ^[p] (x * y) = x * δ^[p] y + δ^[p] x * y := h2
  rw [h3]; ring

theorem liftIteratePEqZero_of_ka0 (hKa : KodairaSpencerStatement) : LiftIteratePEqZero := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L D δ hDer hLf hδt hDp f hf
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have hd := hLf.1
  have hmem : ∀ (n : ℕ) (x : C.F), x ∈ C.FunctionSubfieldOver L → δ^[n] x ∈ C.FunctionSubfieldOver L := by
    intro n x hx
    rw [← coe_subfieldDerivation_iterate _ δ hd n ⟨x, hx⟩]
    exact ((SubfieldDerivationOfFunction _ δ hd)^[n] ⟨x, hx⟩).2
  have hadd : ∀ (n : ℕ) (x y : C.F), x ∈ C.FunctionSubfieldOver L → y ∈ C.FunctionSubfieldOver L →
      δ^[n] (x + y) = δ^[n] x + δ^[n] y := by
    intro n x y hx hy
    have e := congrArg (fun z : C.FunctionSubfieldOver L => (z : C.F))
      (iterate_map_add (SubfieldDerivationOfFunction _ δ hd) n ⟨x, hx⟩ ⟨y, hy⟩)
    simp only [Subfield.coe_add, coe_subfieldDerivation_iterate _ δ hd] at e
    exact e
  have hzero : ∀ n : ℕ, δ^[n] 0 = 0 := by
    intro n
    have e := coe_subfieldDerivation_iterate _ δ hd n 0
    simp only [iterate_map_zero, ZeroMemClass.coe_zero] at e
    exact e.symm
  have hderp : DerOn (C.FunctionSubfieldOver L) (δ^[p]) := fun a ha b hb =>
    ⟨hmem p a ha, hadd p a b ha hb, iterate_char_derivation_leibniz p _ δ hd a b ha hb⟩
  have hconst : ∀ (n : ℕ) (a : Ω), a ∈ L →
      δ^[n] (algebraMap Ω C.F a) = algebraMap Ω C.F (D^[n] a) ∧ D^[n] a ∈ L := by
    intro n
    induction n with
    | zero => intro a ha; exact ⟨rfl, ha⟩
    | succ n ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := ih a ha
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, hLf.2 _ h2]
      exact ⟨rfl, (hDer _ h2 _ h2).1⟩
  have hLfp : IsDerivationLiftToFunctions C L (fun _ => 0) (δ^[p]) :=
    ⟨hderp, fun a ha => by rw [(hconst p a ha).1, hDp a ha, map_zero]⟩
  have hLf0 : IsDerivationLiftToFunctions C L (fun _ => 0) (fun _ => 0) :=
    ⟨fun a _ b _ => ⟨(C.FunctionSubfieldOver L).zero_mem, by simp, by simp⟩, fun a _ => by simp⟩
  have hDer0 : DerOn L.toSubfield (fun _ : Ω => (0 : Ω)) :=
    fun a _ b _ => ⟨L.toSubfield.zero_mem, by simp, by simp⟩
  have hK := (hKa p K k Ω hp hU C hC Δ L (fun _ => 0) hDer0).2.2.1 _ _ hLf0 hLfp f hf
  have ht : δ^[p] Δ.t₀ = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
    rw [hm, Function.iterate_succ_apply, hδt, hzero]
  rw [ht] at hK
  simpa using hK

end PadicSections.G.Mv
