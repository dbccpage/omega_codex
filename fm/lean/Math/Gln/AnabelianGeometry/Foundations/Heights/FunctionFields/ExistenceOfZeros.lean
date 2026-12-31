import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.Ultrametric

namespace PadicSections
namespace G
namespace Sa

open B Classical

noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ringAut_pow_algebraMap_eq_pow (s : RingAut F) (p a : ℕ)
    (hs : ∀ c : k, s (algebraMap k F c) = algebraMap k F (c ^ p ^ a)) :
    ∀ (n : ℕ) (c : k), (s ^ n) (algebraMap k F c) = algebraMap k F (c ^ p ^ (a * n)) := by
  intro n
  induction n with
  | zero => intro c; simp
  | succ n ih =>
    intro c
    rw [pow_succ, RingAut.mul_apply, hs, ih, ← pow_mul, ← pow_add, Nat.mul_succ, Nat.add_comm]

theorem ringAut_pow_apply_of_fixed₃ (s : RingAut F) {x : F} (hx : s x = x) : ∀ n : ℕ, (s ^ n) x = x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, RingAut.mul_apply, hx, ih]

theorem mem_place_iff_ringAut_pow_mem (g : RingAut F) (V : HPlace k F) (h : ∀ y, y ∈ V.1 ↔ g y ∈ V.1) :
    ∀ (e : ℕ) (y : F), y ∈ V.1 ↔ (g ^ e) y ∈ V.1 := by
  intro e
  induction e with
  | zero => intro y; simp
  | succ e ih => intro y; rw [pow_succ, RingAut.mul_apply, ← ih, ← h]

theorem pow_pow_eq_self_of_pow_eq_self₇ {c : k} {Q : ℕ} (hc : c ^ Q = c) : ∀ n : ℕ, c ^ Q ^ n = c := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, hc]

def PlaceComapRingAut (g : RingAut F) (hg : ∀ c : k, ∃ c' : k, g (algebraMap k F c) = algebraMap k F c')
    (V : HPlace k F) : HPlace k F :=
  ⟨V.1.comap g.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      obtain ⟨c', hc'⟩ := hg c
      show g (algebraMap k F c) ∈ V.1
      rw [hc']; exact V.2.1 c',
    fun h => V.2.2 (by
      ext z
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hz : g.symm z ∈ V.1.comap g.toRingHom := by rw [h]; trivial
      rw [ValuationSubring.mem_comap] at hz
      simpa using hz)⟩

theorem mem_placeComapRingAut_iff (g : RingAut F) (hg : ∀ c : k, ∃ c' : k, g (algebraMap k F c) = algebraMap k F c')
    (V : HPlace k F) (y : F) : y ∈ (PlaceComapRingAut g hg V).1 ↔ g y ∈ V.1 := by
  show y ∈ V.1.comap g.toRingHom ↔ _
  rw [ValuationSubring.mem_comap]; rfl

theorem finite_places_valuation_lt_one₂ (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) {f : F} (hf : f ≠ 0) :
    {V : HPlace k F | V.1.valuation f < 1}.Finite := by
  refine (ChosenPrincipalDivisor (k := k) f).support.finite_toSet.subset fun V hV => ?_
  have := (valuation_lt_one_iff_placeOrder_pos hu hd V hf).1 hV
  rw [placeOrder_eq_chosenPrincipalDivisor] at this
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  omega

theorem exists_place_valuation_lt_one_of_nonconstant (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (hdeg : ∀ V : HPlace k F, V.deg = 1)
    (h1 : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D ∧ D.deg = 0 ∧ ∀ V, D V = placeOrder₅ k V f)
    (hht : ∀ f : F, ht k f = 0 ↔ f ∈ Set.range (algebraMap k F)) {f : F}
    (hf : f ∉ Set.range (algebraMap k F)) : ∃ V : HPlace k F, V.1.valuation f < 1 := by
  have f0 : f ≠ 0 := fun h => hf ⟨0, by simp [h]⟩
  by_contra hall
  push Not at hall
  have hle : ∀ V, placeOrder₅ k V f ≤ 0 := fun V => by
    by_contra h
    exact absurd ((valuation_lt_one_iff_placeOrder_pos hu hd V f0).2 (by omega)) (not_lt.2 (hall V))
  obtain ⟨D, -, hD0, hDV⟩ := h1 f f0
  rw [deg_eq_sum_support₂ hdeg] at hD0
  have hz : ∀ V ∈ D.support, D V = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun V _ => by rw [hDV]; exact hle V)).1 hD0
  have hall0 : ∀ V, placeOrder₅ k V f = 0 := by
    intro V
    rw [← hDV]
    by_cases hV : V ∈ D.support
    · exact hz V hV
    · simpa using hV
  apply hf
  rw [← hht]
  unfold ht
  simp [hall0]

end

end Sa
end G
end PadicSections
