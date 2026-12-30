import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Closure
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.SatakeAtPlace
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TwistVanishing
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem base_change_of_components : RankinSelbergForAll → PointsAreDegreeOnePlaces → B1 → B2 → B3 → BaseChangeForAll := by
  intro hR hP h1 h2 h3 l _ ka K _ _ _ C _ S j sq h hl hs k A hA
  obtain ⟨T, hT⟩ := exists_finset_places_mem_iff (ka := ka) h.2.2.2.2.1
  obtain ⟨b, hb, H⟩ := h1 l ka K C S j sq h hl hs k A T hT hA
  refine ⟨b + 1, fun e he hbe ta tc td tf => ?_⟩
  obtain ⟨X, hX, rfl, -⟩ := (hP ka K C S T h hT).2.1 e he.pos
  obtain ⟨A', cA, hB⟩ := H X hX ((Nat.Prime.coprime_iff_not_dvd he).2 fun t => by have := Nat.le_of_dvd hb t; omega)
  obtain ⟨C', hp, hf, h'⟩ := (h2 l ka K C S j sq h hl hs X ta T hT hX tc td tf).1
  obtain ⟨χ, cχ, q⟩ := h3 l ka K C S j sq h hl hs X ta T hT hX tc td tf
  replace q := q A A' hB
  have : Fact C'.p.Prime := ⟨h'.1⟩
  have hs1 : (sq ^ X.n) ^ 2 = ((C'.p ^ C'.f : ℕ) : PadicAlgCl l) := by
    rw [← pow_mul, mul_comm, pow_mul, hs, hp, hf, pow_mul]; push_cast; rfl
  obtain ⟨-, r2, r3, -⟩ := hR l X.kb X.L C' _ j _ h' (hp ▸ hl) hs1
  obtain ⟨B, B', L, -, -, r4⟩ := r3 _ _ A' χ cA cχ
  have pos : ∀ m, 1 ≤ X.n * m → 1 ≤ m := fun m hm => Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  by_cases ex : ∃ V : P X.kb X.L, V.1 ∉ {V : ValuationSubring X.L | V.comap (algebraMap K X.L) ∈ S}
  swap
  · refine ⟨0, 0, Or.inl rfl, ?_⟩
    rintro _ hn ⟨m, rfl⟩
    rw [(q m (pos m hn)).1, sub_self, Sat.sn]
    exact finsum_eq_zero_of_forall_eq_zero fun V => by rw [finsum_eq_if, if_neg fun t => ex ⟨V, t.1⟩]
  refine ⟨B, B', (Multiset.empty_or_exists_mem B').imp_right ?_, ?_⟩
  · rintro ⟨β, hβ⟩
    have t := (r4 (β / (sq ^ X.n) ^ 2)).1 (by rwa [mul_div_cancel₀ _ (by rw [hs1]; exact Nat.cast_ne_zero.2 (pow_ne_zero _ h'.1.ne_zero))])
    obtain ⟨V, hV⟩ := ex
    have k0 := congrArg Multiset.card (t V hV)
    rw [Sat.tw, Multiset.card_map, cusp_satake_card cA hV, cusp_satake_card cχ hV] at k0
    refine ⟨by omega, β / (sq ^ X.n) ^ 2, ?_⟩
    rintro _ hn ⟨m, rfl⟩ z hz
    obtain ⟨W, hW, hd, e⟩ := (q m (pos m hn)).2 z hz
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 (cusp_satake_card cχ hW)
    have a0 := ((r2 _ χ cχ W hW).1 a (by simp [ha])).2
    rw [e, Nat.mul_div_cancel_left _ he.pos]
    simp only [Sat.mul, Sat.inv, t W hW, Sat.tw, ha, psm, Multiset.map_singleton, Multiset.singleton_bind, Multiset.sum_singleton, mul_inv_cancel_right₀ a0]
    rw [← pow_mul, Nat.mul_div_cancel' hd]
  · rintro _ hn ⟨m, rfl⟩
    rw [(q m (pos m hn)).1, L.2 m (pos m hn), Nat.mul_div_cancel_left _ he.pos]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
