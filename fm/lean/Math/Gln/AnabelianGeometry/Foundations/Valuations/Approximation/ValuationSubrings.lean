import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.ApproximationStatement

noncomputable section

namespace PadicSections
namespace G

theorem valuation_lt_one_iff_of_ne_zero {F : Type} [Field F] (A : ValuationSubring F) {a : F} (ha : a ≠ 0) :
    A.valuation a < 1 ↔ a ∈ A ∧ a⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
  have h0 : A.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  constructor
  · intro h
    refine ⟨h.le, fun h' => ?_⟩
    have := (inv_le_one₀ (zero_lt_iff.2 h0)).1 h'
    exact absurd h (not_lt.2 this)
  · rintro ⟨h1, h2⟩
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exact absurd (by rw [h, inv_one]) h2

theorem valuation_lt_one_congr₂ {F : Type} [Field F] (A B : ValuationSubring F) {a : F}
    (h1 : a ∈ A ↔ a ∈ B) (h2 : a⁻¹ ∈ A ↔ a⁻¹ ∈ B) :
    A.valuation a < 1 ↔ B.valuation a < 1 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [valuation_lt_one_iff_of_ne_zero A ha, valuation_lt_one_iff_of_ne_zero B ha, h1, h2]

theorem comap_valuation_lt_one_iff₁₅ {F F' : Type} [Field F] [Field F'] (A : ValuationSubring F') (f : F →+* F')
    (a : F) : (A.comap f).valuation a < 1 ↔ A.valuation (f a) < 1 := by
  by_cases ha : a = 0
  · simp [ha]
  have hfa : f a ≠ 0 := (map_ne_zero f).2 ha
  rw [valuation_lt_one_iff_of_ne_zero _ ha, valuation_lt_one_iff_of_ne_zero _ hfa, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    map_inv₀]

theorem mem_act_iff_symm_mem₂ {K : Type} [Field K] (g : HE.GK K) (W : ValuationSubring (HE.Cl K))
    (x : HE.Cl K) : x ∈ HE.act g W ↔ g.symm x ∈ W := Iff.rfl

theorem act_ne_top₄ {K : Type} [Field K] (g : HE.GK K) {W : ValuationSubring (HE.Cl K)}
    (hW : W ≠ ⊤) : HE.act g W ≠ ⊤ := by
  intro h
  apply hW
  rw [eq_top_iff]
  intro x _
  have : g x ∈ HE.act g W := by rw [h]; exact ValuationSubring.mem_top _
  rw [mem_act_iff_symm_mem₂] at this
  simpa using this

theorem comap_algebraMap_ne_top₂ {K : Type} [Field K] {W : ValuationSubring (HE.Cl K)} (hW : W ≠ ⊤) :
    W.comap (algebraMap K (HE.Cl K)) ≠ ⊤ := by
  intro h
  apply hW
  rw [eq_top_iff]
  intro x _
  have hK : ∀ c : K, algebraMap K (HE.Cl K) c ∈ W := fun c => by
    have : c ∈ W.comap (algebraMap K (HE.Cl K)) := by rw [h]; exact ValuationSubring.mem_top _
    exact ValuationSubring.mem_comap.1 this
  obtain ⟨p, hpm, hpx⟩ := (Algebra.IsIntegral.isIntegral (R := K) x)
  let q : Polynomial (HE.Cl K) := p.map (algebraMap K (HE.Cl K))
  have hq : (↑q.coeffs : Set (HE.Cl K)) ⊆ W.toSubring := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    rw [Polynomial.coeff_map]
    exact hK _
  let q' := q.toSubring W.toSubring hq
  have hq'm : q'.Monic := by
    exact (Polynomial.monic_toSubring (p := q) (T := W.toSubring) (hp := hq)).2 (hpm.map _)
  have hint : IsIntegral W x := by
    refine ⟨q', hq'm, ?_⟩
    have e1 : q'.map (W.toSubring.subtype) = q := Polynomial.map_toSubring _ _ _
    have : Polynomial.eval₂ (algebraMap W (HE.Cl K)) x q' = Polynomial.eval₂ (RingHom.id _) x q := by
      rw [← e1, Polynomial.eval₂_map]
      rfl
    rw [this, Polynomial.eval₂_map]
    simpa [Polynomial.aeval_def] using hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy]
  exact y.2

end G
end PadicSections
