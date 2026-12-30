import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsOverFiniteFields.RationalPlace

noncomputable section

namespace PadicSections
namespace G
namespace PointValuationBasics

theorem lt_one_iff_mem {E : Type} [Field E] (P : ValuationSubring E) {a : E} (ha : a ≠ 0) :
    P.valuation a < 1 ↔ a ∈ P ∧ a⁻¹ ∉ P := by
  rw [← P.valuation_le_one_iff, ← P.valuation_le_one_iff, map_inv₀]
  have h0 : 0 < P.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
  rw [inv_le_one₀ h0, not_le]
  constructor
  · intro h; exact ⟨h.le, h⟩
  · rintro ⟨-, h⟩; exact h

theorem val_lt_one_iff {F E : Type} [Field F] [Field E] (φ : F →+* E) {P : ValuationSubring F}
    {Q : ValuationSubring E} (h : Q.comap φ = P) (a : F) :
    P.valuation a < 1 ↔ Q.valuation (φ a) < 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  have ha' : φ a ≠ 0 := (map_ne_zero φ).2 ha
  rw [lt_one_iff_mem P ha, lt_one_iff_mem Q ha', ← map_inv₀, map_mem_iff_of_comap_eq φ h, map_mem_iff_of_comap_eq φ h]

theorem exists_lt_one {E : Type} [Field E] (P : ValuationSubring E) (hP : P ≠ ⊤) :
    ∃ a : E, P.valuation a < 1 := by
  obtain ⟨b, hb⟩ : ∃ b, b ∉ P := by
    by_contra h
    push Not at h
    exact hP (top_unique fun x _ => h x)
  refine ⟨b⁻¹, ?_⟩
  rw [map_inv₀]
  have : 1 < P.valuation b := by rw [← not_le, P.valuation_le_one_iff]; exact hb
  exact inv_lt_one_of_one_lt₀ this

theorem val_eq_one_of_pow {E : Type} [Field E] (P : ValuationSubring E) {a : E} {n : ℕ} (hn : n ≠ 0)
    (h : P.valuation (a ^ n) = 1) : P.valuation a = 1 := by
  rw [map_pow] at h
  exact (pow_eq_one_iff.1 h).resolve_right hn

theorem pt_val {p : ℕ} [Fact p.Prime] {L : Type} [Field L] (k0 : Subfield L) {C : Type} [Field C]
    [Algebra k0 C] (φ : C →+* L) (hφ : ∀ a : k0, φ (algebraMap k0 C a) = a) (om' : KummerReductionSourceData.TeichmullerMapData k0 p)
    (S : Set (ValuationSubring C)) (Qm : ℕ)
    (x : Σ v : ValuationSubring C, IsLocalRing.ResidueField v →+* AlgebraicClosure k0)
    (hx : x ∈ KummerReductionSourceData.Pts (K := C) k0 S Qm) (u : ValuationSubring L) (hu : u.comap φ = x.1) (fC : C)
    (hf : x.1.valuation fC = 1) (e1 e2 a : ℕ) (c : L) (hc : c ∈ k0)
    (hval : u.valuation (φ fC ^ (e1 * e2) - c ^ a) < 1) :
    om'.om (x.2 (KummerReductionSourceData.resid x.1 (fC ^ e1)) ^ e2) =
      om'.om (algebraMap k0 (AlgebraicClosure k0) ⟨c, hc⟩) ^ a := by
  have hfm : fC ∈ x.1 := (x.1.valuation_le_one_iff fC).1 hf.le
  set c' : C := algebraMap k0 C ⟨c, hc⟩ with hc'
  have hcm : c' ∈ x.1 := hx.1.2 _
  have hd : x.1.valuation (fC ^ (e1 * e2) - c' ^ a) < 1 := by
    rw [val_lt_one_iff φ hu, map_sub, map_pow, map_pow, hc', hφ]
    exact hval
  have hr := ResidueRationalPoint.resid_eq x.1 (x.1.pow_mem hfm _) (x.1.pow_mem hcm _) hd
  rw [ResidueRationalPoint.resid_pow _ hfm, ← map_pow, ← pow_mul, ← ResidueRationalPoint.resid_pow _ hfm, hr,
    ResidueRationalPoint.resid_pow _ hcm, map_pow, hx.2.2.1, TeichmullerCharBasics.teichmuller_pow₂]

end PointValuationBasics
end G
end PadicSections
