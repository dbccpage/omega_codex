import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.MinimalRank.ScalarValuation

noncomputable section

namespace PadicSections
namespace G
namespace RankOneDigitWord

open TruncatedWittModel KummerReductionSourceData WordOperatorStatements LineScalar LineScalarLift

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

def dS (X : Src K) (a : LetterTuple X) : Idx X.J X.t → ℕ := fun idx => (a idx).val

def dV (X : Src K) (a : SiV X) : Fin 3 → ℕ := fun w => (a w).val

theorem digitWord_dS_injective : Function.Injective (dS X) := by
  intro a b h; funext idx; exact Fin.ext (congrFun h idx)

theorem digitWord_dV_injective : Function.Injective (dV X) := by
  intro a b h; funext w; exact Fin.ext (congrFun h w)

theorem eq_of_hasSourceDigitLetters_map {u w : List (LetterTuple X)} (h : HasSourceDigitLetters u (w.map (dS X))) : u = w :=
  List.map_injective_iff.2 digitWord_dS_injective h

theorem eq_of_hasTargetDigitLetters_map {u w : List (SiV X)} (h : HasTargetDigitLetters u (w.map (dV X))) : u = w :=
  List.map_injective_iff.2 digitWord_dV_injective h

theorem map_proj_map_source_digits (w : List (LetterTuple X)) (j : Fin X.J) :
    (w.map (dS X)).map (DigitBackgroundSet.prj j) = (w.map (prj X j)).map (dV X) := by
  rw [List.map_map, List.map_map]; rfl

theorem line_basis (Mv : Model W0 (p : W0) (SiV X)) (hA : Mv.IsNonemptyWordModel)
    (hfl : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W0 (p : W0) κ) ∧ IsLocalRing (PowerQuotientRing W0 (p : W0) κ))
    (ev0 : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ) (hF : IdempotentCornerMaps.IsWordEndomorphismFamily Mv Set.univ ev0)
    (hid : ∀ κ, ev0 κ * ev0 κ = ev0 κ)
    (h1 : Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (ev0 1)) = 1) :
    ∃ bv : ∀ κ, Module.Basis (Fin 1) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (ev0 κ)),
      ∀ κ i, Mv.ps κ ((bv (κ + 1) i : Mv.L (κ + 1)) : Mv.A (κ + 1)) = ((bv κ i : Mv.L κ) : Mv.A κ) := by
  obtain ⟨rh, b, hb⟩ := CompatibleBases.s1_holds _ _ _ Mv hA hfl Set.univ ev0 hF hid
  have : IsLocalRing (PowerQuotientRing W0 (p : W0) 1) := (hfl 1 le_rfl).2
  have h2 : Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (ev0 1)) = rh := by
    rw [Module.finrank_eq_card_basis (b 1), Fintype.card_fin]
  obtain rfl : rh = 1 := h2.symm.trans h1
  exact ⟨b, hb⟩

theorem isRankOneIdempotentWord_map_digits (Mv : Model W0 (p : W0) (SiV X)) (hA : Mv.IsNonemptyWordModel)
    (ev0 : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ)
    (bv : ∀ κ, Module.Basis (Fin 1) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (ev0 κ)))
    (hid : ∀ κ, ev0 κ * ev0 κ = ev0 κ) (ka : ℕ) (uw : List (SiV X)) (h0 : uw ≠ [])
    (hS : ∀ d ∈ uw, d ∈ BackgroundLetterSet X) (hrep : ∀ κ ≤ ka, ∀ x : Mv.L κ, (ev0 κ x : Mv.A κ) = Mv.ModelWordOperator κ uw x) :
    IsRankOneIdempotentWord Mv ka (uw.map (dV X)) := by
  refine ⟨by simpa using h0, fun u' hu' => ?_⟩
  obtain rfl := eq_of_hasTargetDigitLetters_map hu'
  refine ⟨hS, fun κ _ hk => ?_⟩
  obtain ⟨C, hC⟩ := (hA.1 κ).2.2
  let φ : Mv.A κ →ₗ[PowerQuotientRing W0 (p : W0) κ] PowerQuotientRing W0 (p : W0) κ :=
    (bv κ).coord 0 ∘ₗ (ev0 κ).rangeRestrict ∘ₗ Submodule.projectionOnto _ _ hC
  have hφ : ∀ y : Mv.L κ, φ y = (bv κ).repr ⟨ev0 κ y, LinearMap.mem_range_self _ _⟩ 0 := by
    intro y
    simp only [φ, LinearMap.coe_comp, Function.comp_apply]
    rw [Submodule.projectionOnto_apply_left hC y, Module.Basis.coord_apply]
    rfl
  refine ⟨((bv κ 0 : Mv.L κ) : Mv.A κ), (bv κ 0 : Mv.L κ).2, φ, ?_, ?_⟩
  · rw [hφ (bv κ 0 : Mv.L κ)]
    have : (⟨ev0 κ (bv κ 0 : Mv.L κ), LinearMap.mem_range_self _ _⟩ : LinearMap.range (ev0 κ)) = bv κ 0 :=
      Subtype.ext (idem_b Mv ev0 hid κ (bv κ 0))
    rw [this]
    simp
  · intro x hx
    rw [← hrep κ hk ⟨x, hx⟩]
    have hφx := hφ ⟨x, hx⟩
    simp only at hφx
    rw [hφx]
    have := congrArg (fun y : LinearMap.range (ev0 κ) => ((y : Mv.L κ) : Mv.A κ))
      (line_eq Mv ev0 bv κ ⟨ev0 κ ⟨x, hx⟩, LinearMap.mem_range_self _ _⟩)
    simpa using this

theorem scal_choice (hn : ∀ (κ : ℕ) (x : W0), ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ ↔ (p : W0) ^ κ ∣ x)
    (c0 ka : ℕ) (hka : ka ≤ c0) (s : PowerQuotientRing W0 (p : W0) ka) :
    ∃ t : W0, ‖(p : PadicAlgCl p) ^ c0‖ ≤ ‖(t : PadicAlgCl p)‖ ∧
      Ideal.Quotient.mk (Ideal.span {(p : W0) ^ ka}) t = s := by
  obtain ⟨t', ht'⟩ := Ideal.Quotient.mk_surjective s
  have hle : ‖(p : PadicAlgCl p) ^ c0‖ ≤ ‖(p : PadicAlgCl p) ^ ka‖ := by
    rw [norm_pow, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) PadicUnitBallNorm.norm_prime_padicAlgCl_lt_one₅.le hka
  by_cases hd : (p : W0) ^ ka ∣ t'
  · refine ⟨(p : W0) ^ ka, by simpa using hle, ?_⟩
    rw [← ht', Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact dvd_sub (dvd_refl _) hd
  · refine ⟨t', ?_, ht'⟩
    have : ¬ ‖(t' : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ ka‖ := fun h => hd ((hn ka t').1 h)
    exact hle.trans (le_of_lt (not_le.1 this))

theorem actsAsScaledRankOneIdempotent_of (hn : ∀ (κ : ℕ) (x : W0), ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ ↔ (p : W0) ^ κ ∣ x)
    (Mv : Model W0 (p : W0) (SiV X)) (hA : Mv.IsNonemptyWordModel) (ev gv : TargetLatticeEndFamily X Mv) (j : Fin X.J)
    (bv : ∀ κ, Module.Basis (Fin 1) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (ev j κ)))
    (hid : ∀ κ, ev j κ * ev j κ = ev j κ) (c0 ka : ℕ)
    (hmu : c0 < ka → MuLe Mv ev gv j ka c0)
    (uf : List (SiV X)) (hf0 : uf ≠ []) (hfS : ∀ d ∈ uf, d ∈ BackgroundLetterSet X)
    (hrepf : ∀ κ ≤ ka, ∀ x : Mv.L κ, (ev j κ x : Mv.A κ) = Mv.ModelWordOperator κ uf x)
    (w : List (LetterTuple X))
    (hrepw : ∀ x : Mv.L ka, ((ev j ka * gv j ka * ev j ka) x : Mv.A ka) = Mv.ModelWordOperator ka (w.map (prj X j)) x) :
    ActsAsScaledRankOneIdempotent Mv ka c0 (w.map (dS X)) j := by
  have ht : ∃ t : W0, ‖(p : PadicAlgCl p) ^ c0‖ ≤ ‖(t : PadicAlgCl p)‖ ∧
      Ideal.Quotient.mk (Ideal.span {(p : W0) ^ ka}) t = sc Mv (ev j) bv (gv j) ka := by
    by_cases hk : c0 < ka
    · exact (muLe_iff Mv ev gv j bv hid ka c0).1 (hmu hk)
    · exact scal_choice hn c0 ka (by omega) _
  obtain ⟨t, ht1, ht2⟩ := ht
  refine ⟨uf.map (dV X), ?_, isRankOneIdempotentWord_map_digits Mv hA (ev j) bv hid ka uf hf0 hfS hrepf, t, ht1, ?_⟩
  · intro l hl w'
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hl
    exact (a w').2
  · intro uw uf' hw hf x hx
    rw [map_proj_map_source_digits] at hw
    obtain rfl := eq_of_hasTargetDigitLetters_map hw
    obtain rfl := eq_of_hasTargetDigitLetters_map hf
    rw [← hrepw ⟨x, hx⟩, ← hrepf ka le_rfl ⟨x, hx⟩, Module.End.mul_apply, Module.End.mul_apply,
      sc_spec Mv (ev j) bv hid, ht2]
    rfl

end RankOneDigitWord
end G
end PadicSections
