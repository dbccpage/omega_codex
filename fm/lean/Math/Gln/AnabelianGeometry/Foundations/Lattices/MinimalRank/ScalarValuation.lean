import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.MinimalRank.LineScalar

noncomputable section

namespace PadicSections
namespace G
namespace LineScalarLift

open TruncatedWittModel KummerReductionSourceData WordOperatorStatements LineScalar

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem sc_lift (Mv : Model W0 (p : W0) (SiV X)) (ev0 : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ)
    (bv : ∀ κ, Module.Basis (Fin 1) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (ev0 κ)))
    (hA : Mv.IsNonemptyWordModel) (hid : ∀ κ, ev0 κ * ev0 κ = ev0 κ)
    (hb : ∀ κ i, Mv.ps κ ((bv (κ + 1) i : Mv.L (κ + 1)) : Mv.A (κ + 1)) = ((bv κ i : Mv.L κ) : Mv.A κ))
    (he : IdempotentCornerMaps.IsWordEndomorphismFamily Mv Set.univ ev0)
    (h : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ) (hh : IdempotentCornerMaps.IsWordEndomorphismFamily Mv Set.univ h) (κ : ℕ) :
    ∀ d (t : W0), Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (κ + d)}) t = sc Mv ev0 bv h (κ + d) →
      Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t = sc Mv ev0 bv h κ := by
  intro d
  induction d with
  | zero => intro t ht; exact ht
  | succ d ih =>
    intro t ht
    apply ih
    have ht' : Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (κ + d + 1)}) t = sc Mv ev0 bv h (κ + d + 1) := ht
    have h2 := congrArg (red W0 (p : W0) (κ + d)) ht'
    rw [sc_red Mv ev0 bv hA hid hb he h hh] at h2
    rw [← h2]
    rfl

theorem smul_b_inj' (Mv : Model W0 (p : W0) (SiV X)) (ev0 : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ)
    (bv : ∀ κ, Module.Basis (Fin 1) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (ev0 κ))) (κ : ℕ)
    (a c : PowerQuotientRing W0 (p : W0) κ) (h : a • (bv κ 0 : Mv.L κ) = c • (bv κ 0 : Mv.L κ)) : a = c := by
  apply smul_b_inj Mv ev0 bv κ
  have := congrArg (fun y : Mv.L κ => (y : Mv.A κ)) h
  simpa using this

theorem muLe_iff (Mv : Model W0 (p : W0) (SiV X)) (ev gv : TargetLatticeEndFamily X Mv) (j : Fin X.J)
    (bv : ∀ κ, Module.Basis (Fin 1) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (ev j κ)))
    (hid : ∀ κ, ev j κ * ev j κ = ev j κ) (κ c : ℕ) :
    MuLe Mv ev gv j κ c ↔ ∃ t : W0, ‖(p : PadicAlgCl p) ^ c‖ ≤ ‖(t : PadicAlgCl p)‖ ∧
      Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t = sc Mv (ev j) bv (gv j) κ := by
  constructor
  · rintro ⟨t, ht, hx⟩
    refine ⟨t, ht, ?_⟩
    apply smul_b_inj' Mv (ev j) bv κ
    have h1 := hx (bv κ 0)
    rw [idem_b Mv (ev j) hid κ (bv κ 0)] at h1
    rw [← h1, ev_h_b]
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, fun x => by rw [sc_spec Mv (ev j) bv hid, he]⟩

theorem muLe_up (hW : WRing X om W0) (Mv : Model W0 (p : W0) (SiV X)) (hA : Mv.IsNonemptyWordModel)
    (ev gv : TargetLatticeEndFamily X Mv) (j : Fin X.J)
    (bv : ∀ κ, Module.Basis (Fin 1) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (ev j κ)))
    (hid : ∀ κ, ev j κ * ev j κ = ev j κ)
    (hb : ∀ κ i, Mv.ps κ ((bv (κ + 1) i : Mv.L (κ + 1)) : Mv.A (κ + 1)) = ((bv κ i : Mv.L κ) : Mv.A κ))
    (he : IdempotentCornerMaps.IsWordEndomorphismFamily Mv Set.univ (ev j)) (hg : IdempotentCornerMaps.IsWordEndomorphismFamily Mv Set.univ (gv j))
    (κ1 c : ℕ) (hc : c < κ1) (h1 : MuLe Mv ev gv j κ1 c) : ∀ κ, c < κ → MuLe Mv ev gv j κ c := by
  intro κ hκ
  obtain ⟨t1, ht1, he1⟩ := (muLe_iff Mv ev gv j bv hid κ1 c).1 h1
  set Kk := max κ κ1
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (sc Mv (ev j) bv (gv j) Kk)
  have l1 := sc_lift Mv (ev j) bv hA hid hb he (gv j) hg κ1 (Kk - κ1) t
    (by rw [show κ1 + (Kk - κ1) = Kk by omega]; exact ht)
  have l2 := sc_lift Mv (ev j) bv hA hid hb he (gv j) hg κ (Kk - κ) t
    (by rw [show κ + (Kk - κ) = Kk by omega]; exact ht)
  rw [muLe_iff Mv ev gv j bv hid κ c]
  refine ⟨t, ?_, l2⟩
  have hn := PadicUnitBallNorm.mk_norm hW t t1 κ1 (l1.trans he1.symm)
  have hlt : ‖(p : PadicAlgCl p) ^ κ1‖ < ‖(p : PadicAlgCl p) ^ c‖ := by
    rw [norm_pow, norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ PadicUnitBallNorm.norm_prime_padicAlgCl_pos PadicUnitBallNorm.norm_prime_padicAlgCl_lt_one₅ hc
  have hu : ‖(t1 : PadicAlgCl p)‖ ≤ max ‖(t : PadicAlgCl p)‖ ‖(t1 : PadicAlgCl p) - t‖ := by
    have := IsUltrametricDist.norm_add_le_max (t : PadicAlgCl p) ((t1 : PadicAlgCl p) - t)
    simpa using this
  rw [norm_sub_rev] at hn
  rcases le_max_iff.1 hu with h | h
  · exact ht1.trans h
  · exact absurd (ht1.trans (h.trans hn)) (not_le.2 hlt)

end LineScalarLift
end G
end PadicSections
