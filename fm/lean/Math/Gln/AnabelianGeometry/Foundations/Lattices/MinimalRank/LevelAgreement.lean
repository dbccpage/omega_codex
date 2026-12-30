import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.MinimalRank.CornerPowers
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.CompatibleBases
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.NormBound

noncomputable section

namespace PadicSections
namespace G
namespace StreamAgreement

open KummerReductionSourceData HE DigitBackgroundSet WordOperatorStatements TruncatedWittModel CornerMapPowers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {W0 : Subring (PadicAlgCl p)}

def AgV (Mv : Model W0 (p : W0) (SiV X)) (F : TargetLatticeEndFamily X Mv) (j : Fin X.J) : Prop :=
  ∀ κ₀, ∃ w : List (SiV X), w ≠ [] ∧ ∀ κ ≤ κ₀, ∀ x : Mv.L κ, (F j κ x : Mv.A κ) = Mv.ModelWordOperator κ w x

theorem stream_agree_of_word_family {om : TeichmullerMapData X.k p} {Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)}
    {Mv : Model W0 (p : W0) (SiV X)} {Sl : Set (LetterTuple X)} {B : SourceLatticeEndFamily Md} {Bv : TargetLatticeEndFamily X Mv}
    (h : FFm Md Mv Sl B Bv) (j : Fin X.J) : AgV Mv Bv j := by
  intro κ₀
  obtain ⟨u, hu, -, hw⟩ := h κ₀
  exact ⟨u.map (KummerReductionSourceData.prj X j), by simpa using hu, fun κ hκ x => (hw κ hκ).2 j x⟩

theorem streamAgree_mul {Mv : Model W0 (p : W0) (SiV X)} {F G : TargetLatticeEndFamily X Mv} {j : Fin X.J}
    (hF : AgV Mv F j) (hG : AgV Mv G j) : AgV Mv (fun j κ => F j κ * G j κ) j := by
  intro κ₀
  obtain ⟨w, hw, hw'⟩ := hF κ₀
  obtain ⟨w', -, hw''⟩ := hG κ₀
  refine ⟨w' ++ w, by simp [hw], fun κ hκ x => ?_⟩
  show ((F j κ (G j κ x) : Mv.L κ) : Mv.A κ) = _
  rw [hw' κ hκ, hw'' κ hκ, WordOperatorAppend.tw_append]; rfl

theorem basis1_eq {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (b : Module.Basis (Fin 1) R M)
    (x : M) : x = b.repr x 0 • b 0 := by
  conv_lhs => rw [← b.sum_repr x]
  simp

theorem basis1_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (b : Module.Basis (Fin 1) R M)
    (r s : R) (h : r • b 0 = s • b 0) : r = s := by
  have := congrArg (fun y => b.repr y 0) h
  simpa using this

end StreamAgreement
end G
end PadicSections

namespace PadicSections
namespace G
namespace StreamAgreement

open KummerReductionSourceData HE DigitBackgroundSet WordOperatorStatements TruncatedWittModel CornerMapPowers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {W0 : Subring (PadicAlgCl p)}

set_option maxHeartbeats 1000000 in
theorem muLe_move (Mv : Model W0 (p : W0) (SiV X)) (h2 : Mv.IsNonemptyWordModel)
    (hfl : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W0 (p : W0) κ) ∧ IsLocalRing (PowerQuotientRing W0 (p : W0) κ))
    (hnorm : ∀ (κ : ℕ) (x : W0), ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ ↔ (p : W0) ^ κ ∣ x)
    (ev gv : TargetLatticeEndFamily X Mv) (j : Fin X.J) (hev : AgV Mv ev j) (hgv : AgV Mv gv j)
    (hid : ∀ κ, ev j κ * ev j κ = ev j κ)
    (hr1 : Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (ev j 1)) = 1)
    (c' κ1 κ2 : ℕ) (hk1 : c' < κ1) (hk2 : c' < κ2) (hm : MuLe Mv ev gv j κ1 c') :
    MuLe Mv ev gv j κ2 c' := by
  obtain ⟨hp0, hp1, -⟩ := WordOperatorStatements.hNorm_holds p
  obtain ⟨rh, bv, hcomp⟩ := CompatibleBases.s1_holds W0 (p : W0) (SiV X) Mv h2 hfl Set.univ (ev j)
    (fun κ₀ => by
      obtain ⟨w, hw, hw'⟩ := hev κ₀
      exact ⟨w, hw, fun _ _ => trivial, hw'⟩) hid
  have hrh : rh = 1 := by
    have := (hfl 1 le_rfl).2
    have := Module.finrank_eq_card_basis (bv 1)
    rw [hr1, Fintype.card_fin] at this
    omega
  subst hrh
  have hvr : ∀ κ, ev j κ (bv κ 0 : Mv.L κ) = (bv κ 0 : Mv.L κ) := by
    intro κ
    obtain ⟨y, hy⟩ := (bv κ 0).2
    rw [← hy]
    have := congrArg (fun f => f y) (hid κ)
    simpa using this
  have hOr : ∀ κ x, ev j κ (gv j κ (ev j κ x)) ∈ LinearMap.range (ev j κ) :=
    fun κ x => ⟨_, rfl⟩
  have hiff : ∀ κ (t : W0), (∀ x : Mv.L κ, ev j κ (gv j κ (ev j κ x)) =
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t : PowerQuotientRing W0 (p : W0) κ) • ev j κ x) ↔
      ev j κ (gv j κ (ev j κ (bv κ 0 : Mv.L κ))) =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t : PowerQuotientRing W0 (p : W0) κ) • (bv κ 0 : Mv.L κ) := by
    intro κ t
    constructor
    · intro h; have := h (bv κ 0 : Mv.L κ); rw [hvr] at this; rw [hvr]; exact this
    · intro h x
      have hx := congrArg Subtype.val (basis1_eq (bv κ) ⟨ev j κ x, ⟨x, rfl⟩⟩)
      simp only [Submodule.coe_smul] at hx
      obtain ⟨r, hr⟩ : ∃ r, ev j κ x = r • (bv κ 0 : Mv.L κ) := ⟨_, hx⟩
      clear hx
      have hee : ev j κ (ev j κ x) = ev j κ x := by
        have := congrArg (fun f => f x) (hid κ); simpa using this
      rw [← hee, hr, map_smul, map_smul, map_smul, h, hvr, smul_smul, smul_smul, mul_comm]
  have hO : AgV Mv (fun j κ => (ev j κ * gv j κ) * ev j κ) j := streamAgree_mul (streamAgree_mul hev hgv) hev
  have hps : ∀ κ, Mv.ps κ ((ev j (κ + 1) (gv j (κ + 1) (ev j (κ + 1) (bv (κ + 1) 0 : Mv.L (κ + 1))))
      : Mv.L (κ + 1)) : Mv.A (κ + 1)) =
      ((ev j κ (gv j κ (ev j κ (bv κ 0 : Mv.L κ))) : Mv.L κ) : Mv.A κ) := by
    intro κ
    obtain ⟨w, -, hw⟩ := hO (κ + 1)
    have h1 : ((ev j (κ + 1) (gv j (κ + 1) (ev j (κ + 1) (bv (κ + 1) 0 : Mv.L (κ + 1))))
        : Mv.L (κ + 1)) : Mv.A (κ + 1)) = Mv.ModelWordOperator (κ + 1) w ((bv (κ + 1) 0 : Mv.L (κ + 1)) : Mv.A (κ + 1)) :=
      hw (κ + 1) le_rfl _
    have h0 : ((ev j κ (gv j κ (ev j κ (bv κ 0 : Mv.L κ))) : Mv.L κ) : Mv.A κ) =
        Mv.ModelWordOperator κ w ((bv κ 0 : Mv.L κ) : Mv.A κ) := hw κ (Nat.le_succ κ) _
    rw [h1, h0, WordOperatorAppend.ps_tw Mv h2, hcomp]
  have hdown : ∀ κ (t : W0),
      ev j (κ + 1) (gv j (κ + 1) (ev j (κ + 1) (bv (κ + 1) 0 : Mv.L (κ + 1)))) =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (κ + 1)}) t : PowerQuotientRing W0 (p : W0) (κ + 1)) •
          (bv (κ + 1) 0 : Mv.L (κ + 1)) →
      ev j κ (gv j κ (ev j κ (bv κ 0 : Mv.L κ))) =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t : PowerQuotientRing W0 (p : W0) κ) • (bv κ 0 : Mv.L κ) := by
    intro κ t h
    apply Subtype.ext
    rw [← hps κ, h, Submodule.coe_smul, WordOperatorAppend.ps_smul_mk Mv h2, hcomp, Submodule.coe_smul]
  have hup : ∀ κ (t : W0), c' < κ → ‖(p : PadicAlgCl p) ^ c'‖ ≤ ‖(t : PadicAlgCl p)‖ →
      ev j κ (gv j κ (ev j κ (bv κ 0 : Mv.L κ))) =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t : PowerQuotientRing W0 (p : W0) κ) • (bv κ 0 : Mv.L κ) →
      ∃ t' : W0, ‖(p : PadicAlgCl p) ^ c'‖ ≤ ‖(t' : PadicAlgCl p)‖ ∧
        ev j (κ + 1) (gv j (κ + 1) (ev j (κ + 1) (bv (κ + 1) 0 : Mv.L (κ + 1)))) =
          (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (κ + 1)}) t' : PowerQuotientRing W0 (p : W0) (κ + 1)) •
            (bv (κ + 1) 0 : Mv.L (κ + 1)) := by
    intro κ t hκ ht h
    obtain ⟨y, hy⟩ : ∃ y : LinearMap.range (ev j (κ + 1)), (y : Mv.L (κ + 1)) =
        ev j (κ + 1) (gv j (κ + 1) (ev j (κ + 1) (bv (κ + 1) 0 : Mv.L (κ + 1)))) :=
      ⟨⟨_, hOr (κ + 1) (bv (κ + 1) 0 : Mv.L (κ + 1))⟩, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, y = r • bv (κ + 1) 0 := ⟨_, basis1_eq (bv (κ + 1)) y⟩
    obtain ⟨t', ht'⟩ : ∃ t' : W0,
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (κ + 1)}) t' : PowerQuotientRing W0 (p : W0) (κ + 1)) = r :=
      Ideal.Quotient.mk_surjective r
    have e1 : ev j (κ + 1) (gv j (κ + 1) (ev j (κ + 1) (bv (κ + 1) 0 : Mv.L (κ + 1)))) =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (κ + 1)}) t' : PowerQuotientRing W0 (p : W0) (κ + 1)) •
          (bv (κ + 1) 0 : Mv.L (κ + 1)) := by
      rw [← hy, hr, ← ht']; rfl
    have e2 := hdown κ t' e1
    have e3 : (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t' : PowerQuotientRing W0 (p : W0) κ) =
        Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t := by
      apply basis1_smul (bv κ)
      apply Subtype.ext
      simp only [Submodule.coe_smul]
      rw [← e2, ← h]
    have e4 : (p : W0) ^ κ ∣ t' - t := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e3)
    have e5 := (hnorm κ (t' - t)).2 e4
    have e6 : ‖(p : PadicAlgCl p) ^ κ‖ < ‖(p : PadicAlgCl p) ^ c'‖ := by
      rw [norm_pow, norm_pow]; exact pow_lt_pow_right_of_lt_one₀ hp0 hp1 hκ
    refine ⟨t', ?_, e1⟩
    have e7 : ‖(t' : PadicAlgCl p) - (t : PadicAlgCl p)‖ < ‖(t : PadicAlgCl p)‖ := by
      have : ((t' - t : W0) : PadicAlgCl p) = (t' : PadicAlgCl p) - t := by push_cast; rfl
      rw [← this]; linarith
    rw [nrm_eq e7]; exact ht
  let Q : ℕ → Prop := fun κ => ∃ t : W0, ‖(p : PadicAlgCl p) ^ c'‖ ≤ ‖(t : PadicAlgCl p)‖ ∧
    ev j κ (gv j κ (ev j κ (bv κ 0 : Mv.L κ))) =
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t : PowerQuotientRing W0 (p : W0) κ) • (bv κ 0 : Mv.L κ)
  have hQ : ∀ κ, c' < κ → (Q κ ↔ Q (κ + 1)) := by
    intro κ hκ
    constructor
    · rintro ⟨t, ht, h⟩; exact hup κ t hκ ht h
    · rintro ⟨t, ht, h⟩; exact ⟨t, ht, hdown κ t h⟩
  have hQd : ∀ d, Q (c' + 1) ↔ Q (c' + 1 + d) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [ih]; exact hQ (c' + 1 + d) (by omega)
  have hMQ : ∀ κ, (MuLe Mv ev gv j κ c' ↔ Q κ) := by
    intro κ
    constructor
    · rintro ⟨t, ht, h⟩; exact ⟨t, ht, (hiff κ t).1 h⟩
    · rintro ⟨t, ht, h⟩; exact ⟨t, ht, (hiff κ t).2 h⟩
  obtain ⟨d1, rfl⟩ : ∃ d, κ1 = c' + 1 + d := ⟨κ1 - c' - 1, by omega⟩
  obtain ⟨d2, rfl⟩ : ∃ d, κ2 = c' + 1 + d := ⟨κ2 - c' - 1, by omega⟩
  exact (hMQ _).2 ((hQd d2).1 ((hQd d1).2 ((hMQ _).1 hm)))

end StreamAgreement
end G
end PadicSections
