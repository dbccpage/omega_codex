import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CentralMaps
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.CancellationEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren coord iv nm)
open HadamardCones (IsometryFamily)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
namespace FJ
theorem sc_eq {j i : ℕ} (q : c.Q₀ j = c.κ j ^ (8 * c.E)) (z : 0 < c.κ j) (h : i ≤ 8) : c.sc i j = c.κ j ^ ((8 - i) * c.E) := by
  rw [Rc.sc, q, Nat.pow_div (Nat.mul_le_mul_right _ h) z, Nat.sub_mul]
variable (q : ∀ᶠ j in c.UU, c.Q₀ j = c.κ j ^ (8 * c.E))
include q
theorem sides (h : HullContext c.toRc c.V) : ∃ e t : BoxSides c.b c.V, (∀ᶠ j in c.UU, ∀ u, e.e j u = Sum.elim (fun _ => c.Q₀ j) (fun _ => c.sc 1 j) u) ∧
    c.S.AsymptoticMatrixCondition (upM (one c.b) e h.e (blk _ h.e t)) := by
  have b : ∀ᶠ j in c.UU, ∀ i ≤ 8, 0 < c.κ j ^ (i * c.E) ∧ c.κ j ^ (i * c.E) ≤ c.Q j ^ (2 * k) := by
    filter_upwards [c.κ_pos, c.κ_le, c.Q₀_le] with j z a b i l
    exact ⟨pow_pos z _, ((Nat.pow_le_pow_right z (Nat.mul_le_mul_right _ l)).trans (a.trans b)).trans (Nat.le_self_pow (by have := c.pos; omega) _)⟩
  obtain ⟨e, he⟩ := Ca.mk_sd (c := c) (V := c.V) (fun j u => c.κ j ^ (Sum.elim (fun _ => 8) (fun _ => 7) u * c.E)) (b.mono fun j b u => b _ (by cases u <;> simp))
  obtain ⟨t, ht⟩ := Ca.mk_sd (c := c) (V := c.V) (fun j u => c.κ j ^ (Sum.elim (fun _ => 2) (fun _ => 1) u * c.E)) (b.mono fun j b u => b _ (by cases u <;> simp))
  refine ⟨e, t, ?_, up_iff.2 (Til.of_eq ?_)⟩
  · filter_upwards [he, q, c.κ_pos] with j a q z u
    rw [a]; cases u
    exacts [q.symm, (sc_eq q z (i := 1) (by omega)).symm]
  · filter_upwards [he, ht, q, c.κ_pos, h.e_eq] with j a b q z d u
    rw [a, b, d, sc_eq q z (by omega), ← pow_add, ← add_mul]; cases u <;> rfl
omit q
theorem τ_le (i) : ∀ᶠ j in c.UU, c.τ j ^ i ≤ c.Q₀ j := (c.κτ_Q₀ i (r := 0) (by have := c.E_pos; omega)).lt.mono fun _ a => by simpa using a.le
theorem sm {π : c.Pt p} {e : BoxSides c.b c.V} (he : ∀ᶠ j in c.UU, ∀ u, e.e j u = Sum.elim (fun _ => c.Q₀ j) (fun _ => c.sc 1 j) u) {Λ : π.Loc} {E} (x : Λ.SidesAgreeExceptOrderOne e E) :
    Λ.SideSmallnessCondition e (c.Q₀ ^ 4) := by
  filter_upwards [he, x.2, τ_le (c := c) 4, τ_le (c := c) 1, τ_le (c := c) 0] with j a b d d' z
  have s : ∀ u, e.e j u ≤ c.Q₀ j := fun u => by rw [a]; cases u; exacts [le_rfl, Nat.div_le_self _ _]
  have w : ∀ u v, u ≤ c.Q₀ j → v ≤ c.Q₀ j → u * v ≤ (c.Q₀ ^ 4) j := fun u v a b =>
    (Nat.mul_le_mul a b).trans ((sq _).ge.trans (Nat.pow_le_pow_right z (by omega)))
  refine ⟨fun u => w _ _ (s u) d, fun i => w _ _ ?_ d, fun u => w _ _ (b.1 u ▸ s _) (by simpa using d')⟩
  rw [b.2]; split_ifs; exacts [z, s _]
theorem clog {l X : ℕ} (h : 1 < l) (x : 0 < X) : X ≤ l ^ Nat.clog l X ∧ l ^ Nat.clog l X ≤ l * X := ⟨Nat.le_pow_clog h X, by
  rcases (Nat.succ_le_of_lt x).eq_or_lt with e | e
  · rw [← e]; simp; omega
  · rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos h e), pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self h e).le⟩
def col (l k lam Q X : ℕ) : ℕ := if l ^ Nat.clog l (X ^ (2 * k)) ≤ Q ^ (3 * lam) then Nat.clog l (X ^ (2 * k)) else 0
theorem col_le {l k lam Q X : ℕ} (h : 0 < Q) : l ^ col l k lam Q X ≤ Q ^ (3 * lam) := by
  rw [col]; split_ifs with a; exacts [a, Nat.one_le_pow _ _ h]
theorem eventually_pow_column_bounds : ∀ᶠ j in c.UU, ∀ X, X = c.sc 4 j * c.a₀ j → X ^ (2 * k) ≤ l ^ col l k c.lam (c.Q j) X ∧
    l ^ col l k c.lam (c.Q j) X ≤ (c.sc 4 j * c.τ j ^ (3 * c.C + 1)) ^ (2 * k) := by
  filter_upwards [(c.sc_Q (3 * c.C + 1) (r := 0) (i := 4) (by omega) (by have := c.E_pos; omega)).lt, c.τ_top.eventually_ge_atTop l, c.τ_pos,
    (c.sc_top (i := 4) (by omega)).eventually_gt_atTop 0] with j a b z y X e
  have u := clog (X := X ^ (2 * k)) c.std.1.one_lt (pow_pos (e ▸ mul_pos y (pow_pos z _)) _)
  have v : l * X ^ (2 * k) ≤ (c.sc 4 j * c.τ j ^ (3 * c.C + 1)) ^ (2 * k) := by
    rw [pow_succ, ← mul_assoc, mul_pow _ (c.τ j), mul_comm l, e]
    exact Nat.mul_le_mul_left _ (b.trans (Nat.le_self_pow (by have := c.pos; omega) _))
  rw [pow_zero, one_mul] at a
  rw [col, if_pos ((u.2.trans v).trans ((Nat.pow_le_pow_left a.le _).trans (Nat.pow_le_pow_right (by omega) (by have := c.lam_ge; omega))))]
  exact ⟨u.1, u.2.trans v⟩
theorem count [Fact l.Prime] (En : Eng) (R : Rows) (s : Bse c p) (χ : s.Cut) {ϱ : ℕ} (T : GaloisSheetClassesAndTurns s.π s.lam ϱ) (hOne : s.π.One s.e s.i s.x (c.Q₀ ^ 4)) (u : s.Pure) (h : 0 < 2 * k * s.h.s2)
    (h' : 4 * s.η ^ 2 ≤ 2 * k * s.h.s2) : ϱ ≤ 64 * card χ.J := by
  obtain ⟨⟨-, two, kf, nea, chg, pr, spt⟩, eq, low, mv, chn, -⟩ := R
  have kf := kf _ _ _ _ _ _ _ _ _ _ c p s
  have nea := chg _ _ _ _ _ _ _ _ _ _ c p s χ (nea En.sec.2.2.2 _ _ _ _ _ _ _ _ _ _ c p s kf (two _ _ _ _ _ _ _ _ _ _ c p s) χ)
  have spt := spt _ _ _ _ _ _ _ _ _ _ c p s ϱ T.toTrn χ kf
  obtain ⟨D⟩ := chn _ _ _ _ _ _ _ _ _ _ c p s ϱ T χ kf u spt nea (eq _ _ _ _ _ _ _ _ _ _ c p s ϱ T.toTrn χ kf spt (pr _ _ _ _ _ _ _ _ _ _ c p s ϱ T χ kf hOne))
    (low _ _ _ _ _ _ _ _ _ _ c p s ϱ T.toTrn χ kf spt) (mv _ _ _ _ _ _ _ _ _ _ c p s ϱ T.toTrn χ kf spt nea)
  exact_mod_cast En.bar.2.2.2.2.2 _ _ _ _ _ c.g.m c.g.hK p _ _ l ϱ _ _ _ D h h'
theorem loss {M C : ℕ} {C' y k s : ℝ} (m : 0 < M) (a : C' ≤ C) (y0 : 0 < y) (e : k = (8 * M * C + 1) * y) (b : 1 ≤ 2 * M * s) :
    0 < 2 * k * s ∧ 4 * √(C' * y + 1 / (8 * M) * k) ^ 2 ≤ 2 * k * s := by
  have m : (0 : ℝ) < M := Nat.cast_pos.2 m
  have k0 : 0 < k := by rw [e]; positivity
  have d : k / M ≤ 2 * k * s := (div_le_iff₀ m).2 (by nlinarith)
  have f : C' * y ≤ k / M / 8 := by
    rw [div_div, le_div_iff₀ (by positivity), e]; nlinarith [mul_le_mul_of_nonneg_right a (mul_pos y0 m).le]
  have z := div_pos k0 m
  rw [Real.sq_sqrt', show 1 / (8 * (M : ℝ)) * k = k / M / 8 by field_simp]
  exact ⟨z.trans_le d, by rcases max_cases (C' * y + k / M / 8) 0 with h | h <;> linarith [h.1]⟩
omit [NumberField K] in
theorem zero [Fact l.Prime] {Φ : Raw K₀ n 0} (f : Φ.Fam l) {io : ℂ →+* ℂ_[p]} {z x} {e : TensorCoordinates₂ 0 δ ℤ} (U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ 0 δ (Φ.Kx io K z x))) {ρ : ℕ}
    {γ : Fin ρ → Mx 0 ℤ_[l]} (hz : z ∈ Φ.T) (i : LinearIndependent ℤ_[l] fun t => act (γ t) e)
    (m : (fun s => Φ.val io z x (Φ.deRhamFormOfTensor e s)) ∈ Submodule.span ℂ_[p] ((fun w s => (w s : ℂ_[p])) '' (U : Set (TensorCoordinates₂ 0 δ (Φ.Kx io K z x))))) :
    ρ ≤ Module.finrank (Φ.Kx io K z x) U := by
  rcases ρ.eq_zero_or_pos with rfl | r
  · exact Nat.zero_le _
  obtain ⟨s, hs⟩ := Function.ne_iff.1 (i.ne_zero ⟨0, r⟩)
  obtain rfl : δ = 0 := by_contra fun d => (s ⟨0, by omega⟩).elim0
  have u : ∀ s' : Fin (2 * 0) → Fin (0 + 0), s' = s := fun s' => funext fun a => a.elim0
  have w : ∀ {S : Type} [CommRing S] (M : Mx 0 S) v, MumfordTateTateForms.slotwiseTensorAction (fun _ => M) v s = v s := fun M v =>
    (Fintype.sum_eq_single s fun b n => (n (u b)).elim).trans (by rw [Finset.prod_eq_one fun a _ => a.elim0, one_mul])
  have a := i.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, card_eq_one_iff.2 ⟨s, u⟩] at a
  refine a.trans (Nat.pos_of_ne_zero fun o => hs ?_)
  rw [Submodule.finrank_eq_zero.1 o, Submodule.span_eq_bot.2 (by rintro _ ⟨_, rfl, rfl⟩; rfl)] at m
  have b : Φ.val io z x (Φ.deRhamFormOfTensor e s) = 0 := congrFun m s
  rw [show Φ.deRhamFormOfTensor e s = fun _ => (e s : ℂ) from funext fun _ => by rw [deRhamFormOfTensor, w, pow_zero, one_mul], ← val_res f io hz] at b
  have := (val_cst f io hz x _).symm.trans b
  have : (e s : ℂ) = 0 := (map_eq_zero io).1 this
  rw [Raw.act, w]; simpa using this
end FJ

end TranscendenceDegreeOne.E
