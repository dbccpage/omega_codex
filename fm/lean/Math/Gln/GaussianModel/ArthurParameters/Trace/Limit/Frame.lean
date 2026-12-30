import Gln.GaussianModel.ArthurParameters.Trace.Limit.NeighbouringChamber

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArthurParameters.Limit
open Cartan Chevalley Word Function IsLocalRing RamanujanBound Variety Cut.Jet
open Cut (Chart Sec sec toSec van)
open scoped MatrixGroups LaurentSeries
variable {ι n k K R : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CommRing R]
  [Algebra k R] {C : Cartan ι} {G : Chevalley C n} {w w' : List C.Node} {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {Z : Variety k}
  [Z.Projective] [Z.Integral] [IsDomain Z.A] [Fact (ringChar k).Prime]

section
variable {P : Type} [AddCommGroup P] {T : Tower k P} {d : ℕ} (M : T.Model d)

def evalAt (m : Gal R) : M.X.A →ₐ[k] R := (value m).comp M.A.val

theorem relevant_evalAt (m : Gal R) : M.X.irr.map (evalAt M m) = ⊤ := M.eq_top m fun _ h => Ideal.le_radical (Ideal.mem_map_of_mem (evalAt M m) h)

theorem exists_evalAt {l : M.X.A →ₐ[k] R} (h : M.X.irr.map l = ⊤) : ∃ m, evalAt M m = l := (M.lift l h).imp fun _ => AlgHom.ext

theorem eval_map (f : R →ₐ[k] K) (m : Gal R) (a) : (M.coords (m.map (f : R →+* K))).eval a = f (evalAt M m a) := (map_value f m _).symm

theorem exists_lift [IsLocalRing R] (J : Ideal R) (ne : J ≠ ⊤) (l : M.X.A →ₐ[k] R ⧸ J) (top : M.X.irr.map l = ⊤) : ∃ l', (Ideal.Quotient.mkₐ k J).comp l' = l := by
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have onto := Ideal.Quotient.mk_surjective (I := J)
  have := IsLocalRing.of_surjective' _ onto
  obtain ⟨m, rfl⟩ := exists_evalAt M top
  have (j : ℕ) : ∃ l : SL(2, R), l.map (Ideal.Quotient.mk J) = m j := by
    obtain ⟨a, b, c, d, e⟩ := SL2.exists_word (m j)
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, d, rfl⟩ := And.intro (onto a) (And.intro (onto b) (And.intro (onto c) (onto d)))
    exact ⟨SL2.lower a * (SL2.upper b * SL2.lower c * SL2.upper d), by simp only [e, map_mul, SL2.map_lower, SL2.map_upper]⟩
  choose l e using this
  obtain rfl : Gal.map (Ideal.Quotient.mk J) l = m := funext e
  exact ⟨evalAt M l, AlgHom.ext fun a => map_value (Ideal.Quotient.mkₐ k J) l a.1⟩

end

theorem isUnit_of_flows {T : Cut.Cone k} {τ : V} (ne : τ.1 ≠ 0) {l y : T.B.A →ₐ[k] V} (top : T.B.irr.map y = ⊤) {c} (h : Flows (action T) τ.1 c (l ·) (y ·))
    (u : IsUnit (l T.unitForm.val)) (d : ∀ i, τ ^ T.wt i ∣ l (T.π i)) : IsUnit (y T.unitForm.val) := by_contra fun no => by
  obtain ⟨x, a⟩ := exists_around top
  obtain ⟨i, off⟩ := T.proper x (not_not.1 (mt (a T.unitForm).1 no))
  obtain ⟨r, e⟩ := u.mul_left_dvd.2 (d i)
  refine no (isUnit_of_dvd_unit ⟨r, Subtype.ext ?_⟩ ((a ⟨_, _, T.part_le _ (T.π_part i)⟩).1 off))
  have e := congr(($e).1)
  simp [h _ _ _ (T.π_part i), h _ _ _ T.unitForm_mem, zpow_add₀ ne] at e
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (zpow_ne_zero T.θ.deg.2 ne) (pow_ne_zero (T.wt i) ne)) (c.val_isUnit T.unitForm.deg).ne_zero)
    (by push_cast; linear_combination e)

theorem exists_same_turn_chamber (F : G.ConeData w k) (m : Gal V) {τ : K} (ne : τ ≠ 0) {u : Kˣ} (hu : τ ^ F.q = u) : ∃ (y : Gal V) (c : _),
    Flows (action F.cone) τ c (evalAt F.model m ·) (evalAt F.model y ·) ∧ ∀ j ≤ w.length,
      Same G (turn G F.ξ u (along V.subtype (G.chamber w (F.gal y) j))) (along V.subtype (G.chamber w (F.gal m) j)) := by
  obtain ⟨y, c, top, h⟩ := exists_flows (V := V) (action F.cone) (fibre (Y := F.cone.B) (relevant_evalAt F.model m) (IsScalarTower.toAlgHom k V K)) ne
  obtain ⟨y, rfl⟩ := exists_evalAt F.model top
  refine ⟨y, c, h, fun j l => ?_⟩
  have e (m : Gal V) (a) : ((G.model w k).coords ((F.gal m).map V.subtype)).eval a = (evalAt F.model m (F.map.ring a)).1 :=
    (eval_map _ (IsScalarTower.toAlgHom k V K) _ a).trans (congrArg Subtype.val (F.value_pull m a.1).symm)
  rw [along_chamber, along_chamber]
  exact Flows.same (k := k) (c := c.compAddMonoidHom F.map.deg) (fun g n a p => by rw [e, e, ← hu, ← zpow_natCast, ← zpow_mul]; exact h _ _ _ (map_part F p)) l

namespace Pair
variable {P : Pair k G w w'} {s m : Gal V} {h : GL n V⸨X⸩}

variable (P) in
theorem exists_frame (core : G.last w' (P.F'.gal s) ∈ G.I (loop V)) (origin : Same G 1 (along (residue V) (P.out s P.ℓ))) : ∃ h, G.Birkhoff (P.out s P.ℓ) h := by
  let π := IsScalarTower.toAlgHom k V (ResidueField V)
  obtain ⟨a, p⟩ := P.exists_spliced core
  refine ((G.birkhoff_iff (w ++ w) k _ (m := a)).2 ((isUnit_map_iff (residue V) _).1 ?_)).imp fun _ b => ⟨b.1, Same.trans b.2 p.last⟩
  exact cast (congrArg IsUnit (map_value π a _).symm) ((G.birkhoff_iff (w ++ w) k _).1 ⟨1, one_mem _,
    origin.trans (by simpa only [last, along_chamber] using! (p.last.map (residue V)).symm)⟩)

theorem Placed.cuts (pl : P.Placed s m h) (J : Ideal V) : (∀ l, evalAt P.F.model m (P.F.cone.π l) ∈ J) ↔ along (Ideal.Quotient.mk J) ((along P.σ h)⁻¹ * h) = 1 := by
  refine (forall_congr' fun l => Ideal.Quotient.eq_zero_iff_mem.symm.trans (map_value (Ideal.Quotient.mkₐ k J) m _).congr_left).trans (P.F.core_iff.trans ?_)
  have b := pl.birkhoff.map (Ideal.Quotient.mk J)
  rw [← Twist.map_gal, last, ← along_chamber]
  exact ⟨fun m => b.unique ⟨one_mem _, by simpa only [inv_one, one_mul] using! m⟩, fun e => by simpa only [Same, e, inv_one, one_mul] using! Same.map pl.birkhoff.2 (Ideal.Quotient.mk J)⟩

theorem Placed.exists_near (pl : P.Placed s m h) (one : along (residue V) h = 1) :
    ∃ ρ, (∀ {J : Ideal V}, ρ ∈ J ↔ ∀ l, evalAt P.F.model m (P.F.cone.π l) ∈ J) ∧ ρ ∈ maximalIdeal V ∧ Near ρ h := by
  have lang {f} := le_of_lang (f := f) P.F.contracts (σ := P.σ) (fun x => P.σ_apply x ▸ pow_dvd_pow x P.lt) (mul_inv_cancel_left _ h) pl.frame.1 pl.birkhoff.1 one
  obtain ⟨ρ, span : _ = Ideal.span _⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span (.range fun l => evalAt P.F.model m (P.F.cone.π l))) (Submodule.fg_span (Set.finite_range _))).1
  have all {J : Ideal V} : ρ ∈ J ↔ ∀ l, evalAt P.F.model m (P.F.cone.π l) ∈ J := by rw [← J.span_singleton_le_iff_mem, ← span, Ideal.span_le, Set.range_subset_iff]; rfl
  have small : ρ ∈ maximalIdeal V := all.2 ((pl.cuts _).2 (show along (residue V) _ = 1 by
    rw [map_mul, map_inv, show along (residue V) (along P.σ h) = along P.σ (along (residue V) h) by ext; simp [σ_apply], one]; simp))
  have near : Near ρ h := lang (f := fun _ => ρ) (fun _ _ _ _ => dvd_mul_right ..) fun a b j => (Ideal.Quotient.eq_zero_iff_dvd _ _).1 <| by
    have := congr(($((pl.cuts _).1 (all.1 (Ideal.mem_span_singleton_self ρ))) a b).coeff j)
    rw [coeff_along] at this
    rw [Matrix.sub_apply, HahnSeries.coeff_sub, map_sub, this]; simp [coeff_one]
  exact ⟨ρ, all, small, near⟩

theorem Placed.exists_minus (pl : P.Placed s m h) (one : along (residue V) h = 1) {τ : V} (ne : τ.1 ≠ 0) {u : Kˣ} (hu : τ.1 ^ P.F.q = u)
    (sup : ∀ l, τ ^ P.F.cone.wt l ∣ evalAt P.F.model m (P.F.cone.π l)) : ∃ p ∈ G.NegativeUnipotentIwahori V, along V.subtype p = turn G P.F.ξ u⁻¹ (along V.subtype h) := by
  have b := pl.frame
  have lang {f} := le_of_lang (f := f) P.F.contracts (σ := P.σ) (fun x => P.σ_apply x ▸ pow_dvd_pow x P.lt) (mul_inv_cancel_left _ h) pl.frame.1 pl.birkhoff.1 one
  obtain ⟨y, c, flows, turns⟩ := exists_same_turn_chamber P.F m ne hu
  obtain ⟨p, bp⟩ := P.F.isUnit_θ.1 (isUnit_of_flows (T := P.F.cone) ne (relevant_evalAt P.F.model y) flows (P.F.isUnit_θ.2 ⟨_, pl.birkhoff⟩) sup)
  have eq : along V.subtype _ = _ := (pl.birkhoff.map V.subtype).unique ⟨turn_minus (G.map_mem_negativeUnipotentIwahori _ bp.1) u, ((Same.map bp.2 _).turn u).trans (turns _ le_rfl)⟩
  have coef (g : GL n K⸨X⸩) (u a b j) : (((turn G P.F.ξ u g).1 - 1) a b).coeff j = u.1 ^ P.F.ξ (G.wt a - G.wt b, j) * ((g.1 - 1) a b).coeff j := by
    by_cases d : a = b ∧ j = 0 <;> simp [coeff_turn, coeff_one, Prod.mk_zero_zero, d]
  have val (g : GL n V⸨X⸩) (a b j) : (((along V.subtype g).1 - 1) a b).coeff j = (((g.1 - 1) a b).coeff j).1 := by by_cases d : a = b ∧ j = 0 <;> simp [coeff_one, d]
  have deep := lang (f := ((τ ^ P.F.q) ^ ·)) (fun _ _ _ _ => (pow_add ..).dvd) fun a b j => by
    obtain l | l := le_total (P.F.ξ (G.wt a - G.wt b, j)) 0
    · simp only [Int.toNat_of_nonpos l, pow_zero, one_dvd]
    refine ⟨((p.1 - 1) a b).coeff j, Subtype.ext ?_⟩
    rw [← val, eq, coef, ← hu]; nth_rw 1 [← Int.toNat_of_nonneg l]; exact congrArg₂ (· * ·) (zpow_natCast ..) (val ..)
  exact Limit.exists_minus (V := V) (turn_minus (ξ := P.F.ξ) (G.map_mem_negativeUnipotentIwahori V.subtype b.1) u⁻¹) fun x y j => by
    suffices (((turn G P.F.ξ u⁻¹ (along V.subtype h)).1 - 1) x y).coeff j ∈ V by
      simpa [coeff_one, apply_ite Subtype.val] using! add_mem this (((1 : Matrix n n V⸨X⸩) x y).coeff j).2
    rw [coef, val]
    obtain l | l := le_total (P.F.ξ (G.wt x - G.wt y, j)) 0
    · rw [b.1.2 x y j (P.F.contracts.entry.2 l)]; simp
    obtain ⟨⟨r, e⟩, i, f⟩ := And.intro (deep x y j) (Int.eq_ofNat_of_zero_le l)
    rw [e, f]; simp [hu]

end Pair
end ArthurParameters.Limit
