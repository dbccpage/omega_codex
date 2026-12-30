import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.ZeroExistenceChainRule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PointsAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs

namespace AbsoluteGrothendieck.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_class_isPt_eta_eq_neg_hy_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hf : M.IsFull) (hz : z.Alg A) (h2 : TwoAtEveryPrime T.toPre0AtEveryPrime M.V) :
    ∃ (x : z.G.CC) (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
      z.eta x = - z.G.hy fun δ => M.ab (q δ) := by
  have hV := M.ex.1
  let := gaussFieldAlgebraOverPadicAlgCl z.G
  have := (h.h.gal X A T.toPre0AtEveryPrime M.V hV).1
  have := (h.h.gal X A T.toPre0AtEveryPrime M.V hV).2.1
  have hw := (h.span X A M z hz).1
  choose g' hg' using fun l => exists_characterDifferential_atEveryPrime h.h.gal h.h.om T hV (hw l)
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g' l, characterDifferential_mem_atEveryPrime h.h.gal h.h.om T hV (hw l) (hg' l)⟩
  let W := Submodule.span (Qb p) (Set.range g0)
  have : FiniteDimensional (Qb p) W := FiniteDimensional.span_of_finite _ (Set.finite_range g0)
  have hmem : ∀ a ∈ T.Frm M.V, ∃ b : W, ((b : T.M M.V) : T.KK) = a := fun a ha => by
    obtain ⟨c, rfl⟩ := exists_eq_sum_of_mem_forms_atEveryPrime h.h h.span T z hf hz hg' ha
    refine ⟨⟨∑ j, c j • g0 j, Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩, ?_⟩
    rw [IntermediateField.coe_sum]
    exact Finset.sum_congr rfl fun j _ => Algebra.smul_def _ _
  obtain ⟨a1, h3, a2, h4, hli⟩ := h2
  obtain ⟨b1, rfl⟩ := hmem a1 h3
  obtain ⟨b2, rfl⟩ := hmem a2 h4
  have hrk : 2 ≤ Module.finrank (Qb p) W := by
    have h5 : LinearIndependent (Qb p) ![b1, b2] := LinearIndependent.pair_iff.mpr fun s t h6 =>
      LinearIndependent.pair_iff.mp hli s t (congrArg (fun b : W => ((b : T.M M.V) : T.KK)) h6)
    simpa using h5.fintype_card_le_finrank
  obtain ⟨r, hr⟩ : ∃ r, Module.finrank (Qb p) W = r + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  let b := Module.finBasisOfFinrankEq (Qb p) W hr
  have hfi : LinearIndependent (Qb p) (W.subtype ∘ b) := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  obtain ⟨-, hcard, -⟩ := (h.ff (T.M M.V)).2.1 z.G.CC _ _ g0 z.G.θ _ (algebraicIndependent_theta_over_algClosure z.G) hfi r.succ_pos (by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top])
  have h5 := (FunctionFieldAdelesRiemannRoch.le_sysDeg_and_rational_of_eq _ hfi (by omega)).1
  obtain ⟨φ, hφ⟩ := Set.nonempty_of_ncard_ne_zero (s := HyperplanePointSet (Qb p) g0 z.G.θ) (by omega)
  have hne : g' ≠ 0 := fun h0 => by
    have h6 : W = ⊥ := Submodule.span_eq_bot.mpr fun a ⟨l, hl⟩ => hl ▸ Subtype.ext (congrFun h0 l)
    rw [h6, finrank_bot] at hrk
    omega
  obtain ⟨B, U1, -, hB⟩ := h.gens X A T.toPre0AtEveryPrime M.V ∅ hV (by simp)
  obtain ⟨U2, hU2, -⟩ := (h.h.cl X M z).2.2.2.2.2.2.2.1
  have hUo : IsOpen ((U1 ⊓ U2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hB.1.inter hU2.1
  let : Algebra (T.M M.V) z.G.CC := (φ : T.M M.V →+* z.G.CC).toAlgebra
  let j : T.KK →ₐ[T.M M.V] z.G.CC := IsAlgClosed.lift
  have hj : ∀ a : T.M M.V, (j : T.KK →+* z.G.CC) a = φ a := fun a => j.commutes a
  obtain ⟨x, q, a1, a2, a3, -⟩ := h.c3 X A T M z g' B _ j hz hg' hne (gens_of_le_of_isOpen_atEveryPrime _ hB hUo inf_le_left)
    (grp_of_le_of_isOpen_atEveryPrime z hU2 hUo inf_le_right) (fun s => (hj (algebraMap (Qb p) (T.M M.V) s)).trans (φ.commutes s))
    (Eq.trans (Finset.sum_congr rfl fun l _ => congrArg (z.G.θ l * ·) (hj (g0 l))) hφ)
  exact ⟨x, j, q, a1, a2, a3⟩

theorem chain_rule_two_towers₂_atEveryPrime (h : InAtEveryPrime p) (T T' : Pre0AtEveryPrime A) {V : Subgroup X.F} {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC}
    {io' : T'.KK →+* G.CC} {q q' : G.De → X.F} (hP : IsPtAtEveryPrime T V G io q) (hP' : IsPtAtEveryPrime T' V G io' q')
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) (Dx' : Derivation (Qb p) T'.KK T'.KK) (hDx' : Dx' T'.x = 1)
    {u : T.KK} {u' : T'.KK} (he : io u = io' u') :
    ∃ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
      (D : Fin n → G.CC → G.CC), io T.x ∈ L ∧ io' T'.x ∈ L ∧ isLogDerivations (G.ext hL) D ∧ (∃ k, D k (io T.x) ≠ 0) ∧
      ∀ k, io (Dx u) * D k (io T.x) = io' (Dx' u') * D k (io' T'.x) := by
  classical
  obtain ⟨L, x0, F, hL, D, hsub, hD, -⟩ := h.finL n G {io T.x, io' T'.x} (by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hP.2.2.1
    · rw [Finset.mem_singleton.mp hs]; exact hP'.2.2.1)
  have hx : io T.x ∈ L := hsub _ (Finset.mem_insert_self _ _)
  have hx' : io' T'.x ∈ L := hsub _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨L', x1, F', hL', D', hLL', hsub', hD', -⟩ :=
    (((h.h.pnt X A T).2 n G io hP.1 hP.2.1).2 L x0 F hL D hx hD).2.1 {u}
  have huL : io u ∈ L' := hsub' u (Finset.mem_singleton_self u)
  have c1 := ((h.h.pnt X A T).2 n G io hP.1 hP.2.1).2 L' x1 F' hL' D' (hLL' hx) hD'
  have c2 := ((h.h.pnt X A T').2 n G io' hP'.1 hP'.2.1).2 L' x1 F' hL' D' (hLL' hx') hD'
  exact ⟨L', x1, F', hL', D', hLL' hx, hLL' hx', hD', c1.1, fun k => by
    rw [← c1.2.2.2 Dx hDx u huL k, ← c2.2.2.2 Dx' hDx' u' (he ▸ huL) k, he]⟩

end

end AbsoluteGrothendieck.W82.Eg
