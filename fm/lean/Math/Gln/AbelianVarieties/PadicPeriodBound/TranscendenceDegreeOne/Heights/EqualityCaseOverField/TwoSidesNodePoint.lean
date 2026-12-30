import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseOverField.TwoSidesModularPoint

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.NodeJetData
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical JetModuleSystems.S Rc MumfordTateTateForms.AW Vl
open MvPolynomial hiding funext funext_iff map
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx)
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂ Loc Indep CoordinateRestriction₂)
open MumfordTateTateForms.AS (hd)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V σ : Type} [Fintype V] [Fintype σ]
  {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {j : ℕ}
open U (Hat IntegerVariableFamily IsUniformHatOf ae_all ae_lev tight_renaming_smul)
open TE
variable {ρ : ∀ j, TaylorIndex₂ k V σ → c.LevelRowIndex j} {N : c.PartialDegreeName V σ} {a a₀ q : BoxSides c.b V} {x : (c.pl v).S.X (c.O a₀)} {G G' R : Nam V σ}
variable (v ρ N) in
def gL : RenamingFamily (WindowMonomialIndex v) := fun j u => N.add (fun j' => nA ρ j' (Rc.node v j' (Function.update (fun _ => Classical.arbitrary _) j u j'))) j
theorem Pt.nbL (P : Pt v ρ N a a₀ q x) : (c.pl v).S.op (k1 a (jq v)) (E.nb v a (dw k false) (NodeIntegerValue ρ N.G)) = NodeJetData.fr v a q (NodeJetData.cu v (gL v ρ N) x) := by
  let g : RenamingFamily (WindowMonomialIndex v) := gL v ρ N
  have z : ∀ᶠ j in c.UU, ∀ u s α ω, taylorCoeffAt₂ (N.G j + nA ρ j u) s α ω = -NodeIntegerValue ρ N.G j u s α ω := P.i.mono fun j i u s α ω => by rw [taylorCoeff_add, taylorInt_node_eq_neg_form i]; simp [NodeIntegerValue, sub_eq_add_neg]
  have h : ∀ {ι : ExponentialSizeIndexSets c.b} (u : Uu ι) (s : IntegerPointFamily V ι), IntegerFamilyCondition v fun j r => taylorCoeffAt₂ (k := k) (N.G j + nA ρ j (u j r)) (s j r) := fun u s => by
    filter_upwards [P.hq₀ u (fun j r x => (tT ρ j (s j r)).a (ρ j x)) s, ae_lev z] with y ⟨E, e⟩ z
    have := (hat_sub (Y := 0) (I' := ∅) e e.1.1.choose_spec (fun _ _ _ _ => rfl) (by simp)).1
    exact ⟨_, Eq.subst (motive := Hat _ _) (funext₂ fun α ω => (zero_sub _).trans (z _ _ _ _).symm) this⟩
  have n : ∀ ε > (0 : ℝ), ∀ᶠ j in c.UU, ∀ u : (WindowMonomialIndex v).ι j, Loc (variableMap₂ (g j u) (N.G j)) ∧ Loc (N.G j + nA ρ j (Rc.node v j u)) ∧
      JetTheory.pr (fun ω => variableMap₂ (g j u) (N.G j) ω ≠ (N.G j + nA ρ j (Rc.node v j u)) ω) ≤ ε := fun ε e => by_contra fun n => by
    have := (WindowMonomialIndex v).ne
    obtain ⟨r, n⟩ := Filter.skolem.1 ((Ultrafilter.eventually_not.2 n).mono fun _ => not_forall.1)
    obtain ⟨j, a, b⟩ := (n.and ((P.M.gd N _ (fit_node (ρ := ρ) P.I P.fr r)).2 ε e)).exists
    have : g j (r j) = N.add (fun j => nA ρ j (Rc.node v j (r j))) j := by simp only [g, gL, PartialDegreeName.add, Function.update_self]
    exact a (this ▸ b)
  have n' := To.nq P.I (ι := (c.O a₀).mul (WindowMonomialIndex v)) (G := fun j r => variableMap₂ (g j r.2) (N.G j)) (G' := fun j r => N.G j + nA ρ j (Rc.node v j r.2))
    (fun ε e => (n ε e).mono fun _ h r => h r.2) fun j r => associatedPoint _ a₀ j r.1
  have w := To.integerPoint_copy_of_nearlyEq P.I (D := dw k false) (P.gd.hq P.I (associatedPoint _ a₀)) (h (ι := (c.O a₀).mul (WindowMonomialIndex v)) (fun j r => Rc.node v j r.2) fun j r => associatedPoint _ a₀ j r.1) g n'
  have b := P.cu (x := x) (r := g) (fun j u s => taylorCoeffAt₂ (N.G j + nA ρ j (Rc.node v j u)) fun i => (s i : ℕ)) ((congrArg ((c.pl v).S.cp g) P.ev).trans w)
  obtain ⟨y, e⟩ := (op_bij (c.pl v).S (θ := k1 a (jq v)) (P.jq.kron .one)).2 (NodeJetData.fr v a q (NodeJetData.cu v g x))
  rw [← e] at b
  rw [← P.eq (P.inv b) (P.nb (NodeIntegerValue ρ N.G)).2 fun s => congrArg (fun y => cz q (jetBlockAux v y)) (jetSum_neg P.I dl (P.hq₀ (Rc.node v) (fun j _ x => (tT ρ j (blockInteger s j)).a (ρ j x)) fun j _ => blockInteger s j)
    (h (Rc.node v) fun j _ => blockInteger s j) (z.mono fun _ z _ _ _ => z _ _ _ _))]
  exact e
theorem Bk.sm (P : Bk v a a₀ q) {h : BlockPolynomialFamily v V} (u : IsSmallDegreeUnit h) : a.HasLittleODegrees (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => tauM v j (h j) := fun ε e => by
  filter_upwards [u, P.H, P.I.wt, c.τ_top.eventually_ge_atTop ⌈ε⁻¹⌉₊, c.κ_pos] with j ⟨_, n, l, D⟩ H w t p y z u
  have m : c.κ j ^ c.E * c.sc 2 j ≤ c.sc 1 j := (Nat.le_div_iff_mul_le (by positivity)).2 (le_of_eq_of_le (by ring) (c.sc_le 2 j))
  have := (degreeOf_le_totalDegree _ u).trans (mem_totalDegreeSubgroup_iff.1 (tauM_fil n totalDegreeSubgroup_filtration D y z))
  have : c.τ j * (tauM v j (h j) y z).degreeOf u ≤ a.e j u := (Nat.mul_le_mul_left _ this).trans (by
    rw [w.2, (H u).2.1]
    exact le_of_eq_of_le (by ring) (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ l).trans (m.trans (H u).2.2.1))))
  exact (inv_mul_le_iff₀ e).1 ((mul_le_mul_of_nonneg_right (Nat.ceil_le.1 t) (Nat.cast_nonneg _)).trans (by exact_mod_cast this))
theorem node_point_matrix_admissible {h : BlockPolynomialFamily v V} (u : IsSmallDegreeUnit h) : (NodeModuleSystem v).AsymptoticMatrixCondition (Lf.aM (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) (Lf.JetModuleFamily _ a) fun j => tauM v j (h j)) :=
  PeriodBoundConeSystems.IsQuasiIsomorphism₂.unit (u.mono fun j u => let ⟨w, e⟩ := tauM_unit u.1; .of_mul_eq_one (atM _ w⁻¹.1) (by rw [Lf.aM, ← atM_mul, ← e, w.mul_inv, atM_one]))
theorem exists_matrix_nodePoint_eq (r) : ∃ t : Mat (c.pl v).K (WindowMonomialIndex v) ((one c.b).mul (WindowMonomialIndex v)), IsQuasiIsomorphism₂ t ∧ ∀ (a₀ : BoxSides c.b V) y, cu (a₀ := a₀) v r y = (NodeModuleSystem v).op (Lf.k1 t a₀.ix) (Lf.WideningByCopies (NodeModuleSystem v) r y) := by
  have p := (IsAlmostBijective.of (ι := (one c.b).mul (WindowMonomialIndex v)) (κ := WindowMonomialIndex v) (f := fun _ y => y.2) (fun _ y => ((), y)) (fun _ _ => rfl) fun _ _ => rfl).qi (k := (c.pl v).K)
  refine ⟨_, p, fun a₀ y => (((c.pl v).S.op_mul _ _ (p.kron .one) quasiIso_swap₂ _).symm.trans (congrArg ((c.pl v).S.op · _) (funext fun j => ?_))).symm⟩
  rw [swM, S.mul_functionMatrix]; ext y x; simp [mx, one_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl
theorem Bk.tm (P : Bk v a a₀ q) : Lf.Tm a a₀ q := P.H.mono fun j h u => by rw [(h u).2.1, (h u).1, mul_comm]
theorem Pt.ur {a' a₀' q' r x'} (P : Pt v ρ N a a₀ q x) (P' : Pt v ρ N a' a₀' q' x') (h : Lf.TwoSidesRelated (NodeModuleSystem v) x x') (T : Til a₀' a₀ r) :
    Lf.TwoSidesRelated (NodeModuleSystem v) (NodesInWittJets v ρ a N.G) (NodesInWittJets v ρ a' N.G) := by
  obtain ⟨t, p, e⟩ := exists_matrix_nodePoint_eq (V := V) (gL v ρ N)
  have u := ((Lf.related_kronecker_one_iff c.H_top (S := NodeModuleSystem v) p).2 (h.wi c.H_top (gL v ρ N))).fr c.H_top T P.tm P'.tm ((P.w.and P'.w).mono fun _ z u => (z.2 u).trans (z.1 u).symm)
  rw [← e, ← e] at u
  have u' := (congrArg₂ (Lf.TwoSidesRelated (NodeModuleSystem v)) P.nbL P'.nbL).mpr u
  exact (Lf.related_operator_iff c.H_top (P.sm P.hT) (node_point_matrix_admissible P.hT) (node_point_matrix_admissible P.hT)).2 ((Lf.related_kronecker_one_iff c.H_top (S := NodeModuleSystem v) P.jq).1 u')

end TranscendenceDegreeOne.E.NodeJetData
