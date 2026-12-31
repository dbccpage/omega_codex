import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.JetsAsFamilies
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ValuesOnModules

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc Indep finsetBoxSum variableMap₂ FunOf pair FixX IndepF)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {σ : Type} [Fintype σ] {v : Win c.F} {G G' : Nam V σ} {δ : TaylorIndex₂ k V σ → ℕ} {a r : BoxSides c.b V} {ι : ExponentialSizeIndexSets c.b} (h : HullContext c V)
variable (δ G a) in
def Shw (y : c.K.S.X (c.O a)) : Prop := y ∈ c.BoundedElements₂ (c.sc 1) _ ∧ ∀ᶠ v in c.most, nodeValuesModPlace v y = zp v δ (Vsn G (associatedPoint _ a))
omit h in
theorem copy_point_at_place (i : c.WindowInRange v) {ν : ExponentialSizeIndexSets c.b} (w : IntegerPointFamily V ι) : (c.pl v).S.cp (ν := ν) 1 (zp v δ (Vsn G w)) = zp (ι := ι.mul ν) v δ (Vsn G fun j y => w j y.1) :=
  ((c.pl v).S.partition_copy 1 _ (tight_jetPoint_family i)).trans (congrArg _ (funext₂ fun _ _ => one_smul Ren _))
theorem convergence_of_nodeValuesModPlace (i : c.WindowInRange v) (cv : Cv1 v δ G) {y} (e : nodeValuesModPlace (a := h.e) v y = zp v δ (Vsn G (associatedPoint _ _))) {ν : ExponentialSizeIndexSets c.b} {w : IntegerPointFamily V ι} {g : Mat (c.pl v).K ι ν} {B : Mat (c.pl v).K ι ((c.O h.e).mul ν)}
    (q : IsQuasiIsomorphism₂ B) (b : ∀ j y z, B j y z = g j y z.2 * ∏ u, (w j y u : (v j).k) ^ (z.1.2 u : ℕ)) : (c.pl v).S.op B ((c.pl v).S.cp 1 (c.red v y)) = zp v δ (Vsn G w) := by
  have n : ∀ᶠ j in c.UU, (c.D₁ ^ 2) j ≠ 0 := D₁_pos.mono fun _ p => (pow_pos p 2).ne'
  have un : ∀ᶠ j in c.UU, IsUnit (evG (c.pl v).K h.e j ⊗ₖ (1 : Matrix (ν.ι j) _ _)) := (i.vd h.sq).mono fun _ e => Matrix.IsUnit.kronecker (isUnit_gridEval_of_vandermonde e) isUnit_one
  have q' := q.mul (IsQuasiIsomorphism₂.unit (ι := (c.O h.e).mul ν) (un.mono fun _ => isUnit_nonsing_inv_iff.2))
  have k := cv _ _ _ _ _ q' (twI_ev n (ι := (c.O h.e).mul ν) (w := fun j y u => (y.1.2 u : ℕ)) (w' := w) (g := fun j y r => if y.2 = r then 1 else 0) (g' := g)
    (fun j => ⟨fun y => (y.2, y.1.2), fun y => (((), y.2), y.1), fun _ => rfl, fun _ => rfl⟩) (un.mono fun j e => ⟨e, fun y z => by simp [evG, one_apply], b j⟩) fun ε e => by
    filter_upwards [h.e_eq, (c.sc_sc c.C (r := 0) (i := 3) (i' := 2) (by omega) (by have := c.E_pos; omega)).real ε⁻¹] with j z l u
    exact ⟨h.e.pos _ _, z u ▸ (inv_mul_le_iff₀ e).1 (by simpa [D₁] using l)⟩)
  refine Eq.trans ?_ ((congrArg ((c.pl v).S.op _) ((copy_operator_comm (c.pl v).S (i.admissible_gridEvaluation h.sq) 1 _).symm.trans ((congrArg _ e).trans (copy_point_at_place i _)))).trans k)
  exact (congrFun ((c.pl v).S.op_nr _ _ q (.of_eq (un.mono fun j e => (nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 e)).symm))) _).symm.trans
    ((c.pl v).S.op_mul _ _ q' (.unit un) _)
variable (cv : ∀ v, c.WindowInRange v → Cv1 v δ G)
include cv in
theorem Shw.up {y} (m : Shw G δ h.e y) (q : IsQuasiIsomorphism₂ (upM (one c.b) a h.e (blk c.F.L h.e r))) (s : SideCondition a) : Shw G δ a (c.K.S.op (upM _ a h.e (blk _ h.e r)) (c.K.S.cp 1 y)) := by
  rw [upMatrix_block_eq_truncatedMonomialMatrix] at q ⊢
  refine ⟨(truncatedMonomialMatrix_mem q _).2 (c.g.toGlobalLocalConeSystem.cp_mem _ _ _ _ (c.heightBound_admissible _) _ m.1), (m.2.and most_in).mono fun v ⟨e, i⟩ => ?_⟩
  have p := quasiInvertible_truncatedMonomialMatrix (K := (c.pl v).K) (out_of_quasiInvertible_truncatedMonomialMatrix q) (up_inj _ _) q.sim
  have n := near_mul_truncatedMonomialMatrix (out_of_quasiInvertible_truncatedMonomialMatrix q) (B := evG (c.pl v).K a) (B' := fun j y z => (∏ u, ((y.2 u : ℕ) : (v j).k) ^ (h.e.e j u * z.2 u)) * ∏ u, (associatedPoint _ a j y u : (v j).k) ^ (z.1.2 u : ℕ))
    fun j y z z' e => by simp [evG, e, pow_add, Finset.prod_mul_distrib, mul_comm]
  have p' := (i.admissible_gridEvaluation s).mul p
  rw [nodeValuesModPlace, truncatedMonomialMatrix_reduction p, ← Sys.op_mul _ _ _ (i.admissible_gridEvaluation s) p, ← Sys.op_nr _ _ _ p' n, red, c.g.toGlobalLocalConeSystem.red_cp]
  exact convergence_of_nodeValuesModPlace h i (cv v i) e (ι := c.O a) (ν := r.ix) (g := fun j y z => ∏ u, ((y.2 u : ℕ) : (v j).k) ^ (h.e.e j u * z u)) (p'.nr n) fun _ _ _ => rfl
omit h in
theorem Shw.sf {y} (m : Shw G δ a y) (s : SideCondition a) {u i} (l : IsSmallAgainst c.UU i (a.e · u)) :
    c.K.S.op (ι := c.O a) (κ := c.O a) (fun j => truncatedMulMatrix _ _ (diagonal fun _ => MvPolynomial.X u ^ i j)) y = y := by
  have q := fun (K : ℕ → Type) [∀ j, Field (K j)] => quasiInvertible_truncatedMonomialMatrix (K := K) (out_shift l) (fun j x y e => Prod.ext rfl (funext fun u => Fin.ext (add_right_cancel (congrFun e u)))) (.refl _)
  rw [shift_eq_truncatedMonomialMatrix]
  refine eq_of_red (most_le 1 c.sc_D') ((truncatedMonomialMatrix_mem (q _) y).2 m.1) m.1 ?_
  filter_upwards [m.2, most_in] with v h p
  have n := near_mul_truncatedMonomialMatrix (out_shift l) (B := evG (c.pl v).K a) (B' := fun j => diagonal (fun y => ((y.2 u : ℕ) : (v j).k) ^ i j) * evG (c.pl v).K a j) fun j y z z' r => by
    refine Eq.trans ?_ (diagonal_mul _ _ _ _).symm
    simp only [evG, r, pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, if_true]; exact mul_comm _ _
  have q' := ((((p.admissible_gridEvaluation s).mul (q _)).nr n).of_mul (.refl _)).1
  rw [truncatedMonomialMatrix_reduction (q _)]
  exact (op_bij _ (p.admissible_gridEvaluation s)).1 ((op_comm _ (p.admissible_gridEvaluation s) (q _) q' (p.admissible_gridEvaluation s) n _).trans ((congrArg _ h).trans (((c.pl v).S.par_op _ _ _ q' (tight_jetPoint_family p) (tight_jetPoint_family p)
    (.of_forall fun j y z r => by rw [by_contra fun e : y ≠ z => r (diagonal_apply_ne _ e)])).trans h.symm)))
theorem sc_τ : ∀ᶠ j in c.UU, ∀ u, h.e.e j u * (c.τ j + 1) ≤ c.sc 1 j := by
  filter_upwards [h.e_eq, (c.sc_sc 1 (r := 0) (i := 2) (i' := 1) (by omega) (by have := c.E_pos; omega)).le 2, c.τ_pos] with j e l p u
  rw [e]; exact le_trans (by nlinarith) l
include cv in
theorem Shw.mod {y} (m : Shw G δ h.e y) : c.g.m.ms.Mod h.e y := by
  let r : BoxSides c.b V := ⟨fun j _ => c.τ j + 1, fun _ _ => Nat.succ_pos _, card V, c.H₀_ge.mono fun j e => by
    simp only [card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow, Real.log_pow]
    refine mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by positivity)).trans (le_trans ?_ e)) (Nat.cast_nonneg _)
    simpa using Nat.cast_le (α := ℝ).2 (Nat.le_self_pow two_ne_zero (c.τ j))⟩
  have z : ∀ j, card (((c.O h.e).mul r.ix).ι j) = card (ExponentBox₅ fun u => r.e j u * h.e.e j u) := fun j => by simp [Finset.prod_mul_distrib, mul_comm]
  let n : BoxSides c.b V := ⟨fun j u => r.e j u * h.e.e j u, fun _ _ => mul_pos (r.pos _ _) (h.e.pos _ _), by simpa only [z] using ((c.O h.e).mul r.ix).small⟩
  have s : SideCondition n := ((sc_τ h).and c.Q₀_le).mono fun j e u => (mul_comm _ _).trans_le ((e.1 u).trans ((Nat.div_le_self _ _).trans e.2))
  have q : IsQuasiIsomorphism₂ (upM (one c.b) n h.e (blk c.F.L h.e r)) := upMatrix_block_eq_truncatedMonomialMatrix (K := c.F.L) h.e r ▸ quasiInvertible_truncatedMonomialMatrix (ExponentialSizeIndexSets.Lil.zero.congr fun j => Nat.cast_eq_zero.2 (card_eq_zero_iff.2 ⟨fun x => x.2 fun u => by
    have := Nat.mul_le_mul_left (h.e.e j u) (x.1.2 u).2
    have := (x.1.1.2 u).2
    simp only [n, mul_comm (r.e j u), Nat.mul_succ] at *; omega⟩)) (up_inj _ _) (.of_eq (.of_forall fun j => (z j).trans (by simp [n])))
  refine ⟨r, n, fun _ _ => rfl, fun _ => (tendsto_add_atTop_nat 1).comp c.τ_top, fun i u l => (m.up h cv q s).sf s fun a => ?_⟩
  filter_upwards [c.τ_top.eventually_ge_atTop (a * 2)] with j b
  simp only [n, r]
  nlinarith [l j, h.e.pos j u, Nat.mul_le_mul_right (h.e.e j u) b, Nat.mul_le_mul_left a (l j), Nat.mul_le_mul_left a (h.e.pos j u)]
theorem exists_point_for_name (hA : c.Ats) (l : ∀ y, δ y ≤ 2 * k) (g : c.Gd G) : ∃ y, Shw G δ h.e y := by
  obtain ⟨Y⟩ := ex_sum hA l g.1 g.2
  obtain ⟨y, e⟩ := (op_bij c.K.S (admissible_gridEvaluation (a := h.e))).2 (Y.P (associatedPoint _ _))
  exact ⟨y, (evG_mem h.sq ((sc_τ h).mono fun j a u => le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (a u)) y).1 (e ▸ Y.mem _),
    ((Y.red _ h.sq.associatedPoint).and most_in).mono fun v a => (a.2.red_ev h.sq y).symm.trans (e ▸ a.1)⟩
def shR (K : ℕ → Type) [∀ j, CommRing (K j)] (a : BoxSides c.b V) (s : ℕ → V → ℕ) : Mat K (c.O a) (c.O a) := fun j y x => bn _ (fun u => (s j u : K j)) y.2 x.2
theorem sh_cast (K : ℕ → Type) [∀ j, CommRing (K j)] (s) : shR K a s = fun j => intCastMatrix₂ (K j) (shR (fun _ => ℤ) a s j) := by funext j y z; simp [intCastMatrix₂, shR, bn]
theorem ev_sh (K : ℕ → Type) [∀ j, CommRing (K j)] (s j y z) : (evG K a j * intCastMatrix₂ (K j) (shR (fun _ => ℤ) a s j)) y z = ∏ u, ((s j u + (y.2 u : ℕ) : ℤ) : K j) ^ (z.2 u : ℕ) := by
  rw [← congrFun (sh_cast K s) j]
  simpa [BoxValueMatrix, evG, shR, mul_apply, sum_prod_type] using (congrFun₂ (boxValueMatrix_add (a.e j) 0 fun u => (s j u : K j)) y.2 z.2).symm
include cv in
theorem Shw.sh {y} (m : Shw G δ h.e y) {s : ℕ → V → ℕ} (b : ∀ᶠ j in c.UU, ∀ u, s j u ≤ c.sc 2 j) :
    IsLocalReading (c.K.S.op (h.shM s) y) fun v => zp v δ (Vsn (shiftName s G) (associatedPoint _ _)) := by
  let t := shR (fun _ => ℤ) h.e s
  have q : ∀ (K : ℕ → Type) [∀ j, Field (K j)], IsQuasiIsomorphism₂ (k := K) fun j => intCastMatrix₂ _ (t j) := fun K _ => sh_cast (a := h.e) K s ▸ .unit (.of_forall fun j =>
    (isUnit_submatrix_equiv (Equiv.uniqueProd _ Unit) (Equiv.uniqueProd _ Unit)).2 (isUnit_binomialMatrix _ _))
  rw [show h.shM s = fun j => intCastMatrix₂ _ (t j) from Eq.trans (by funext j y x; simp [shR, bn, HullContext.shM, mul_comm]) (sh_cast _ s)]
  refine ⟨boundedElements_mono 1 c.sc_D' _ ((int_mem t (card V * 3) (q _) ?_ y).2 m.1), (m.2.and most_in).mono fun v ⟨a, i⟩ => ?_⟩
  · filter_upwards [b, sc_τ h, c.two_pow, c.Q₀_le] with j b l g o y z
    rw [Nat.cast_mul, mul_assoc, Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
    simp only [t, shR, bn, Int.cast_prod, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
    have : s j u ^ (z.2 u - y.2 u : ℕ) * (z.2 u : ℕ).choose (y.2 u) ≤ 2 ^ (3 * c.sc 1 j) := (Nat.mul_le_mul ((Nat.pow_le_pow_left (((b u).trans ((Nat.div_le_self _ _).trans o)).trans
      (g.2.trans (Nat.pow_le_pow_left (show 3 ≤ 2 ^ 2 by omega) _))) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _))) (Nat.choose_le_two_pow _ _)).trans (by
      rw [← pow_mul, ← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by nlinarith [l u, Nat.mul_le_mul_right (c.τ j) (z.2 u).2.le, (z.2 u).2]))
    rw [← Nat.cast_mul, ← Real.exp_one_pow, abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _)
  have p := (i.admissible_gridEvaluation h.sq).mul (q _)
  refine ((c.pl v).S.cp_iso (ν := one c.b) 1).1.injective ?_
  refine (congrArg _ ((congrArg _ (int_red t (q _) y)).trans ((c.pl v).S.op_mul _ _ (i.admissible_gridEvaluation h.sq) (q _) _).symm)).trans ((copy_operator_comm (c.pl v).S p 1 _).trans
    ((convergence_of_nodeValuesModPlace h i (cv v i) a (ι := (c.O h.e).mul (one c.b)) (w := fun j y u => s j u + (y.1.2 u : ℕ)) (g := fun _ _ _ => 1) (p.kron .one) fun j y z => ?_).trans
      ((copy_point_at_place i fun j y u => s j u + associatedPoint _ h.e j y u).symm.trans (congrArg (fun X => (c.pl v).S.cp 1 (zp v δ X)) (funext₂ fun _ _ => (taylorCoeff_shift _ _ _ _).symm)))))
  exact (mul_one _).trans ((ev_sh _ s j y.1 z.1).trans (one_mul _).symm)
end Rc
open Rc
theorem hull_of_atoms {c : Rc A 𝕂 k ℛ 𝒞} (h : HullContext c V) (hA : c.Ats) (hC : h.CvG) : h.Hul := by
  have cv := fun {σ} [Fintype σ] o (d : σ → ℕ) G (l : HullContext.DepthCondition k d) (g : c.Gd G) v i => (hC v σ o d G i l (g.1 v i)).2
  have ex : ∀ {σ} [Fintype σ] o {d : σ → ℕ} {G}, HullContext.DepthCondition k d → c.Gd G → IsG (dp o d) G h.e (h.hp o d G) := fun o d G l g =>
    @epsilon_spec _ (IsG _ G h.e) ((exists_point_for_name h hA (dp_le l) g).imp fun _ m => ⟨m.1, m.mod h (cv o d G l g), m.2⟩)
  refine ⟨fun o d G l g => have m := ex o l g; ⟨m, fun a r q s => have u := Shw.up h (cv o d G l g) ⟨m.1, m.2.2⟩ q s
      ⟨u.1, ((valAll _ _ _ c.g.m.ms c.H_top V).some.up (ν := one c.b) a h.e r (fun _ => (Algebra.ofId _ _).comp (MvPolynomial.aeval 0)) _ q m.2.1).1, u.2⟩⟩,
    fun o d G G' g l a a' e => ((ex o l a).rq.isLocalReading_renaming h.sq g).eq (ex o l a').rq h.sq (.of_forall fun v I =>
      rename_integerPoint_eq_of_nearlyEq I (a.hq I _) (a'.hq I _) g (.refl _) (fun α _ => ⟨α, rfl⟩) (e.nq I _)),
    fun o d G T l a e => have m := ex o l a; ⟨m.1, m.2.1, fun s b => ((m.rq.isLocalReading_renaming h.sq _).eq (Shw.sh h (cv o d G l a) ⟨m.1, m.2.2⟩ b) h.sq (.of_forall fun v I =>
      rename_integerPoint_eq_of_nearlyEq I (a.hq I _) ((a.hq I fun j y u => s j u + associatedPoint _ h.e j y u).mono fun _ => .imp fun _ => Eq.subst (motive := U.Hat _ _) (taylorCoeff_shift _ _ _ _).symm) _ (.refl _) (fun α _ => ⟨α, rfl⟩)
        ((e s ((b.and c.Q₀_le).mono fun _ b u => (b.1 u).trans ((Nat.div_le_self _ _).trans b.2))).nq I _))).symm⟩, fun o o' d d' G l l' a => ?_⟩
  obtain ⟨v, e, I⟩ := (((ex o l a).rq.ip (ex o' l' a).rq h.sq).and most_in).exists
  exact e.trans (gram_limit_eq_sum_min I (a.hq I _) h.s2_eq fun α => ⟨dp_le l α, dp_le l' α⟩)
theorem hullPoint_exists : HullStatement := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [auxiliary_statement_holds₇ k A dg 𝒮 𝒮₁, hull_jets_as_families k A dg 𝒮 𝒮₁] with C a b 𝕂 ℛ 𝒞 _ _ _ _ c e₁ e₂ e₃ e₄ V _ h _
  have b := b 𝕂 ℛ 𝒞 c e₁ e₂ e₃ e₄ V h
  exact ⟨b, hull_of_atoms h (a 𝕂 ℛ 𝒞 c e₁ e₂ e₃ e₄ h.E3) b⟩

end TranscendenceDegreeOne.E
