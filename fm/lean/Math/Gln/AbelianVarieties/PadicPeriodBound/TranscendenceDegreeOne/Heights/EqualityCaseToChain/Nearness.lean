import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.ShortColumnMultiple
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Variance

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt X TE
open JetTheory (NameSampleSpace Ren coord iv nm)
open HadamardCones (IsometryFamily)
open MumfordTateTateForms.LU.S (Tiny jt)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace FN
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
variable {s : Bse c p} (χ : s.Cut)
theorem o₁_id {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {ι ν : ExponentialSizeIndexSets c.b} {t : Mat R ι ι} (h : ∀ j, t j = 1) (z) : o₁ S ν t z = z := by
  simp only [o₁, h, one_kronecker_one]; exact (lw S).op_one z
theorem mx1 {R α : Type} [CommRing R] [DecidableEq α] : mx R (1 : Equiv.Perm α) = 1 := by ext; simp [mx, one_apply]
theorem nearness_dependence_on_base (i) {σ : Type} (G : ℕ → σ → PolynomialsIn c.V) : Dep c.toRc (Base (c := c)) fun j ω x => mm s i j ω • G j x := short_column_multiple_dependence s i fun j x α => x • G j α
theorem add_eq {σ : Type} [Fintype σ] (N : c.PartialDegreeName c.V σ) {R R' : Nam c.V σ} {j} (e : R j = R' j) : N.add R j = N.add R' j := by simp only [PartialDegreeName.add, e]
theorem ap_eq {σ σ' : Type} [Fintype σ'] {t t' : NameMap₂ c.V σ σ'} (R) {j} (e : t j = t' j) : t.ap R j = t'.ap R j := funext fun _ => by simp only [NameMap₂.ap, e]
theorem blk1 {u u'} (m : u ∈ s.L) (m' : u' ∈ s.L) {y y'} (a : s.π.w.S.IsDirectSumOfPieces (χ.Λ'.bar u) y) (a' : s.π.w.S.IsDirectSumOfPieces (χ.Λ'.bar u') y') :
    ∀ᶠ q in most χ.Λ'.B, ∀ r, dist (y q) (s.π.w.S.ren r (y' q)) ≤ dist u (c.S.ren r u') :=
  ((s.bar _ (ex' χ)).1.blk _ u m.1 u' m'.1 y y' a a').mono fun q h r => by
    have := h r fun _ => 1
    rwa [o₁_id fun _ => mx1, o₂, o₁_id fun _ => by rw [mx1, one_kronecker_one]] at this
theorem fix1 {u} (m : u ∈ s.L) {y} (a : s.π.w.S.IsDirectSumOfPieces (χ.Λ'.bar u) y) : ∀ᶠ q in most χ.Λ'.B, ∀ r, c.S.ren r u = u → s.π.w.S.ren r (y q) = y q :=
  (blk1 χ m m a a).mono fun q h r e => (dist_le_zero.1 (by simpa [e] using h r)).symm
variable {ψ : PolynomialModuleFamily c.F.L (Fin n) χ.Λ'.o.ix} (J : IsJ (c := c.toRc) χ.Λ'.o ψ) (F : s.Kf) {y} (a : s.π.w.S.IsDirectSumOfPieces (χ.Λ'.bar s.T.u) y)
include J F a
theorem src {σ : Type} [Fintype σ] {M : c.PartialDegreeName c.V σ} (d : c.DisjointNames M.I s.N.I) (d' : c.DisjointNames M.I (Base (c := c))) : ∀ᶠ q in most χ.Λ'.B,
    0 ≤ ip (y q) (β χ ψ q (s.h.hp false (fun _ => 2 * k) M.G)) ∧ ∀ t, c.toRc.Lo s.N.K (NameMap₂.ap t M.G) → (br χ q J).IsHullArrow s.N (y q) t false (fun _ => 2 * k) M := by
  have D : HullContext.DepthCondition k fun _ : σ => 2 * k := fun _ => le_rfl
  obtain ⟨B, I, G, -⟩ := s.bar _ (ex' χ)
  obtain ⟨m, -, i, e, -⟩ := F.hw σ M d'
  obtain ⟨𝒯, t⟩ := eqv_x (tl s) M
  have t := (t false _ D).1
  have b : s.π.w.S.IsDirectSumOfPieces (χ.Λ'.bar (s.hw M.G)) fun q => β χ ψ q (s.h.hp false (fun _ => 2 * k) M.G) :=
    G (dp' s) _ ψ (ce χ) s.t c.F₁ 1 𝒯 _ (ex' χ) J (short_column_multiple_isLittleO χ).2 ((nr χ).mono fun j a q => a q _ (.tail _ (.head _))) s.up _ t e m.1 (B.val _ _ m.1).1
  have u := s.T.mem.1
  have P := s.T.pos.2 σ M _ _ d d' D i
  have x := fun r => (pl s.π.w.S).box _ _ _ _ r a b
  have N : nrm (s.hw M.G) = nrm (s.h.hp false (fun _ => 2 * k) M.G) := by
    rw [e, spread_isometry.nrm_eq, hy, ((lw c.S).op_iso _ s.up).1.nrm_eq, ((lw c.S).cp_iso _).nrm_eq]
  filter_upwards [fix1 χ (F.cn.2.2 _ u _ m) (((I _).2 _ u _ m).2.symm ▸ (x 1).1), eventually_countable_forall.2 fun i : ℕ =>
    blk1 χ (F.cn.2.1 (i + 1 : ℝ≥0)⁻¹ _ u) m (((I _).1 _ _ u).symm ▸ (x _).2) b] with q h h'
  exact ⟨pos_of P.1 (((br χ q J).sh _ _ t.2.1 t.2.1).2.trans N.symm) fun i => by simpa only [renaming_one_apply₂] using h' i 1, fun t l => h _ (P.2 t (fun _ => rfl) l)⟩
abbrev BlockIndexedMap (q : ∀ j, χ.Λ'.B.ι j) : NameMap₂ c.V ((Uz δ).σ g δ) χ.J := fun j => (χ.S j).map (auxiliaryTransform ((q j).2 ·))
abbrev BlockIndexedNames (i : ℕ) (q : ∀ j, χ.Λ'.B.ι j) : Nam c.V ((Uz δ).σ g δ) := fun j ω α => mm s i j ω • auxiliaryTransform ((q j).2 ·) (s.T.pr.F j α)
theorem two (L : MumfordTateTateForms.LU.S.TruncationLowPolynomialProperty) (T : s.h.Two) : ∀ᶠ q in most χ.Λ'.B, ∀ z, z = Z (br χ q J) s.N (BlockIndexedMap χ q) 1 (y q) χ.ξ →
    dist (y q) z ^ 2 ≤ 16 * card χ.J * (2 * k * s.h.s2) ∧ ∀ i, s.π.w.S.ren (s.N.add (BlockIndexedNames χ i q)) z = z := by
  have b : ∀ᶠ j in c.UU, c.κ j ≤ (c.κ ^ 20) j ∧ (c.κ ^ 20) j ≤ c.κ j ^ c.E := ((num s).and (TE.big s.N)).mono fun j a =>
    ⟨Nat.le_self_pow (by omega) _, (Nat.pow_le_pow_right (by omega) (by omega)).trans (a.1.2.2.2.2.2.2.2.1.trans a.2.2)⟩
  obtain ⟨M, e, d⟩ := (s.hul.1.new ((Uz δ).σ g δ) (s.N.I ⊔ Base (c := c) ⊔ all χ.ξ)).1 _ b
  obtain ⟨M', e', d'⟩ := (s.hul.1.new χ.J (s.N.I ⊔ Base (c := c) ⊔ all χ.ξ)).1 _ b
  obtain ⟨d, o⟩ := namesDisjoint_sup_right.1 d
  obtain ⟨d', o'⟩ := namesDisjoint_sup_right.1 d'
  have lo : ∀ {σ : Type} [Fintype σ] (M : c.PartialDegreeName c.V σ), M.K = c.κ ^ 20 → c.toRc.Lo s.N.K M.G := fun M e => lo_mono (s.hul.1.lo M).1 ((num s).mono fun j a => by
    rw [e, ← pow_mul]; exact (Nat.pow_le_pow_right (by omega) (by omega)).trans a.2.2.2.2.2.2.2.1)
  filter_upwards [fix1 χ s.T.mem.1 a, src χ J F a (namesDisjoint_sup_right.1 d).1 (namesDisjoint_sup_right.1 d).2, src χ J F a (namesDisjoint_sup_right.1 d').1 (namesDisjoint_sup_right.1 d').2] with q f h h' z hz
  have lS : c.IsLowMap s.N.K (BlockIndexedMap χ q) := lo_low (((num s).and (low χ L)).mono fun j a => ⟨(Nat.pow_le_pow_right (by omega) (by omega)).trans a.1.2.2.2.2.2.2.2.1,
    fun _ x => by have := ((a.2 (q j)).2 x.2).2 x.1; rwa [← centre_shift_eq_shift_by_vector] at this⟩)
  have := T _ _ _ (br χ q J) _ _ s.N M M' χ.ξ (s.N.I ⊔ Base (c := c)) (y q) (BlockIndexedMap χ q) z
    ((mem_fix_keeps_iff _).2 fun r m => f r (F.kp r (keepsNames_mono m sub_l) (keepsNames_mono m sub_r))) (χ.off.2.2.mono fun _ a => ⟨Finset.subset_union_left, a⟩)
    (fun R m m' => f _ (s.T.wrap R m m')) d' d (fun i => namesDisjoint_sup_right.2 ⟨χ.off.1 i, χ.off.2.1 i⟩) (fun i => namesDisjoint_symm (namesDisjoint_mono o' (sub_all _ i)))
    (fun i => namesDisjoint_symm (namesDisjoint_mono o (sub_all _ i))) h'.1 h.1 (h'.2 _ (lo_ap (TE.big _) lS (lo M' e')))
    (h.2 _ (by rw [one_ap]; exact lo M e)) hz
  refine ⟨this.1, fun i => ?_⟩
  have w := low χ L
  convert this.2 _ _ (column_fit_of_disjoint i (namesDisjoint_sup_right.1 d).2 e (w.mono fun j a => (a (q j)).1)).2 (column_fit_of_disjoint i (namesDisjoint_sup_right.1 d').2 e' (w.mono fun j a m => ((a (q j)).2 m).1)).2
    (fr_of (nearness_dependence_on_base i _) (namesDisjoint_symm s.dj)) (fr_of (nearness_dependence_on_base i _) (namesDisjoint_symm s.dj)) (star χ q J L i (namesDisjoint_sup_right.1 d).2 e) (ol χ q J L i (namesDisjoint_sup_right.1 d').2 e') using 3
  funext j ω α
  simp [NameMap₂.ap, mulVec, dotProduct, centre_shift_eq_shift_by_vector, sq, mul_sub, Finset.mul_sum, mul_left_comm]
omit F a in
theorem mean_grading_preserves_relation {x y} (a : s.π.w.S.IsDirectSumOfPieces x y) : s.π.w.S.IsDirectSumOfPieces ((χ.E _).av (s.π.w.S.gr (ι := χ.Λ'.I c.F₁) (fun _ x => equivFin _ x.2) (fun j x => χ.sh 0 j (x.2.2 ·)) x))
    fun q => Z (br χ q J) s.N (BlockIndexedMap χ q) 1 (y q) χ.ξ := by
  have := pieces_mean (piece_graded a fun j q => χ.sh 0 j (q.2 ·)) (fun i => χ.ξ.sw i.1 i.2) (fun _ => s.law.rename_iso _) fun _ => s.law.rename_iso _
  have e : ∀ q : ∀ j, χ.Λ'.B.ι j, (fun j => χ.sh 0 j ((q j).2 ·)) = s.N.add ((BlockIndexedMap χ q).ap (χ.ξ.x c.V 1 0)) := fun q => funext fun j => by
    unfold Bse.Cut.sh
    exact add_eq _ (ap_eq _ rfl)
  refine ((X.pl _).congr _ _ _ this).2 (.of_forall fun q => ?_)
  beta_reduce
  rw [e, TE.Z, HullContext.Br.sw]
end FN
open FN
theorem nearness_holds : NearnessStatement := fun L _ n g Φ K _ A l k δ Ax _ _ c p _ s F T χ => by
  obtain ⟨ψ, J⟩ := (s.hul.2.2.2.2.2.ex χ.Λ'.o).1
  obtain ⟨y, a⟩ := ((s.bar _ (ex' χ)).1.val _ _ s.T.mem.1.1).2.2.1
  have t := two χ J F a L T
  have u := mean_grading_preserves_relation χ J a
  refine ⟨?_, fun i => ?_⟩
  · have z : 0 ≤ 16 * card χ.J * (2 * k * s.h.s2) := by
      have := ge_of_tendsto s.s2.1 (.of_forall fun j => div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
      positivity
    exact (Real.le_sqrt dist_nonneg z).1 (((X.pl _).le _ _ _ _ _ a u).1 (t.mono fun q t => Real.le_sqrt_of_sq_le (t _ rfl).1))
  let E : ∀ j, χ.Λ'.B.ι j → Equiv.Perm ((c.F₁.mul χ.Λ'.o.ix).ι j) := fun j q => ((((c.eF j).trans (Equiv.mulRight
    (PeriodBoundGradedLattices.unitOrOne₂ (trs i (χ.Λ'.sh j q.1) (s.T.n₁ j • s.lam j))))).trans (c.eF j).symm).prodCongr (.refl _)).prodCongr (.refl _)
  have w := mean_grading_preserves_relation χ J (pieces_permute (piece_graded a fun j q => s.N.add (fun j' ω α => mm s i j' ω • auxiliaryTransform (q.2 ·) (s.T.pr.F j' α)) j) E)
  have e₀ : ∀ q : ∀ j, χ.Λ'.B.ι j, (fun j => s.N.add (fun j' ω α => mm s i j' ω • auxiliaryTransform ((q j).2 ·) (s.T.pr.F j' α)) j) = s.N.add (BlockIndexedNames χ i q) :=
    fun q => funext fun j => add_eq _ rfl
  simp only [e₀] at w
  have e := eq_of_pieces_eventually_eq (pieces_permute u E) w (t.mono fun q t => by
    have B := br χ q J
    have dB : Dep c.toRc (Base (c := c)) (BlockIndexedNames χ i q) := nearness_dependence_on_base i _
    have f : c.Fr s.N.I (BlockIndexedNames χ i q) := fr_of dB (namesDisjoint_symm s.dj)
    have o := (reindex_isometry_surjective (S := s.π.w.S) fun j => E j (q j)).1
    have r := fun g => s.law.rename_operator_comm g _ (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv fun j => E j (q j))
    rw [← (t _ rfl).2 i, parts_lemma67 (swap_comm_act_nameAdd B (tl s) χ.off.2.1 χ.off.1 f dB) (B.iso _), parts_lemma67 (by rintro _ ⟨_, rfl⟩ x; exact (r _ _).symm) o,
      act_add_comm B (tl s) f (fr_x χ.off.1 (.of_forall fun _ => le_rfl) 0), om, ← r])
  refine le_trans ?_ (s.T.long χ.Λ' s.i i (ex' χ) (fun j => (χ.ex.2.2.2.2 j).2) (χ.ok.mono fun _ a => a.1))
  refine (congrArg (dist · _) e).trans_le (((χ.E _).lipschitzWith_one_mean.comp (s.law.gr_lip _ _).1).dist_le_mul _ _ |>.trans_eq ?_)
  rw [mul_one, NNReal.coe_one, one_mul]; rfl

end TranscendenceDegreeOne.E
