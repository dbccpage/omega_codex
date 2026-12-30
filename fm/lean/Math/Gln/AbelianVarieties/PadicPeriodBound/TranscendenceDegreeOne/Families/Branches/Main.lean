import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.GenericTranslateIsometry
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ProjectionsInCone
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part04

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
namespace X
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {b : Base} {dg : Degree A} {L : Type} [Field L] [NumberField L] {W : BoundedHeightWordSystem dg b (cF L)} {V : Type} [Fintype V] [DecidableEq V] {ι : ExponentialSizeIndexSets b}
def pt1 {R : Type} [CommRing R] (ρ : 𝓞 L →+* R) (x : R) : MvPolynomial Bool (𝓞 L) →+* Matrix Unit Unit R :=
  (Matrix.scalar Unit).comp (MvPolynomial.eval₂Hom ρ fun t => cond t 0 x)
def wd (e : BoxSides b V) (i : V) (u : W.L.X (ι.mul e.ix)) : LowPointMatrixWord W (ι.mul e.ix) :=
  .gr (fun _ y => y.2 i) 1 (.op (trI (R := fun _ => MvPolynomial Bool (𝓞 L)) ι e i fun _ => .X false) (.leaf u))
variable {R : ℕ → Type} [∀ j, CommRing (R j)] (S : UltrafilterModuleSystem b R CoverAuxTypeFamily) (red : ∀ {ι}, W.L.X ι → S.X ι) (ρ : ∀ j, 𝓞 L →+* R j) (x : ∀ j, R j) (e : BoxSides b V) (i : V)
abbrev rg : Rdg W := { R := R, S := S, red := red, Ω := one b, ψ := fun j => pt1 (ρ j) (x j) }
theorem branches_on_value : (rg S red ρ x).on (ι := ι.mul e.ix) (κ := ι.mul e.ix) (trI (R := fun _ => MvPolynomial Bool (𝓞 L)) ι e i fun _ => .X false) =
    fun j => trI ι e i x j ⊗ₖ (1 : Matrix ((one b).ι j) _ _) := by
  funext j; ext y z
  simp only [Rdg.on, trI, kroneckerMap, of_apply]
  split_ifs <;> simp [pt1, one_apply, -map_mul, -map_natCast, diagonal_apply]
theorem branches_on_variable : (rg S red ρ x).IsModuleOnCurveFibre (.X true) ρ x := ⟨1, .of_forall fun j => ⟨le_rfl, by simp [pt1], by simp [pt1, smul_one_eq_diagonal], fun _ => by simp [pt1, smul_one_eq_diagonal]⟩⟩
theorem evaluation_eq_copies_translate (u : W.L.X (ι.mul e.ix)) : (rg S red ρ x).ev (wd e i u) = S.cp 1 (tg S e i x (red u)) := by
  rw [← graded_copy_left, ← op_copies_left (nearlyInvertible_translationMatrix e x), ← branches_on_value S red ρ]; rfl
theorem branches_fit_of_mem {H : ℕ → ℝ} (h : ∀ᶠ j in (b.U : Filter ℕ), e.e j i ≤ H j) {u : W.L.X (ι.mul e.ix)} (m : u ∈ W.K H _) : (rg S red ρ x).Fit H (wd e i u) :=
  ⟨fun _ _ _ _ => rfl, ⟨branches_on_value (ι := ι) S red ρ x e i ▸ qk (nearlyInvertible_translationMatrix e x) _, h.mono fun j h μ => by
    have a : ∀ z : Fin (e.e j i), ((z : ℕ) : ℝ) ≤ H j := fun z => (Nat.cast_le.2 z.2.le).trans h
    have t : ∀ y z, ∃ s ≤ 2 ^ (z.2 i : ℕ), trI (R := fun _ => MvPolynomial Bool (𝓞 L)) ι e i (fun _ => .X false) j y z = .monomial (.single false (z.2 i - y.2 i)) (s : ℕ) := fun y z => by
      rw [trI]; split_ifs
      exacts [⟨_, Nat.choose_le_two_pow _ _, by rw [← MvPolynomial.C_mul_X_pow_eq_monomial, map_natCast]⟩, ⟨0, Nat.zero_le _, by simp⟩]
    refine ⟨fun y z => ?_, fun y z σ => ?_⟩ <;> obtain ⟨s, l, t⟩ := t y z
    · exact t ▸ (Nat.cast_le.2 ((MvPolynomial.totalDegree_monomial_le _ _).trans ((Finsupp.sum_single_index rfl).trans_le (Nat.sub_le _ _)))).trans (a (z.2 i))
    · rw [map_apply, t, MvPolynomial.coeff_monomial]
      split_ifs
      · refine le_trans (by simpa using (Nat.cast_le (α := ℝ)).2 l) ((pow_le_pow_left₀ zero_le_two (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_)
        rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.2 (a _)
      · simpa using (Real.exp_pos _).le⟩, m⟩
end
variable {π : c.Pt p} {e : BoxSides c.b c.V} {ι : ExponentialSizeIndexSets c.b} {i : Fin n} {Λ : π.Loc} {x : ℂ_[p]} {H : ℕ → ℕ}
theorem num (hC : 2 * c.h ≤ c.C) {C : ℕ} {s ρ₀ : ℕ → ℕ} (h : ∀ᶠ j in c.UU, Free x (s j) (ρ₀ j) ∧ H j ^ (C + 1) ≤ s j ∧ s j * (ρ₀ j + s j) ≤ π.r j ∧ π.r j ≤ c.Q j ∧ c.τ j ^ c.C ≤ H j) :
    ∀ᶠ j in c.UU, c.τ j ^ 4 ≤ H j ∧ H j ≤ π.r j ∧ max (c.b.H₀ j ^ 2) (H j) = H j := by
  filter_upwards [h, c.τ_pos, c.H₀_sq] with j h t q
  have a : ∀ m ≤ c.C, c.τ j ^ m ≤ H j := fun m l => (Nat.pow_le_pow_right t l).trans h.2.2.2.2
  exact ⟨a 4 (by have := c.CE.2.2.1; omega), ((Nat.le_self_pow C.succ_ne_zero _).trans h.2.1).trans (((Nat.le_mul_self _).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))).trans h.2.2.1), max_eq_right (q ▸ Nat.cast_le.2 (a _ hC))⟩
theorem dist_genericTranslate_reduction (hC : 2 * c.h ≤ c.C) (f : π.Fre i x H) (hx : ∀ j, x ∈ PadicFieldIntegerSubring (π.o.k j)) (sm : Λ.SideSmallnessCondition e H) {u u'} (m : u ∈ Lw e H ι) (m' : u' ∈ Lw e H ι) :
    dist (tg π.w.S e (Sum.inl i) (fun j => π.o.π j ⟨x, hx j⟩) (π.w.D.red u)) (tg π.w.S e (Sum.inl i) (fun j => π.o.π j ⟨x, hx j⟩) (π.w.D.red u')) = dist u u' := by
  obtain ⟨-, -, C, s, ρ₀, G, h⟩ := f
  have n := num hC h
  have sq : ∀ j, c.b.H₀ j ≤ max (c.b.H₀ j ^ 2) (H j) := fun j => le_max_of_le_left (le_self_pow₀ (c.b.ge j) two_ne_zero)
  obtain ⟨E, hE⟩ := G (.X true) x hx s ρ₀ (fun j => max (c.b.H₀ j ^ 2) (H j)) _ (wd e (Sum.inl i) u) (wd e (Sum.inl i) u')
    ⟨fun _ => _, 1, fun _ => plus_ker (Y := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩, fun _ => one_pos⟩ (by rw [MvPolynomial.map_X]; exact MvPolynomial.X_prime) ⟨1, one_pos, by simp⟩
    (c.heightBound_admissible H) (tendsto_atTop_mono sq H_top) (fun j => by simpa using sq j) ⟨2, by
      filter_upwards [n, h, c.eventually_logScale_le₂, c.H₀_ge, c.τ_pos] with j n h l g t
      rw [n.2.2]
      exact (Real.log_le_log (Nat.cast_pos.2 ((pow_pos t 4).trans_le n.1)) (Nat.cast_le.2 (n.2.1.trans h.2.2.2.1))).trans
        (l.trans (by nlinarith [(Nat.one_le_cast (α := ℝ)).2 t]))⟩ (by
      filter_upwards [n, h, c.eventually_logScale_le₂, c.τ_top.eventually_ge_atTop (2 ^ C + 2), π.ok] with j n h l t o
      refine ⟨h.1, ?_, h.2.2.1⟩
      have t' : (2 : ℝ) ≤ c.τ j := by exact_mod_cast le_trans (Nat.le_add_left _ _) t
      have a : Real.log ((π.r j * Module.finrank ℚ_[p] (π.o.k j) : ℕ) : ℝ) ≤ H j := by
        haveI := (π.o.fin j).1
        refine (Real.log_le_log (Nat.cast_pos.2 (mul_pos (π.o.fin j).2.1 Module.finrank_pos)) (Nat.cast_le.2 (Nat.mul_le_mul h.2.2.2.1 o.2.2.2.1))).trans ?_
        rw [← pow_succ', Nat.cast_pow, Real.log_pow]
        refine (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)).trans (le_trans ?_ (Nat.cast_le.2 n.1))
        push_cast; nlinarith [sq_nonneg ((c.τ j : ℝ) ^ 2 - 2), sq_nonneg ((c.τ j : ℝ) - 2)]
      rw [n.2.2, ← Nat.cast_mul]
      refine (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (show _ ≤ 2 * (H j : ℝ) by linarith) C).trans ?_
      exact_mod_cast le_trans (by rw [mul_pow, pow_succ']; exact Nat.mul_le_mul_right _ (le_trans ((Nat.le_add_right _ _).trans t) ((Nat.le_self_pow four_ne_zero _).trans n.1))) h.2.1)
  obtain ⟨L⟩ := valAll _ _ _ c.S H_top c.V
  obtain ⟨a, ha, d⟩ := gen_iso (V := c.V) (i := Sum.inl i) c.S e L m.1.2.1 m'.1.2.1 E
  have w : ∀ᶠ j in c.UU, (e.e j (Sum.inl i) : ℝ) ≤ max (c.b.H₀ j ^ 2) (H j) := (sm.and c.τ_pos).mono fun j a =>
    le_max_of_le_right (Nat.cast_le.2 ((Nat.le_mul_of_pos_right _ (pow_pos a.2 4)).trans (a.1.1 _)))
  have := (hE _ _ _ _ a ha (branches_on_variable _ _ _ _) (branches_on_variable _ _ _ _) (branches_fit_of_mem _ _ _ _ _ _ w m.2) (branches_fit_of_mem _ _ _ _ _ _ w m'.2)).2.1
  rw [evaluation_eq_copies_translate, evaluation_eq_copies_translate, evaluation_eq_copies_translate, evaluation_eq_copies_translate, ((lw _).cp_iso 1).1.dist_eq, ((lw _).cp_iso 1).1.dist_eq] at this
  exact this.trans d
theorem iso (Y : Hy π e) (hC : 2 * c.h ≤ c.C) (f : π.Fre i x H) (hx : ∀ j, x ∈ PadicFieldIntegerSubring (π.o.k j)) (ex : Λ.SidesAgreeExceptOrderOne e (· = i)) (sm : Λ.SideSmallnessCondition e H) : IsoOn (Lw e H ι) Λ.bar := by
  obtain ⟨ν, g, C, Θ, Θ₀, y, q, t, h⟩ := Y.ws.brn _ ι i x (fun j => π.o.π j ⟨x, hx j⟩) (up1_ex Y ex) f.1 (.of_forall fun j => ⟨_, rfl⟩)
  have d : ∀ u ∈ Lw e H ι, ∀ u' ∈ Lw e H ι, dist (Λ.bar u) (Λ.bar u') = dist u u' := fun u m u' m' => by
    have p := fun u F => (pl _).gr (ι := ι.mul (up1 Y i Λ).o.ix) (ν := ν) (fun _ a => a.1.2 i) 1 _ _ (fb _) (h u F).1
    have s := dist_blocks_eq_of_le (p u m.1) (p u' m'.1)
    rw [growth_bound (ι := (ι.mul c.β).mul e.ix) (d := fun _ a => a.2 (Sum.inl i)) q (t.mono fun _ a => a.2), growth_bound (ι := (ι.mul c.β).mul e.ix) (d := fun _ a => a.2 (Sum.inl i)) q (t.mono fun _ a => a.2),
      ((lw _).op_iso _ q).1.1.dist_eq, dist_genericTranslate_reduction hC f hx sm m m'] at s
    obtain ⟨⟨z, a⟩, k⟩ := pieces_of_graded_eq_copies (key Y ex m.1) (h u m.1).2.1
    obtain ⟨⟨z', a'⟩, k'⟩ := pieces_of_graded_eq_copies (key Y ex m'.1) (h u' m'.1).2.1
    have : ∀ᶠ q in JetModuleSystems.most Λ.B, dist (z q) (z' q) = dist u u' := by
      filter_upwards [k z a, k' z' a', most_emb g C (t.mono fun _ a => a.1) (s (((h u m.1).2.2 u' m'.1).mono fun q l =>
        le_trans (by simpa using ((lw _).gr_lip _ _).1.dist_le_mul _ _) l))] with q k k' l
      rw [← ((lw _).cp_iso (ν := (t₁ e i).ix) 1).1.dist_eq, ← k, ← k']
      exact ((reindex_isometry_surjective _).1.1.dist_eq _ _).trans l
    exact (((pl _).le _ _ _ _ _ a a').1 (this.mono fun _ => le_of_eq)).antisymm (((pl _).le _ _ _ _ _ a a').2.1 (this.mono fun _ => ge_of_eq))
  have F := c.bk.cn ι e ex.1
  have k := c.isCone_boundCone H ((ι.mul c.β).mul e.ix)
  have z : Λ.bar (0 : c.S.X ((ι.mul c.β).mul e.ix)) = 0 := by
    have := (reduction_laws_on_family Y ex).const ι 0
    rwa [((lw _).cp_iso 1).zero, ((lw _).cp_iso 1).zero, nrm_eq_zero.1 (((π.w.D.laws.lip ι).2.1 0).1.trans nrm_zero), ((lw _).cp_iso 1).zero, ((lw _).cp_iso 1).zero] at this
  exact See.isoOn ⟨F.2.inter (c.isClosed_boundCone H _), ⟨⟨F.1.1, k.1⟩, fun r u m => ⟨F.1.2.1 r u m.1, k.2.1 r u m.2⟩, fun u m u' m' => ⟨F.1.2.2 u m.1 u' m'.1, k.2.2 u m.2 u' m'.2⟩⟩,
    fun u m => by have := d u m 0 ⟨F.1.1, k.1⟩; rwa [z] at this, d⟩
end X
theorem branches_of_whole_jets_isometric (h : WholeJetsIsometricOnLow) (w : BranchesFirstProperty) : BranchesSecondProperty := fun k A dg S S₁ => by
  filter_upwards [h k A dg S S₁, w k A dg S S₁] with C h w K₀ n g Φ K _ l δ Ax _ _ c a₁ a₂ a₃ a₄ a₅ p _ π e i Λ x r
  exact X.reduction_laws_on_family ⟨w K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ p π e r, fun Λ W => (h K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ p π e Λ W r).1⟩ x
theorem bar_of (h : WholeJetsIsometricOnLow) (w : BranchesFirstProperty) (o : BranchesConclusion) : ValueAlongCurveStatement := fun k A dg S S₁ => by
  filter_upwards [h k A dg S S₁, w k A dg S S₁, o k A dg S S₁] with C h w o K₀ n g Φ K _ l δ Ax _ _ c a₁ a₂ a₃ a₄ a₅ p _ π e i x H f
  have r : Le' (c := c) 4 1 (π.r ·) := let ⟨_, _, _, _, _, _, t⟩ := f
    (X.num (a₄ ▸ a₅) t).mono fun j a => by simpa using (Nat.cast_le (α := ℝ)).2 (a.1.trans a.2.1)
  have Y : X.Hy π e := ⟨w K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ p π e r, fun Λ W => (h K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ p π e Λ W r).1⟩
  exact ⟨o K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ p π e i x H f, fun Λ ex sm => ⟨X.reduction_laws_on_family Y ex, fun hx ι => X.iso Y (a₄ ▸ a₅) f hx ex sm⟩⟩

end TranscendenceDegreeOne.E
