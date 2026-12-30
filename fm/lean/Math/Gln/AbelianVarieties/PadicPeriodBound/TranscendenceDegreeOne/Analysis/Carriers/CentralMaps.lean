import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ConjugateMoves
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsAtReading
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.ComplexModules

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx
open MumfordTateTateForms.N (mx)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {ι κ μ ν : ExponentialSizeIndexSets c.b} {e e' e'' : BoxSides c.b c.V} {s s' s'' : ℕ → ℕ} {h h' : c.IntegralMapPair}
section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem mk_sd (f : ℕ → V → ℕ) (a : ∀ᶠ j in c.UU, ∀ u, 0 < f j u ∧ f j u ≤ c.Q j ^ (2 * k)) : ∃ e : BoxSides c.b V, ∀ᶠ j in c.UU, ∀ u, e.e j u = f j u := by
  refine ⟨⟨fun j u => max 1 (f j u), fun _ _ => lt_max_of_lt_left one_pos, (2 * k * card V : ℕ) * 2, ?_⟩, a.mono fun j a u => max_eq_right (a u).1⟩
  filter_upwards [a, c.eventually_logScale_le₂, c.H₀_ge, c.τ_pos] with j a p q t
  have t : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 t
  have b : card (ExponentBox₅ fun u => max 1 (f j u)) ≤ c.Q j ^ (2 * k * card V) := by
    simp only [card_pi, Fintype.card_fin, pow_mul _ (2 * k)]
    exact Finset.prod_le_pow_card _ _ _ fun u _ => (max_eq_right (a u).1).trans_le (a u).2
  refine (Real.log_le_log (by simp only [card_pi, Fintype.card_fin]; exact_mod_cast Finset.prod_pos fun _ _ => lt_max_of_lt_left one_pos) (Nat.cast_le.2 b)).trans ?_
  rw [Nat.cast_pow, Real.log_pow, mul_assoc _ (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (le_trans p (mul_le_mul_of_nonneg_left ((le_self_pow₀ t two_ne_zero).trans q) zero_le_two)) (Nat.cast_nonneg _)
variable {a a' r : BoxSides c.b V}
theorem up_comm (p : ∀ j, r.ix.ι j → MvPolynomial V K) (t : MatrixSequence κ ι) (j) :
    upM (R := fun _ => K) κ a' a p j * (t j ⊗ₖ (1 : Matrix (a.ix.ι j) (a.ix.ι j) K)) ⊗ₖ (1 : Matrix (r.ix.ι j) (r.ix.ι j) K) =
      t j ⊗ₖ (1 : Matrix (a'.ix.ι j) (a'.ix.ι j) K) * upM (R := fun _ => K) ι a' a p j := by
  ext y x; simp [upM, Matrix.mul_apply, sum_prod_type, one_apply, mul_comm]
theorem quasiIsometry_of_exponent_quotient (d : ∀ᶠ j in c.UU, ∀ u, r.e j u = a'.e j u / a.e j u) (t : ∀ u, Tendsto (fun j => ((a.e j u * r.e j u : ℕ) : ℝ) / a'.e j u) c.UU (𝓝 1)) :
    c.S.AsymptoticMatrixCondition (upM ι a' a (JetModuleSystems.blk (fun _ => K) a r)) := by
  have b : ∀ᶠ j in c.UU, ∀ u (x : Fin (a.e j u)) (q : Fin (r.e j u)), (x + a.e j u * q) % a'.e j u = x + a.e j u * q := d.mono fun j d u x q =>
    Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [x.2, q.2, Nat.succ_le_of_lt q.2]) (d u ▸ Nat.mul_div_le (a'.e j u) (a.e j u) : a.e j u * r.e j u ≤ _))
  have s : (a.ix.mul r.ix).Sim a'.ix := by
    have := (tendsto_finset_prod Finset.univ fun u _ => t u).const_sub 1
    rw [Finset.prod_const_one, sub_self] at this
    refine ExponentialSizeIndexSets.Sim.symm (this.congr fun j => ?_)
    rw [sub_div, div_self (a'.ix.pos j).ne', Finset.prod_div_distrib]
    simp [Finset.prod_mul_distrib]
  refine (PeriodBoundConeSystems.IsQuasiIsomorphism₂.mx (ι := (ι.mul a.ix).mul r.ix) (κ := ι.mul a'.ix) (e := fun j x => (x.1.1, fun u => ⟨(x.1.2 u + a.e j u * x.2 u) % a'.e j u, Nat.mod_lt _ (a'.pos j u)⟩))
    (b.mono fun j b x x' z => ?_) ((ExponentialSizeIndexSets.Sim.of_eq (κ := ι.mul (a.ix.mul r.ix)) (.of_forall fun _ => card_congr (Equiv.prodAssoc _ _ _))).trans
      ((ExponentialSizeIndexSets.Sim.refl ι).mul s))).nr (.of_eq (b.mono fun j b => ?_))
  · have w : ∀ u, (x.1.2 u : ℕ) + a.e j u * x.2 u = x'.1.2 u + a.e j u * x'.2 u := fun u => by
      rw [← b, ← b u (x'.1.2 u)]; exact congrArg Fin.val (congrFun (congrArg Prod.snd z) u)
    have w' : ∀ u, x.1.2 u = x'.1.2 u := fun u => Fin.ext (by simpa [Nat.mod_eq_of_lt] using congrArg (· % a.e j u) (w u))
    exact Prod.ext (Prod.ext (Prod.ext_iff.1 z).1 (funext w')) (funext fun u => Fin.ext (Nat.eq_of_mul_eq_mul_left (a.pos j u) (Nat.add_left_cancel (w' u ▸ w u))))
  · ext1 y x
    rw [upM, JetModuleSystems.blk, show ∏ u, MvPolynomial.X u ^ (a.e j u * x.2 u) = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun u => a.e j u * x.2 u) (1 : K) by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial,
      one_mul, ← ite_and]
    unfold MumfordTateTateForms.N.mx
    congr 1
    exact propext (Prod.ext_iff.trans (and_congr .rfl (by simp only [funext_iff, Fin.ext_iff, b]; simp [Finsupp.ext_iff, mon, eq_comm, add_comm])))
end
variable (i : c.WindowInRange v) (o : 2 * c.h ≤ c.C)
include i
theorem wt_pos : ∀ᶠ j in c.UU, 1 ≤ c.wt (Rc.pw v 1) j := by
  filter_upwards [Rc.WindowInRange.wt i, (c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0] with j a b
  exact a.1 ▸ Nat.mul_pos (pow_pos (v j).p.2.pos _) b
theorem th_num (t : Thin v e s) : ∀ᶠ j in c.UU, 0 < c.τ j ∧ c.τ j ^ c.C ≤ s j ∧ c.wt (Rc.pw v 1) j ≤ s j ∧ 0 < s j ∧ s j ≤ c.Q j ^ (2 * k) := by
  filter_upwards [wt_pos i, t.2.1, t.2.2, c.τ_pos] with j a b d p
  have b : c.wt (Rc.pw v 1) j * c.τ j ^ c.C ≤ s j := by exact_mod_cast b
  have d : s j * c.τ j ^ c.C ≤ c.Q j ^ (2 * k) := by exact_mod_cast d
  have q := pow_pos p c.C
  exact ⟨p, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
theorem ex_up (t : Thin v e s) (t' : Thin v e' s') (p : Le' (c := c) 1 (s ·) (s' ·)) : ∃ r, c.S.AsymptoticMatrixCondition (upM ι e' e (JetModuleSystems.blk (fun _ => K) e r)) := by
  have p : ∀ᶠ j in c.UU, s j * c.τ j ≤ s' j := p.mono fun j p => (Nat.cast_le (α := ℝ)).1 (by rw [Nat.cast_mul, ← pow_one (c.τ j : ℝ)]; exact p)
  obtain ⟨r, d⟩ := mk_sd (c := c) (fun j u => e'.e j u / e.e j u) (by
    filter_upwards [th_num i t, th_num i t', t.1, t'.1, p] with j a a' b b' p u
    rw [b, b']
    cases u
    · exact ⟨Nat.div_pos (show s j ≤ s' j by nlinarith [a.1]) a.2.2.2.1, (Nat.div_le_self _ _).trans a'.2.2.2.2⟩
    · simpa using Nat.succ_le_of_lt (a.2.2.2.1.trans_le a.2.2.2.2))
  refine ⟨r, quasiIsometry_of_exponent_quotient d fun u => tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ).comp c.τ_top)).const_sub 1) tendsto_const_nhds (g := fun j => 1 - (c.τ j : ℝ)⁻¹) ?_
      (d.mono fun j d => div_le_one_of_le₀ (Nat.cast_le.2 (d u ▸ Nat.mul_div_le _ _)) (Nat.cast_nonneg _))⟩
  filter_upwards [th_num i t, th_num i t', t.1, t'.1, p, d] with j a a' b b' p d
  rw [d, b, b']
  cases u
  · change _ ≤ ((s j * (s' j / s j) : ℕ) : ℝ) / s' j
    have x : (s' j : ℝ) ≤ (s j * (s' j / s j) : ℕ) + s j := by exact_mod_cast (Nat.lt_mul_div_succ _ a.2.2.2.1).le
    have y : (s j : ℝ) ≤ (c.τ j : ℝ)⁻¹ * s' j := by rw [inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.2 a.1)]; exact_mod_cast p
    rw [le_div_iff₀ (Nat.cast_pos.2 a'.2.2.2.1)]; linarith
  · simp
include o
theorem th_good (t : Thin v e s) : c.cov.Good e := c.good e (by
  filter_upwards [th_num i t, t.1] with j a b u
  exact ((Nat.pow_le_pow_right a.1 (by have := c.CE.2.2.1; omega)).trans a.2.1).trans_eq (b (.inl u)).symm)
variable (J : c.Jets)
include J
theorem ex_val (t : Thin v e s) : ∃ (ν : ExponentialSizeIndexSets c.b) (Ψ : c.cov.CoverModuleFamily ν), ∀ y y' : CarrierSpace v e, Fam e y → Fam e y' →
    ∃ x x', c.bk.Val Ψ y x ∧ c.bk.Val Ψ y' x' ∧ dist x x' = dist y y' := by
  obtain ⟨z, m⟩ := c.Z_finite_nonempty_le.2.1
  obtain ⟨D⟩ := J.ex z m 0
  obtain ⟨a, d⟩ := mk_sd (c := c) (fun j (_ : Fin n) => s j) ((th_num i t).mono fun _ a _ => a.2.2.2)
  refine ⟨_, D.mo a, J.val z m 0 e a _ (J.jet D a).1 ⟨th_good i o t, t.1.mono fun _ a _ => a _, fun u => tendsto_const_nhds.congr' ?_⟩⟩
  filter_upwards [d, t.1, th_num i t] with j d b p
  rw [d, show e.e j (.inl u) = s j from b _]; simp [Nat.div_self p.2.2.2.1, p.2.2.2.1.ne']
theorem up_val (t : Thin v e s) (t' : Thin v e' s') {y : CarrierSpace v e} {y' : CarrierSpace v e'} (u : Up y y') :
    Fam e' y' ∧ ∀ ν (Ψ : c.cov.CoverModuleFamily ν) x, c.bk.Val Ψ y' x → c.bk.Val Ψ y x := by
  obtain ⟨f, r, q, rfl⟩ := u
  obtain ⟨_, Ψ, w⟩ := ex_val i o J t
  obtain ⟨x, -, w, -⟩ := w y y f f
  exact ⟨(c.bk.into Ψ _ x ((c.bk.up Ψ y x f.1 (th_good i o t') q).1 w)).1, fun _ Ψ x => (c.bk.up Ψ y x f.1 (th_good i o t') q).2⟩
theorem val_eq (t' : Thin v e' s') {y : CarrierSpace v e} {y' y'' : CarrierSpace v e'} (a : Fam e' y' ∧ ∀ ν (Ψ : c.cov.CoverModuleFamily ν) x, c.bk.Val Ψ y' x → c.bk.Val Ψ y x)
    (b : Fam e' y'' ∧ ∀ ν (Ψ : c.cov.CoverModuleFamily ν) x, c.bk.Val Ψ y'' x → c.bk.Val Ψ y x) : y' = y'' := by
  obtain ⟨_, Ψ, w⟩ := ex_val i o J t'
  obtain ⟨x, x', w, w', d⟩ := w _ _ a.1 b.1
  exact dist_le_zero.1 (d.symm.trans_le ((c.bk.lip Ψ _ _ _ _ (a.2 _ _ _ w) (b.2 _ _ _ w')).1.trans_eq (dist_self y)))
theorem lift_spec_of_thin (t : Thin v e s) (t' : Thin v e' s') (p : Le' (c := c) 1 (s ·) (s' ·)) : ∃ U : CarrierSpace v e → CarrierSpace v e', Iso U ∧
    (∀ y, Fam e y → Fam e' (U y) ∧ ∀ y', Up y y' ↔ y' = U y) ∧ ∀ h y, IntegralMapPairCondition h → U (Tm v e h y) = Tm v e' h (U y) := by
  obtain ⟨r, q⟩ := ex_up (ι := (FrameProductIndex v).mul c.β) i t t' p
  refine ⟨fun y => c.S.op _ (c.S.cp 1 y), (operator_laws.op_iso _ q).1.comp (operator_laws.cp_iso _), fun y f => ?_, fun h y u => ?_⟩
  · have a := up_val i o J t t' ⟨f, r, q, rfl⟩
    exact ⟨a.1, fun y' => ⟨fun u => val_eq i o J t' (up_val i o J t t' u) a, fun z => ⟨f, r, q, z⟩⟩⟩
  · have b := qk (q_both (v := v) u) c.β
    exact (congrArg _ (operator_on_copy_one (qk b _) y).symm).trans (op_op_eq_of_mul_eq q (qk (qk b _) _) (qk b _) q (.of_forall (up_comm _ _)) _)
theorem central_map_trans {y : CarrierSpace v e} {y' : CarrierSpace v e'} {y'' : CarrierSpace v e''} (t : Thin v e s) (t' : Thin v e' s') (t'' : Thin v e'' s'')
    (p : Le' (c := c) 1 (s ·) (s' ·)) (p' : Le' (c := c) 1 (s' ·) (s'' ·)) (u : Up y y') (u' : Up y' y'') : Up y y'' := by
  obtain ⟨r, q⟩ := ex_up (ι := (FrameProductIndex v).mul c.β) i t t'' (by
    filter_upwards [p, p', c.τ_pos] with j p p' a
    exact p.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (Nat.one_le_cast.2 a))).trans p'))
  have a := up_val i o J t' t'' u'
  exact ⟨u.1, r, q, val_eq i o J t'' ⟨a.1, fun ν Ψ x w => (up_val i o J t t' u).2 ν Ψ x (a.2 ν Ψ x w)⟩ (up_val i o J t t'' ⟨u.1, r, q, rfl⟩)⟩
theorem central_map_property {M} (T : SideOperationFacts v e s M) (α : At (c := c) s M) {y w w'} (t : Thin v e s) (z : Cen h) (f : Fam e y) (u : CarriesTo v h w w') :
    dist (α.see (Tm v e h y)) (α.pl w') = dist (α.see y) (α.pl w) := by
  obtain ⟨-, -, a, b, l, -, bd, le⟩ := α.ok
  have d : ∀ᶠ j in c.UU, s j * (c.τ j : ℝ) ^ 3 ≤ α.et j := by
    filter_upwards [a, b, c.τ_pos] with j a b p
    exact (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (Nat.one_le_cast.2 p))).trans a) (by positivity)).trans b
  have q := (J.both v i h z.1).2.1 _ _ α.E (c.Gx.mul α.o.ix)
    ((d.and (th_num i t)).mono fun j a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a.2.2.2.1) (by positivity)).trans a.1) (by
      filter_upwards [d, th_num i t, c.H₀_sq] with j d a b
      exact (mul_le_mul (b.trans_le (Nat.cast_le.2 ((Nat.pow_le_pow_right a.1 o).trans a.2.1))) (pow_le_pow_right₀ (Nat.one_le_cast.2 a.1) (by omega))
        (by positivity) (Nat.cast_nonneg _)).trans d)
  have r := (α.E.act_red (θ := fun j => both v K h j ⊗ₖ (1 : Matrix ((c.Gx.mul α.o.ix).ι j) _ K)) q ((off_iff_sight_off bd le l).2 (.of_eq (.of_forall fun j _ => by
    rw [← both_map]; ext1; simp only [kroneckerMap_apply, map_apply, map_mul, one_apply, apply_ite (algebraMap K ℂ), map_one, map_zero])))).2 (c.S.cp 1 (ind c.S w))
  have r' : α.E.act _ (α.pl w) = α.pl w' := r.trans (congrArg _ ((operator_on_copy_one (q_both z.1) _).trans (congrArg _ u)))
  rw [(T.cen h z).2.2.2.1 α y f, ← r']
  exact (α.E.act_iso _ q).1.dist_eq _ _

end TranscendenceDegreeOne.E.Ca
