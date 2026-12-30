import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.SumOfCopies
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ValuesAtPoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part04

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.UltrafilterModuleSystem (uniformIntegrable_blocks_iff isDirectSum_lim_of_unifIntegrable)
open X (lw)
namespace FP
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ μ ν ν' : ExponentialSizeIndexSets b} {e : ∀ j, ν'.ι j ↪ ν.ι j}
variable (S e) in
def IsPartOnBlocks (x : S.X (ι.mul ν)) (x' : S.X (ι.mul ν')) : Prop := ∃ y, S.IsDirectSumOfPieces x y ∧ S.IsDirectSumOfPieces x' fun q => y fun j => e j (q j)
variable {x z : S.X (ι.mul ν)} {x' z' : S.X (ι.mul ν')}
theorem IsPartOnBlocks.box (h : IsPartOnBlocks S e x x') (k : IsPartOnBlocks S e z z') (r : ℝ≥0) : IsPartOnBlocks S e (r • (x ⊞₂ z)) (r • (x' ⊞₂ z')) := by
  obtain ⟨y, a, a'⟩ := h
  obtain ⟨w, c, c'⟩ := k
  have u := ((X.pl S).box _ _ _ _ r a c).1
  have u' := ((X.pl S).box _ _ _ _ r a' c').1
  exact ⟨_, ((X.pl S).box _ _ _ _ r u u).2, ((X.pl S).box _ _ _ _ r u' u').2⟩
theorem IsPartOnBlocks.gr (h : IsPartOnBlocks S e x x') {d} {ρ : Rg G (ι.mul ν)} (f : IsConstantOnFibres d ρ) :
    IsPartOnBlocks S e (S.gr d ρ x) (S.gr (ι := ι.mul ν') (fun j a => d j (a.1, e j a.2)) (fun j a => ρ j (a.1, e j a.2)) x') :=
  let ⟨_, a, a'⟩ := h; ⟨_, (X.pl S).gr _ _ _ _ f a, (X.pl S).gr (fun j a => d j (a.1, e j a.2)) (fun j a => ρ j (a.1, e j a.2)) _ _ (fun j _ _ => f j _ _) a'⟩
theorem pieces_blockwise_perm (t : ∀ j, ν.ι j → Equiv.Perm (ι.ι j)) : S.AsymptoticMatrixCondition (ι := ι.mul ν) (κ := ι.mul ν) (fun j => mx _ fun a => (t j a.2 a.1, a.2)) ∧ ∀ x y, S.IsDirectSumOfPieces x y →
    S.IsDirectSumOfPieces (S.op (ι := ι.mul ν) (κ := ι.mul ν) (fun j => mx _ fun a => (t j a.2 a.1, a.2)) x) fun q => S.op (fun j => mx _ (t j (q j))) (y q) := by
  have : (fun j => mx _ fun a => (t j a.2 a.1, a.2) : Mat R (ι.mul ν) (ι.mul ν)) = blockDiagonalFamily fun j q => mx _ (t j q) := by
    funext j ⟨a, q⟩ ⟨a', q'⟩
    by_cases h : q = q'
    · subst h; simp [mx]
    · simp [mx, blockDiagonal_apply_ne _ _ _ h, h]
  have q := (S.asymptoticCondition_blockDiagonal_iff fun j q => mx (R j) (t j q)).2 (.of_forall fun _ => .equiv _)
  rw [this]
  exact ⟨q, fun x y h => (X.pl S).op _ _ _ h q⟩
theorem IsPartOnBlocks.pm (h : IsPartOnBlocks S e x x') (t : ∀ j, ν.ι j → Equiv.Perm (ι.ι j)) (t' : ∀ j, ν'.ι j → ι.ι j → ι.ι j) (k : ∀ᶠ j in (b.U : Filter ℕ), ∀ q a, t j (e j q) a = t' j q a) :
    IsPartOnBlocks S e (S.op (ι := ι.mul ν) (κ := ι.mul ν) (fun j => mx _ fun a => (t j a.2 a.1, a.2)) x)
      (S.op (ι := ι.mul ν') (κ := ι.mul ν') (fun j => mx _ fun a => (t' j a.2 a.1, a.2)) x') := by
  obtain ⟨_, a, a'⟩ := h
  rw [X.opc (pieces_blockwise_perm fun j q => t j (e j q)).1 (k.mono fun j k => by simp only [k])]
  exact ⟨_, (pieces_blockwise_perm t).2 _ _ a, (pieces_blockwise_perm fun j q => t j (e j q)).2 _ _ a'⟩
theorem IsPartOnBlocks.lim {w : ∀ j, ν.ι j → Fil (S.T ι j)} {C : ℝ} (l : ∀ᶠ j in (b.U : Filter ℕ), (card (ν.ι j) : ℝ) ≤ C * card (ν'.ι j)) (a : Fil.UniformlySquareIntegrable b.U (S.ps w))
    (h : IsPartOnBlocks S e ((S.U _).lim (S.ps w)) x') : Fil.UniformlySquareIntegrable b.U (S.ps fun j q => w j (e j q)) ∧ x' = (S.U _).lim (S.ps fun j q => w j (e j q)) := by
  have u : Fil.UniformlySquareIntegrable b.U (S.ps fun j q => w j (e j q)) := uniformIntegrable_blocks_iff.2 (uniformIntegrable_iff_sum_dist_clip_sq_le.2 fun ε p => by
    have c : 0 < |C| + 1 := by positivity
    refine (uniformIntegrable_iff_sum_dist_clip_sq_le.1 (uniformIntegrable_blocks_iff.1 a) (ε / √(|C| + 1)) (by positivity)).imp fun A k => (k.and l).mono fun j k => ?_
    rw [← Finset.sum_map Finset.univ (e j) fun q => dist (w j q) ((w j q).clip A) ^ 2]
    refine ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans k.1).trans ?_
    rw [div_pow, Real.sq_sqrt c.le, div_mul_eq_mul_div, div_le_iff₀ c, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [k.2, le_abs_self C, ν'.pos j]) (sq_nonneg _))
  obtain ⟨y, p, p'⟩ := h
  exact ⟨u, dist_le_zero.1 (((X.pl S).le _ _ _ _ 0 p' (isDirectSum_lim_of_unifIntegrable u)).1 (((most_emb e C l).eventually (((X.pl S).congr _ _ _ p).1 (isDirectSum_lim_of_unifIntegrable a))).mono
    fun _ k => dist_le_zero.2 k))⟩
theorem lim_sq {w w' : ∀ j, ν.ι j → Fil (S.T ι j)} (a : Fil.UniformlySquareIntegrable b.U (S.ps w)) (a' : Fil.UniformlySquareIntegrable b.U (S.ps w')) : Tendsto (fun j => (∑ q, dist (w j q) (w' j q) ^ 2) / card (ν.ι j)) b.U
    (𝓝 (dist ((S.U _).lim (S.ps w)) ((S.U _).lim (S.ps w')) ^ 2)) := (((S.U _).tendsto_dist a a').pow 2).congr fun j => by
  rw [(LengthPreservingMonotoneMap.iso S.pi_inf).1.dist_eq, FamT.dist_toFil, div_eq_inv_mul]; rfl
def Prt {m : ℕ} {ν₁ : Fin m → ExponentialSizeIndexSets b} (e : ∀ a j, (ν₁ a).ι j ↪ ν.ι j) : Prop := ∀ᶠ j in (b.U : Filter ℕ),
  (∀ a, card ((ν₁ a).ι j) * m = card (ν.ι j)) ∧ Function.Bijective fun p : Σ a, (ν₁ a).ι j => e p.1 j p.2
theorem Prt.mean {m : ℕ} {ν₁ : Fin m → ExponentialSizeIndexSets b} {e : ∀ a j, (ν₁ a).ι j ↪ ν.ι j} (p : Prt e) {y y' : ∀ a, S.X (ι.mul (ν₁ a))} (h : ∀ a, IsPartOnBlocks S (e a) x (y a))
    (h' : ∀ a, IsPartOnBlocks S (e a) z (y' a)) : dist x z ^ 2 = (∑ a, dist (y a) (y' a) ^ 2) / m := by
  obtain ⟨j, -, k⟩ := p.exists
  obtain ⟨⟨a₀, -⟩, -⟩ := k.2 (Classical.arbitrary _)
  obtain ⟨-, ⟨w, u, rfl, -⟩, -⟩ := h a₀
  obtain ⟨-, ⟨w', u', rfl, -⟩, -⟩ := h' a₀
  have l : ∀ a, ∀ᶠ j in (b.U : Filter ℕ), (card (ν.ι j) : ℝ) ≤ m * card ((ν₁ a).ι j) := fun a => p.mono fun j k => by rw [← k.1 a, Nat.cast_mul, mul_comm]
  refine tendsto_nhds_unique (lim_sq u u') (((tendsto_finset_sum _ fun a _ => ?_).div_const (m : ℝ)).congr'
    (f₁ := fun j => (∑ a, (∑ q, dist (w j (e a j q)) (w' j (e a j q)) ^ 2) / card ((ν₁ a).ι j)) / m) (p.mono fun j k => ?_))
  · rw [((h a).lim (l a) u).2, ((h' a).lim (l a) u').2]; exact lim_sq ((h a).lim (l a) u).1 ((h' a).lim (l a) u').1
  · dsimp only
    rw [← k.2.sum_comp fun q => dist (w j q) (w' j q) ^ 2, Fintype.sum_sigma, Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by rw [div_div, ← k.1 a, Nat.cast_mul]
variable {c : ∀ j, ℕ → (S.M j).Sub Unit} {n : ℕ → ℕ} (g : GrW S c n)
theorem IsPartOnBlocks.red (h : IsPartOnBlocks S e x x') : IsPartOnBlocks g.S' e (g.D.red x) (g.D.red x') :=
  let ⟨_, a, a'⟩ := h; ⟨_, (gradingProjectionStatement_holds g.D).pc _ _ _ _ a, (gradingProjectionStatement_holds g.D).pc _ _ _ _ a'⟩
theorem two_eq {θ : Mat R (ι.mul μ) κ} (q : S.AsymptoticMatrixCondition θ) {w w' y y'} (h : S.op θ w = S.cp 1 y) (h' : S.op θ w' = S.cp 1 y') :
    dist y y' = dist w w' ∧ dist (g.D.red y) (g.D.red y') = dist (g.D.red w) (g.D.red w') := by
  have q' : g.S'.AsymptoticMatrixCondition θ := by simpa only [UltrafilterModuleSystem.AsymptoticMatrixCondition, g.rk] using q
  have o : ∀ x, g.D.red (S.op θ x) = g.S'.op θ (g.D.red x) := ((gradingProjectionStatement_holds g.D).op _ _ θ q').2
  have k : ∀ x, g.D.red (S.cp (ι := ι) (ν := μ) 1 x) = g.S'.cp 1 (g.D.red x) := (gradingProjectionStatement_holds g.D).cp _ _ 1
  exact ⟨by rw [← ((lw S).op_iso _ q).1.1.dist_eq w, h, h', ((lw S).cp_iso 1).1.dist_eq],
    by rw [← ((lw _).op_iso _ q').1.1.dist_eq (g.D.red w), ← o, ← o, h, h', k, k, ((lw _).cp_iso 1).1.dist_eq]⟩
theorem op_gr {θ : Mat R (ι.mul μ) κ} (q : S.AsymptoticMatrixCondition θ) {d d'} {ρ : Rg G ι} {ρ' : Rg G κ} (f : IsConstantOnFibres d ρ) (f' : IsConstantOnFibres d' ρ')
    (k : ∀ᶠ j in (b.U : Filter ℕ), ∀ y z, θ j y z ≠ 0 → d j y.1 = d' j z ∧ ρ j y.1 = ρ' j z) {w y} (h : S.op θ w = S.cp 1 y) :
    S.op θ (S.gr d' ρ' w) = S.cp 1 (S.gr d ρ y) := by
  rw [← (lw S).grading_copies_compat d (fun j a => d j a.1) ρ (fun j a => ρ j a.1) 1 1 f (fun j _ _ => f j _ _) (fun _ _ _ _ => .rfl) (fun _ _ _ => by simp), ← h]
  exact ((lw S).gr_op (κ := ι.mul μ) d' _ ρ' _ θ θ f' (fun j _ _ => f j _ _) q (k.mono fun j a => ⟨fun y x => ⟨fun l => by_contra fun n => l.ne (a y x n).1, by
    split_ifs with u; exacts [rfl, by_contra fun n => u (a y x n).1]⟩, fun y x n => (a y x n).2⟩) w).symm
end
section
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {W : BoundedHeightWordSystem dg b (cF K)}
theorem reading_fit_mono (L : W.Laws) (ϱ : Rdg W) {H H' : ℕ → ℝ} (a : Bud b H) (l : ∀ j, H j ≤ H' j) {ι} (w : LowPointMatrixWord W ι) (h : ϱ.Fit H w) : ϱ.Fit H' w := by
  have k : ∀ {ι κ : ExponentialSizeIndexSets b} {t : PM (fun _ => 𝓞 K) Bool κ ι}, ϱ.Low H t → ϱ.Low H' t := fun h => ⟨h.1, h.2.mono fun j h μ =>
    ⟨fun y x => ((h μ).1 y x).trans (l j), fun y x s => ((h μ).2 y x s).trans (Real.exp_le_exp.2 (l j))⟩⟩
  induction w with
  | leaf x => exact L.mono _ _ _ 1 a (fun j => (a j).trans (l j)) (.of_forall fun j => by simpa using l j) h
  | op t w i => exact ⟨k h.1, i h.2⟩
  | inv t w i => exact ⟨k h.1, i h.2⟩
  | gr d ρ w i => exact ⟨h.1, i h.2⟩
  | box c w w' i i' => exact ⟨i h.1, i' h.2⟩
  | pc q w i => exact ⟨h.1, i h.2⟩
open Polynomial in
theorem ex_mod (f : MvPolynomial Bool (𝓞 K)) {n : ℕ} (h : (f - .X true ^ n).degreeOf true < n) (a : K) : ∃ ψ : MvPolynomial Bool (𝓞 K) →+* Matrix (Fin n) (Fin n) K,
    ψ f = 0 ∧ ψ (.X false) = a • 1 ∧ ∀ r, ψ (.C r) = algebraMap _ K r • 1 := by
  let φ : MvPolynomial Bool (𝓞 K) →+* K[X] := MvPolynomial.eval₂Hom (C.comp (algebraMap _ K)) (cond · X (C a))
  have d : ∀ p, (φ p).natDegree ≤ p.degreeOf true := fun p => by
    conv_lhs => rw [p.as_sum, map_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun s m => le_trans ?_ (MvPolynomial.monomial_le_degreeOf true m)
    simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_bool, cond_true, cond_false, RingHom.comp_apply, ← C_pow]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_C_le _ _).trans (natDegree_X_pow_le _))
  have e : φ f = X ^ n + φ (f - .X true ^ n) := by simp [φ]
  have l : (φ (f - .X true ^ n)).degree < n := degree_le_natDegree.trans_lt (by exact_mod_cast (d _).trans_lt h)
  have m : (φ f).Monic := e ▸ monic_X_pow_add l
  have g : (φ f).natDegree = n := by rw [e, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  let B := Algebra.leftMulMatrix ((AdjoinRoot.powerBasis' m).basis.reindex (finCongr g))
  have c : ∀ r : K, B (AdjoinRoot.mk _ (C r)) = r • 1 := fun r => (B.commutes r).trans (Algebra.algebraMap_eq_smul_one r)
  refine ⟨B.toRingHom.comp ((AdjoinRoot.mk (φ f)).comp φ), (congrArg B AdjoinRoot.mk_self).trans (map_zero B), ?_, fun r => ?_⟩
  · exact (congrArg (fun x => B (AdjoinRoot.mk _ x)) (MvPolynomial.eval₂Hom_X' _ _ _)).trans (c a)
  · exact (congrArg (fun x => B (AdjoinRoot.mk _ x)) (MvPolynomial.eval₂Hom_C _ _ _)).trans (c _)
end
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
theorem gen_two {i x H} (F : π.Fre i x H) (hC : 2 * c.h ≤ c.C) (hx : ∀ j, x ∈ PadicFieldIntegerSubring (π.o.k j)) {f : MvPolynomial Bool (𝓞 K)} (pf : Prime (f.map (algebraMap _ K)))
    (mf : ∃ m, 0 < m ∧ (f - .X true ^ m).degreeOf true < m) {ι} (u u' : LowPointMatrixWord c.g.K ι) (ch : Chain) (hn : ∀ᶠ j in c.UU, ch.n j * c.b.H₀ j ≤ H j) :
    ∃ r r', ∀ Ω ψ, (π.w.fixedPlaceWindowReading Ω ψ).IsModuleOnCurveFibre f π.o.ρ₀ (fun j => π.o.π j ⟨x, hx j⟩) → (π.w.fixedPlaceWindowReading Ω ψ).Fit (c.hb H) u → (π.w.fixedPlaceWindowReading Ω ψ).Fit (c.hb H) u' →
      dist ((π.w.fixedPlaceWindowReading Ω ψ).ev u) ((π.w.fixedPlaceWindowReading Ω ψ).ev u') = r ∧ dist ((π.w.g ch).D.red ((π.w.fixedPlaceWindowReading Ω ψ).ev u)) ((π.w.g ch).D.red ((π.w.fixedPlaceWindowReading Ω ψ).ev u')) = r' := by
  obtain ⟨-, -, C, s, ρ₀, G, h⟩ := F
  have h2 := c.CE.2.2.1
  have t4 : ∀ᶠ j in c.UU, c.τ j ^ 4 ≤ H j ∧ c.τ j ^ (2 * c.h) ≤ H j := (h.and c.τ_pos).mono fun j a =>
    ⟨(Nat.pow_le_pow_right a.2 (by omega)).trans a.1.2.2.2.2, (Nat.pow_le_pow_right a.2 hC).trans a.1.2.2.2.2⟩
  have e : ∀ᶠ j in c.UU, max (c.hb H j) (ch.n j * c.b.H₀ j) = H j := (t4.and (hn.and (c.bd_eq H))).mono fun j a => by
    rw [a.2.2, max_eq_right a.1.2, max_eq_left a.2.1]
  have top : Tendsto H c.UU atTop := tendsto_atTop_mono' _ (t4.mono fun j a => (Nat.le_self_pow (by omega) _).trans a.1) c.τ_top
  obtain ⟨E, G⟩ := G f x hx s ρ₀ (fun j => max (c.hb H j) (ch.n j * c.b.H₀ j)) ι u u' ch pf mf (fun j => le_max_of_le_left (c.heightBound_admissible H j))
    ((tendsto_natCast_atTop_atTop.comp top).congr' (e.mono fun _ a => a.symm)) (fun _ => le_max_right _ _) ⟨2, by
      filter_upwards [e, h, c.eventually_logScale_le₂, c.H₀_ge, c.τ_pos, top.eventually_gt_atTop 0] with j e h a a' z z'
      have : H j ≤ c.Q j := (Nat.le_self_pow (by omega) _).trans (h.2.1.trans ((Nat.le_mul_self _).trans
        ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (h.2.2.1.trans h.2.2.2.1))))
      have w : (1 : ℝ) ≤ c.τ j := by exact_mod_cast z
      rw [e]
      exact (Real.log_le_log (by exact_mod_cast z') (by exact_mod_cast this)).trans (a.trans (by nlinarith))⟩ (by
      filter_upwards [e, h, c.tau_le_log_and_log_lt_tau_add_one, t4, c.τ_top.eventually_ge_atTop 2, top.eventually_ge_atTop (2 ^ C), π.ok] with j e h a t z z' o
      refine ⟨h.1, ?_, h.2.2.1⟩
      haveI := (π.o.fin j).1
      have w : (2 : ℝ) ≤ c.τ j := by exact_mod_cast z
      have v : Real.log (π.r j * Module.finrank ℚ_[p] (π.o.k j)) ≤ H j := by
        refine (Real.log_le_log (by exact_mod_cast Nat.mul_pos (π.o.fin j).2.1 Module.finrank_pos) (show _ ≤ (c.Q j : ℝ) ^ (c.τ j + 1) by
          rw [pow_succ']; exact_mod_cast Nat.mul_le_mul h.2.2.2.1 o.2.2.2.1)).trans ?_
        rw [Real.log_pow]
        have t' : (c.τ j : ℝ) ^ 4 ≤ H j := by exact_mod_cast t.1
        have : (c.τ j + 1 : ℝ) ≤ c.τ j ^ 2 := by nlinarith
        refine (mul_le_mul_of_nonneg_left a.2.le (by positivity)).trans ?_
        push_cast; nlinarith
      rw [e]
      refine (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (by exact_mod_cast Real.log_natCast_nonneg _)) (show _ ≤ 2 * (H j : ℝ) by linarith) C).trans ?_
      rw [mul_pow]
      exact_mod_cast (Nat.mul_le_mul_right _ z').trans ((pow_succ' _ _).ge.trans h.2.1))
  obtain ⟨m, m0, mf⟩ := mf
  choose a ha using fun j => (E j).exists_notMem
  choose ψ' hψ using fun j => ex_mod f mf (a j)
  haveI : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  let Ω' : ExponentialSizeIndexSets c.b := { ι := fun _ => Fin m, small := ⟨Real.log (card (Fin m)), .of_forall fun j => le_mul_of_one_le_right (Real.log_natCast_nonneg _) (c.b.ge j)⟩ }
  exact ⟨_, _, fun Ω ψ o q q' => (G Ω ψ Ω' ψ' a ha o ⟨m, .of_forall fun j => ⟨(Fintype.card_fin m).le, hψ j⟩⟩ (reading_fit_mono c.g.hK _ (c.heightBound_admissible H) (fun _ => le_max_left _ _) _ q)
    (reading_fit_mono c.g.hK _ (c.heightBound_admissible H) (fun _ => le_max_left _ _) _ q')).2⟩
def ch1 : Chain := ⟨fun _ => _, 1, fun _ => plus_ker (Y := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩, fun _ => one_pos⟩
end FP

end TranscendenceDegreeOne.E
