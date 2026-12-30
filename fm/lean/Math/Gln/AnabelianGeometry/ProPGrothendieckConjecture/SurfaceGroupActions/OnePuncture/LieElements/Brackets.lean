import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.FiniteDifferenceLimit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.LogarithmBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.Stability
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.WordMatrix

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Filter Topology Matrix fwdDiff
open ProPGrothendieck.SurfaceGroupOuterActions.A (liM liV liW)
variable {p : ℕ} [Fact p.Prime] {d : ℕ}
section
variable {C : SurfaceGroupOuterActions.Fr p} {ρ : C.E →* Matrix (Fin d) (Fin d) ℚ_[p]} {L : C.E → Matrix (Fin d) (Fin d) ℚ_[p]} (hL : ∀ e, Tendsto (liM ρ e) atTop (𝓝 (L e)))
include hL
theorem commutator_liW_mem_span (w : FreeMagma C.E) : ∀ s ∈ Submodule.span ℚ_[p] (Set.range (L ∘ C.j)), liW L w * s - s * liW L w ∈ Submodule.span ℚ_[p] (Set.range (L ∘ C.j)) := by
  have ad : ∀ g, ∀ s ∈ Submodule.span ℚ_[p] (Set.range (L ∘ C.j)), ρ g * s * ρ g⁻¹ ∈ Submodule.span ℚ_[p] (Set.range (L ∘ C.j)) := fun g =>
    (Submodule.span_le (p := .comap (LinearMap.mulRight ℚ_[p] (ρ g⁻¹) ∘ₗ LinearMap.mulLeft ℚ_[p] (ρ g)) (.span ℚ_[p] (Set.range (L ∘ C.j))))).2 <| by
      rintro _ ⟨u, rfl⟩
      exact Submodule.subset_span ⟨C.κ g u, (congrArg L (C.inn g u).1).trans (A.log_limit_conj hL _ _)⟩
  induction w with
  | ih1 e =>
    intro s hs
    have t := (((hL e).mul_const s).mul (A.tendsto_rep_pow_prime_pow_one hL e)).add ((hL e⁻¹).const_mul s)
    rw [mul_one, A.log_limit_inv hL, mul_neg, ← sub_eq_add_neg] at t
    refine (Submodule.closed_of_finiteDimensional _).mem_of_tendsto t (.of_forall fun k => SetLike.mem_coe.2 ?_)
    convert Submodule.smul_mem _ ((p : ℚ_[p]) ^ k)⁻¹ (sub_mem (ad (e ^ p ^ k)⁻¹ s hs) hs) using 1
    rw [liM, liM, inv_pow, inv_inv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    congr 1
    noncomm_ring
  | ih2 u v a b =>
    intro s hs
    convert sub_mem (b _ (a s hs)) (a _ (b s hs)) using 1
    simp only [liW]
    noncomm_ring
theorem sub_mem_span_of_inv_mul_mem_range {n : ℕ} (h : ∀ y, (Δ_[1])^[n] (fun t : ℕ => ρ (C.j y)⁻¹ ^ t) = 0) {u a : C.E} (m : a⁻¹ * u ∈ C.j.range) : L u - L a ∈ Submodule.span ℚ_[p] (Set.range (L ∘ C.j)) := by
  have nm : C.j.range.Normal := ⟨by rintro _ ⟨y, rfl⟩ g; exact ⟨_, (C.inn g y).1⟩⟩
  choose α hα using exists_tendsto_inv_pow_mul_choose (p := p)
  have α0 : α 0 = 1 := tendsto_nhds_unique (hα 0) (tendsto_const_nhds.congr fun k => by simp)
  have e : ∀ y, L (C.j y) = (ρ (C.j y)⁻¹ - 1) * (∑ i ∈ Finset.range n, α (i + 1) • (ρ (C.j y)⁻¹ - 1) ^ (i + 1) + 1) := fun y => by
    refine (tendsto_nhds_unique (hL _) ((tendsto_finsetSum (Finset.range (n + 1)) fun i _ => (hα i).smul_const ((ρ (C.j y)⁻¹ - 1) ^ (i + 1))).congr fun k => ?_)).trans ?_
    · simpa [fwdDiff_iter_pow_eq_sub_one_pow_mul, liM, ← inv_pow] using (smul_sub_eq_sum_choose_fwdDiff (fwdDiff_iter_eq_zero_of_le (h y) n.le_succ) ((p : ℚ_[p]) ^ k)⁻¹ (p ^ k)).symm
    · simp only [Finset.sum_range_succ', α0, mul_add, Finset.mul_sum, Matrix.mul_smul, ← pow_succ']
      simp
  have : ∀ k, ∃ y, C.j y = (a ^ p ^ k)⁻¹ * u ^ p ^ k := fun k => (QuotientGroup.eq (s := C.j.range)).1 (by rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 m])
  choose y hy using this
  have b : Tendsto (fun k => ρ (C.j (y k))⁻¹ - 1) atTop (𝓝 0) := by simpa [hy] using ((A.tendsto_rep_pow_prime_pow_one hL u⁻¹).mul (A.tendsto_rep_pow_prime_pow_one hL a)).sub_const 1
  have t := (((hL u).sub (hL a)).mul (A.tendsto_rep_pow_prime_pow_one hL a)).mul ((tendsto_finsetSum (Finset.range n) fun i _ => (b.pow (i + 1)).const_smul (α (i + 1))).add_const 1)
  simp only [mul_one, zero_pow (Nat.succ_ne_zero _), smul_zero, Finset.sum_const_zero, zero_add] at t
  refine (Submodule.closed_of_finiteDimensional _).mem_of_tendsto t (.of_forall fun k => SetLike.mem_coe.2 ?_)
  convert Submodule.smul_mem _ ((p : ℚ_[p]) ^ k)⁻¹ (Submodule.subset_span (R := ℚ_[p]) (Set.mem_range_self (f := L ∘ C.j) (y k))) using 1
  rw [Function.comp, e, ← Matrix.smul_mul, liM, liM, ← smul_sub, Matrix.smul_mul, sub_sub_sub_cancel_right, sub_mul, ← map_mul, ← map_mul, hy, inv_mul_cancel, map_one, _root_.mul_inv_rev, inv_inv]
theorem liW_sub_liW_map_mem_span {σ : C.E → C.E} (h : ∀ u, L u - L (σ u) ∈ Submodule.span ℚ_[p] (Set.range (L ∘ C.j))) (w : FreeMagma C.E) :
    liW L w - liW L (w.map σ) ∈ Submodule.span ℚ_[p] (Set.range (L ∘ C.j)) := by
  induction w with
  | ih1 e => exact h e
  | ih2 u v a b =>
    convert sub_mem (commutator_liW_mem_span hL v _ a) (commutator_liW_mem_span hL (u.map σ) _ b) using 1
    show liW L v * liW L u - liW L u * liW L v - (liW L (v.map σ) * liW L (u.map σ) - liW L (u.map σ) * liW L (v.map σ)) = _
    noncomm_ring
end
variable {X : Fr p} (M : OnePunctureFrame X)
theorem exists_Lg_eq_sum_commutator (c : ℕ) (z : X.Q) : ∃ l : X.Q →₀ ℚ_[p],
    (∀ f h : X.F, IsKilledByIteratedDifferences ⊤ c f → IsKilledByIteratedDifferences ⊤ c h → (l.sum fun v r => r • (f v * h v)) = (l.sum fun v r => r • f v) * h 1 + f 1 * l.sum fun v r => r • h v) ∧
    ∀ f, SurfaceGroupOuterActions.IsKilledByAugmentationPower ⊤ c f → ∀ y, SurfaceGroupOuterActions.ActionLogarithm (M.C.j (M.q z)) f (M.q y) = l.sum fun v r => r • (f (M.q (v * y)) - f (M.q (y * v))) := by
  obtain ⟨l, t⟩ := tendsto_inv_pow_mul_sub_finsupp_sum (p := p) z (c + c)
  refine ⟨l, fun f h a b => ?_, fun f a y => Tendsto.limUnder_eq ?_⟩
  · have k : ∀ f : X.F, IsKilledByIteratedDifferences ⊤ c f → (Δ_[1])^[c] (fun t : ℕ => f (z ^ t)) = 0 := fun f a => by simpa using fwdDiff_iter_two_sided_pow_eq_zero z 1 c f (fun l e => a.2 l e fun _ _ => trivial) 1
    have s := fun f a => t (fun _ => f) f (fun _ => tendsto_const_nhds) fun _ => fwdDiff_iter_eq_zero_of_le (k f a) (c.le_add_right c)
    refine tendsto_nhds_unique (t (fun _ => f * h) _ (fun _ => tendsto_const_nhds) fun _ => fwdDiff_iter_mul_eq_zero _ c c _ _ rfl (k f a) (k h b)) ?_
    refine (((s f a).mul (by simpa using tendsto_pow_of_iterate_fwdDiff_eq_zero (k h b))).add ((s h b).const_mul (f 1))).congr fun k => ?_
    simp only [Pi.mul_apply]
    ring
  · have k := fun x x' => fwdDiff_iter_two_sided_pow_eq_zero x x' c f fun l e => a.2 l e fun _ _ => trivial
    have o : ∀ x, Tendsto (fun k => f (x * (M.q z)⁻¹ ^ p ^ k)) atTop (𝓝 (f x)) := fun x => by simpa using tendsto_pow_of_iterate_fwdDiff_eq_zero (k 1 (M.q z)⁻¹ x)
    refine (t (fun k v => f (M.q (v * y) * (M.q z)⁻¹ ^ p ^ k) - f (M.q (y * v) * (M.q z)⁻¹ ^ p ^ k)) _ (fun v => (o _).sub (o _)) fun m => fwdDiff_iter_eq_zero_of_le ?_ (c.le_add_right c)).congr fun m => ?_
    · have := (fwdDiff_iter_add 1 _ _ c).trans <| congrArg₂ (· + ·) (k (M.q z) 1 (M.q y * (M.q z)⁻¹ ^ p ^ m)) ((fwdDiff_iter_const_smul 1 (-1 : ℤ) _ c).trans (congrArg _ (k 1 (M.q z) (M.q y * (M.q z)⁻¹ ^ p ^ m))))
      rw [smul_zero, add_zero] at this
      rw [← this]
      congr 1
      funext t
      simp [mul_assoc, sub_eq_add_neg, ((Commute.refl (M.q z)).pow_pow t (p ^ m)).inv_right.eq]
    · rw [← map_pow, (M.C.inn 1 _).2.1, MulAut.conj_apply]
      simp
theorem word_operator_comp_quotient (σ : M.C.E → X.E) (w : FreeMagma M.C.E) : ∀ f, wd (w.map σ) (f ∘ M.q) = SurfaceGroupOuterActions.wd (w.map (M.ψ ∘ σ)) f ∘ M.q := by
  induction w with
  | ih1 e => intro f; funext y; show ActionLogarithm₂ (σ e) _ y = SurfaceGroupOuterActions.ActionLogarithm (M.ψ (σ e)) f (M.q y); simp only [ActionLogarithm₂, SurfaceGroupOuterActions.ActionLogarithm, Function.comp, M.cap.2.1, map_pow M.ψ]
  | ih2 u v a b =>
    intro f
    show wd (v.map σ) (wd (u.map σ) _) - wd (u.map σ) (wd (v.map σ) _) = _
    rw [a, b, b, a]
    rfl
theorem Ig_map_and_Ih_map {σ : M.C.E → X.E} (h : ∀ u ∈ M.C.G, σ u ∈ X.G) (w : FreeMagma M.C.E) : (SurfaceGroupOuterActions.HasGeometricLetter w → HasGeometricLetter₂ (w.map σ)) ∧ (SurfaceGroupOuterActions.HasGeometricBracket w → HasTwoGeometricLetters (w.map σ)) := by
  induction w with
  | ih1 e => exact ⟨h e, id⟩
  | ih2 u v a b => exact ⟨Or.imp a.1 b.1, Or.imp (And.imp a.1 b.1) (Or.imp a.2 b.2)⟩
theorem onePunctureBrackets_LJ_holds : ClosedWordsLiftUpToInner := by
  intro p _ X M w c
  have an := A.logarithm_bounds_of_parts (A.a1_main A.padicCharacterCoordinates_holds) A.a2_main
  have nm : M.C.j.range.Normal := ⟨by rintro _ ⟨y, rfl⟩ g; exact ⟨_, (M.C.inn g y).1⟩⟩
  have on := mem_of_isClosed_of_generators_mem₄ M.q.range (isCompact_range M.con.2.1).isClosed fun i => ⟨_, congrFun M.cap.1 i⟩
  have : ∀ u, ∃ a, (M.ψ a)⁻¹ * u ∈ M.C.j.range ∧ (u ∈ M.C.G → a ∈ X.G) := fun u => by
    by_cases g : u ∈ M.C.G
    · obtain ⟨_, ⟨a, m, rfl⟩, z, n, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (M.cap.2.2.2.1.ge g)
      exact ⟨a, by simpa using n, fun _ => m⟩
    · obtain ⟨_, ⟨a, rfl⟩, z, n, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (M.cap.2.2.2.2.ge (Subgroup.mem_top u))
      exact ⟨a, by simpa using n, fun m => (g m).elim⟩
  choose σ s1 s2 using this
  obtain ⟨-, -, d, ρ, φ, tf, li, all, pl⟩ := (an p M.C).2 ⊤ c isOpen_univ
  replace pl := pl fun _ _ _ => trivial
  choose L hL using A.exists_tendsto_difference_quotient_matrix an tf li fun x => mem_evS_of_polynomialOnSubgroup an (O := ⊤) isOpen_univ (pl x)
  have nil : ∀ y, (Δ_[1])^[c] (fun t : ℕ => ρ (M.C.j y)⁻¹ ^ t) = 0 := fun y => funext fun t => Matrix.ext fun k i =>
    Fintype.linearIndependent_iff.1 li (fun k => (Δ_[1])^[c] (fun t : ℕ => ρ (M.C.j y)⁻¹ ^ t) t k i) (funext fun q => by
      have e := congrFun (fwdDiff_iter_comp_addMonoidHom (liV φ (Pi.single i 1) q).toAddMonoidHom c fun t : ℕ => ρ (M.C.j y)⁻¹ ^ t) t
      rw [show _ ∘ _ = fun t : ℕ => SurfaceGroupOuterActions.cb φ (Pi.single i 1) (y ^ t * q * y⁻¹ ^ t) from funext fun t => by
        have := (A.combination_action_eq_matrix_functional tf (Pi.single i 1) (M.C.j (y ^ t)) q).symm
        rw [(M.C.inn 1 _).2.1, MulAut.conj_apply] at this
        simpa [← inv_pow] using this,
        fwdDiff_iter_two_sided_pow_eq_zero y y⁻¹ c _ fun l e => (pl _).2 l e fun _ _ => trivial] at e
      replace e := e.trans (A.combination_baseChange_mulVec_eq_sum _ _ _ _)
      apply (algebraMap ℚ_[p] ℂ_[p]).injective
      simpa [Pi.single_apply, mul_comm] using e.symm) k
  obtain ⟨x, hx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Submodule.sum_mem _ (t := w.support) fun u _ =>
    Submodule.smul_mem _ (w u) (liW_sub_liW_map_mem_span hL (σ := M.ψ ∘ σ) (fun u => sub_mem_span_of_inv_mul_mem_range hL nil (s1 u)) u.1))
  choose z hz using on
  choose l l1 l2 using exists_Lg_eq_sum_commutator M c
  have e : ∀ g : X.F, ((x.sum fun y r => r • l (z y)).sum fun v r => r • g v) = x.sum fun y r => r • (l (z y)).sum fun v r => r • g v := fun g => by
    simp only [← Finsupp.linearCombination_apply ℚ_[p] (v := g), map_finsuppSum, map_smul]
  refine ⟨w.mapDomain fun u => ⟨_, (Ig_map_and_Ih_map M s2 u.1).2 u.2⟩, x.sum fun y r => r • l (z y), fun f h a b => ?_, fun f a y => ?_⟩
  · simp only [e, l1 _ f h a b, smul_add, Finsupp.sum_add, Finsupp.sum_mul, Finsupp.mul_sum, smul_mul_assoc, mul_smul_comm]
  · rw [e, ev, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    simp only [← l2 _ f a, hz, word_operator_comp_quotient]
    obtain ⟨v, rfl⟩ := all f a
    have := congrArg (liV φ v (M.q y)) hx
    simp only [Finsupp.sum, map_sum, map_smul, map_sub, smul_sub, Finset.sum_sub_distrib] at this
    simp only [SurfaceGroupOuterActions.ev, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, A.word_operator_combination tf hL, A.logOperator_combination tf hL]
    exact eq_add_of_sub_eq' this.symm
end ProPGrothendieck.SurfaceGroupOuterActions.K
