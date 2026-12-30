import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.TraceBoundStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PadicAlgebra.BinomialEstimate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PowerCompatibility.GroupEigenspaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LargerPowers

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem crossedHom_secondOrderEstimate_holds : expSecondOrderEstimate₂ p := by
  intro E hE s w m
  obtain ⟨-, -, -, h4⟩ := AbsoluteGrothendieck.SecondMomentModules.Pure.E1_thm p E hE
  obtain ⟨α, hαe, hα⟩ : ∃ α, E (s * w) = 1 + w * (E s - 1) + α ∧ ‖α‖ ≤ ‖E s - 1‖ ^ 2 :=
    ⟨(E (s * w) - 1) - w * (E s - 1), by ring, by rw [mul_comm s w]; exact h4 w s⟩
  obtain ⟨β, hβe, hβ⟩ : ∃ β, E (s * m) = 1 + m * (E s - 1) + β ∧ ‖β‖ ≤ ‖E s - 1‖ ^ 2 :=
    ⟨(E (s * m) - 1) - m * (E s - 1), by ring, by rw [mul_comm s m]; exact h4 m s⟩
  have key : (E (s * w) - 1) * (E (s * w) - E (s * m)) - (E s - 1) ^ 2 * (w * (w - m)) =
      w * (E s - 1) * (α - β) + (w - m) * (E s - 1) * α + α * (α - β) := by
    rw [hαe, hβe]; ring
  rw [key]
  have h0 : 0 ≤ ‖E s - 1‖ := norm_nonneg _
  have h1 : ‖E s - 1‖ ≤ 1 := PadicInt.norm_le_one _
  have hw : ‖w‖ ≤ 1 := PadicInt.norm_le_one _
  have hwm : ‖w - m‖ ≤ 1 := PadicInt.norm_le_one _
  have hab : ‖α - β‖ ≤ ‖E s - 1‖ ^ 2 := by
    rw [sub_eq_add_neg]
    refine (PadicInt.nonarchimedean _ _).trans (max_le hα ?_)
    rwa [norm_neg]
  have t1 : ‖w * (E s - 1) * (α - β)‖ ≤ ‖E s - 1‖ ^ 3 := by
    rw [norm_mul, norm_mul]
    calc ‖w‖ * ‖E s - 1‖ * ‖α - β‖ ≤ 1 * ‖E s - 1‖ * ‖E s - 1‖ ^ 2 := by gcongr
      _ = ‖E s - 1‖ ^ 3 := by ring
  have t2 : ‖(w - m) * (E s - 1) * α‖ ≤ ‖E s - 1‖ ^ 3 := by
    rw [norm_mul, norm_mul]
    calc ‖w - m‖ * ‖E s - 1‖ * ‖α‖ ≤ 1 * ‖E s - 1‖ * ‖E s - 1‖ ^ 2 := by gcongr
      _ = ‖E s - 1‖ ^ 3 := by ring
  have t3 : ‖α * (α - β)‖ ≤ ‖E s - 1‖ ^ 3 := by
    rw [norm_mul]
    have hsq : ‖E s - 1‖ ^ 2 ≤ ‖E s - 1‖ := pow_le_of_le_one h0 h1 two_ne_zero
    calc ‖α‖ * ‖α - β‖ ≤ ‖E s - 1‖ ^ 2 * ‖E s - 1‖ ^ 2 := by gcongr
      _ ≤ ‖E s - 1‖ ^ 2 * ‖E s - 1‖ := by gcongr
      _ = ‖E s - 1‖ ^ 3 := by ring
  exact (PadicInt.nonarchimedean _ _).trans
    (max_le ((PadicInt.nonarchimedean _ _).trans (max_le t1 t2)) t3)

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem ap2_maps (T : MulAut F) (N : Subgroup F) (hT : ∀ x, x⁻¹ * T x ∈ N) (k : ℕ) :
    ∀ x ∈ N, (T ^ k) x ∈ N := by
  induction k with
  | zero => intro x hx; rwa [pow_zero, MulAut.one_apply]
  | succ k ih =>
    intro x hx
    rw [pow_succ', MulAut.mul_apply, ← mul_inv_cancel_left ((T ^ k) x) (T ((T ^ k) x))]
    exact N.mul_mem (ih x hx) (hT _)

theorem ap2_iter (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (N : Subgroup F) (j : ℕ) (w : ℤ_[p])
    (hT : Triv (φ ^ p ^ j : MulAut F) N) (lam : ContinuousPadicHoms p N) (hlam : lam ∈ weightSpace₂ p φ E N j w)
    (k : ℕ) : ∀ x y : N, (y : F) = ((φ ^ p ^ j) ^ k : MulAut F) (x : F) →
      (lam : N → ℚ_[p]) y = ((E ((p : ℤ_[p]) ^ j * w) : ℤ_[p]) : ℚ_[p]) ^ k * (lam : N → ℚ_[p]) x := by
  have hl : ∀ x y : N, (y : F) = (φ ^ p ^ j : MulAut F) (x : F) →
      (lam : N → ℚ_[p]) y = ((E ((p : ℤ_[p]) ^ j * w) : ℤ_[p]) : ℚ_[p]) * (lam : N → ℚ_[p]) x :=
    hlam
  induction k with
  | zero =>
    intro x y hxy
    rw [pow_zero, MulAut.one_apply] at hxy
    rw [Subtype.ext hxy, pow_zero, one_mul]
  | succ k ih =>
    intro x y hxy
    rw [pow_succ', MulAut.mul_apply] at hxy
    have hz : ((φ ^ p ^ j) ^ k : MulAut F) (x : F) ∈ N := ap2_maps _ N hT k x x.2
    rw [hl ⟨_, hz⟩ y hxy, ih x ⟨_, hz⟩ rfl, pow_succ]
    ring

theorem ap2_phi (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (N : Subgroup F) (j : ℕ) (w : ℤ_[p])
    (hE : IsExp p E) (hT : Triv (φ ^ p ^ j : MulAut F) N) (lam : ContinuousPadicHoms p N)
    (hlam : lam ∈ weightSpace₂ p φ E N j w) (t : ℕ) (hjt : j ≤ t) (Φ : Module.End ℚ_[p] (ContinuousPadicHoms p N))
    (hΦ : ∀ (lam : ContinuousPadicHoms p N) (x y : N), (y : F) = (φ ^ p ^ t : MulAut F) (x : F) →
      (Φ lam : N → ℚ_[p]) x = (lam : N → ℚ_[p]) y) :
    Φ lam = ((E ((p : ℤ_[p]) ^ t * w) : ℤ_[p]) : ℚ_[p]) • lam := by
  have hpow : (φ ^ p ^ t : MulAut F) = (φ ^ p ^ j) ^ (p ^ (t - j)) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hjt]
  have harg : ((p ^ (t - j) : ℕ) : ℤ_[p]) * ((p : ℤ_[p]) ^ j * w) = (p : ℤ_[p]) ^ t * w := by
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjt]
  refine Subtype.ext (funext fun x => ?_)
  have hy : ((φ ^ p ^ j) ^ (p ^ (t - j)) : MulAut F) (x : F) ∈ N := ap2_maps _ N hT _ x x.2
  rw [hΦ lam x ⟨_, hy⟩ (by rw [hpow]), ap2_iter p φ E N j w hT lam hlam _ x ⟨_, hy⟩ rfl,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ← PadicInt.coe_pow,
    ← AbsoluteGrothendieck.SecondMomentModules.isExp_map_natCast_mul p E hE, harg]

end Group

theorem ap2_tr {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype ι]
    [DecidableEq ι] (Bs : Module.Basis ι K M) (c G : Module.End K M) (g : ι → K)
    (hG : ∀ i, G (Bs i) = g i • Bs i) :
    LinearMap.trace K M (c * G) = ∑ i, g i * Bs.repr (c (Bs i)) i := by
  rw [LinearMap.trace_eq_matrix_trace K Bs, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.End.mul_apply, hG, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul]

theorem ap2_eig : tracesAgainstPullback p := by
  intro F _ _ φ E m N j D d c hfd hE hT hD hu hd hc
  have := hfd
  have hsp := iSup_weightSpace_eq_top p φ E N j D hD hu
  have hspan : Submodule.span ℚ_[p] (⋃ w, (weightSpace₂ p φ E N j w : Set (ContinuousPadicHoms p N))) = ⊤ := by
    rw [Submodule.span_iUnion]
    simpa only [Submodule.span_eq] using hsp
  obtain ⟨b, hbS, hbsp, hli⟩ :=
    exists_linearIndependent ℚ_[p] (⋃ w, (weightSpace₂ p φ E N j w : Set (ContinuousPadicHoms p N)))
  let Bs : Module.Basis b ℚ_[p] (ContinuousPadicHoms p N) :=
    Module.Basis.mk hli (le_of_eq (by rw [Subtype.range_coe, hbsp, hspan]))
  haveI : Fintype b := FiniteDimensional.fintypeBasisIndex Bs
  classical
  have hBs : ∀ i : b, Bs i = (i : ContinuousPadicHoms p N) := fun i => Module.Basis.mk_apply hli _ i
  have hw : ∀ i : b, ∃ w, (i : ContinuousPadicHoms p N) ∈ weightSpace₂ p φ E N j w :=
    fun i => Set.mem_iUnion.mp (hbS i.2)
  choose wf hwf using hw
  refine ⟨∑ i, ‖Bs.repr (c (Bs i)) i‖, fun t hjt Φ hΦ => ?_⟩
  have hΦi : ∀ i, Φ (Bs i) = ((E ((p : ℤ_[p]) ^ t * wf i) : ℤ_[p]) : ℚ_[p]) • Bs i := fun i => by
    rw [hBs]; exact ap2_phi p φ E N j (wf i) hE hT _ (hwf i) t hjt Φ hΦ
  have hDi : ∀ i, D (Bs i) = ((wf i : ℤ_[p]) : ℚ_[p]) • Bs i := fun i => by
    rw [hBs]; exact hD (wf i) _ (hwf i)
  have hX : ∀ i, ((Φ - 1) * (Φ - ((E ((p : ℤ_[p]) ^ t * m) : ℤ_[p]) : ℚ_[p]) • 1)) (Bs i) =
      ((((E ((p : ℤ_[p]) ^ t * wf i) : ℤ_[p]) : ℚ_[p]) - 1) *
        (((E ((p : ℤ_[p]) ^ t * wf i) : ℤ_[p]) : ℚ_[p]) -
          ((E ((p : ℤ_[p]) ^ t * m) : ℤ_[p]) : ℚ_[p]))) • Bs i := fun i => by
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, hΦi, map_sub, map_smul]
    module
  have hY : ∀ i, (D * (D - (m : ℚ_[p]) • 1)) (Bs i) =
      (((wf i : ℤ_[p]) : ℚ_[p]) * (((wf i : ℤ_[p]) : ℚ_[p]) - (m : ℚ_[p]))) • Bs i := fun i => by
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, hDi, map_sub, map_smul]
    module
  rw [LinearMap.trace_mul_comm ℚ_[p] (D * (D - (m : ℚ_[p]) • 1)) c, ap2_tr Bs c _ _ hX,
    ap2_tr Bs c _ _ hY]
  conv_lhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  generalize Bs.repr (c (Bs i)) i = r
  calc _ = ‖(((E ((p : ℤ_[p]) ^ t * wf i) - 1) * (E ((p : ℤ_[p]) ^ t * wf i) -
          E ((p : ℤ_[p]) ^ t * m)) - (E ((p : ℤ_[p]) ^ t) - 1) ^ 2 * (wf i * (wf i - m)) :
          ℤ_[p]) : ℚ_[p]) * r‖ := by
        congr 1; push_cast; ring
    _ ≤ _ := by
        rw [norm_mul, PadicInt.padic_norm_e_of_padicInt]
        exact mul_le_mul_of_nonneg_right (crossedHom_secondOrderEstimate_holds p E hE _ _ _) (norm_nonneg _)

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
