import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.HighPower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Multiplier.LongBlocks

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.F MulAut Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open Subgroup (zpowers)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q}
def basisBilinForm {g : ℕ} (x : Fin g ⊕ Fin g → U) : LinearMap.BilinForm ℂ_[p] (formSubmodule (p := p) U) :=
  LinearMap.mk₂ ℂ_[p] (fun a b => SurfaceGroupOuterActions.mu (fun i => a.1 (x i)) fun i => b.1 (x i))
    (fun a a' b => by simp only [SurfaceGroupOuterActions.mu, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c a b => by simp only [SurfaceGroupOuterActions.mu, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun a b b' => by simp only [SurfaceGroupOuterActions.mu, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c a b => by simp only [SurfaceGroupOuterActions.mu, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
theorem basisBilinForm_apply {g : ℕ} (x : Fin g ⊕ Fin g → U) (a b : formSubmodule (p := p) U) : basisBilinForm x a b = SurfaceGroupOuterActions.mu (fun i => a.1 (x i)) fun i => b.1 (x i) := rfl
theorem basisBilinForm_nondegenerate (o : IsOpen (U : Set Y.Q)) {g : ℕ} {x : Fin g ⊕ Fin g → U} (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) : (basisBilinForm (p := p) x).Nondegenerate := by
  classical
  obtain ⟨l, B⟩ := exists_dual_basis_of_isProPSurfaceGroup Y o sf
  have dg : ∀ i j, l i (x j).1 = if i = j then 1 else 0 := fun i => (B.1 i).2.2
  let v : Fin g ⊕ Fin g → formSubmodule (p := p) U := fun i => ⟨zC p ∘ l i, isForm_padicComplex_comp (B.1 i).1⟩
  have z : ∀ a : formSubmodule (p := p) U, (∀ i, a.1 (x i) = 0) → a = 0 := fun a h => Subtype.ext (funext fun y => by rw [B.2 a.1 a.2 y]; simp [h])
  exact ⟨fun a h => z a (Sum.rec (fun i => by simpa [basisBilinForm_apply, SurfaceGroupOuterActions.mu, v, dg, apply_ite (zC p)] using h (v (.inr i))) fun i => by simpa [basisBilinForm_apply, SurfaceGroupOuterActions.mu, v, dg, apply_ite (zC p)] using h (v (.inl i))),
    fun a h => z a (Sum.rec (fun i => by simpa [basisBilinForm_apply, SurfaceGroupOuterActions.mu, v, dg, apply_ite (zC p)] using h (v (.inr i))) fun i => by simpa [basisBilinForm_apply, SurfaceGroupOuterActions.mu, v, dg, apply_ite (zC p)] using h (v (.inl i)))⟩
variable {s : MulAut Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q u : ℤ_[p]ˣ}
theorem b0_l1 (tp : IsInfiniteTwistedPairMultiplier τ s q u) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1))) : lm p (zC p ((1 : ℤ_[p]ˣ) : ℤ_[p])) = 0 := tendsto_nhds_unique (tendsto_prime_pow_quotient_log_unit ht (hasMultiplier_line_generator_one tp)) (by simp)
theorem b0_fr (tp : IsInfiniteTwistedPairMultiplier τ s q u) (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1))) (nq : ‖(q : ℤ_[p]) - 1‖ < 1) (o : IsOpen (U : Set Y.Q)) {g : ℕ} {x : Fin g ⊕ Fin g → U} (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) :
    ∃ N S : End ℂ_[p] (formSubmodule (p := p) U), (∀ l, (N l).1 = lg (τ (ofAdd 1)) l.1) ∧ (∀ l, (S l).1 = lg s l.1) ∧ (∀ β l, l ∈ S.maxGenEigenspace β ↔ HasGeneralizedWeight s β l.1) ∧ (∀ a b, basisBilinForm x (N a) b + basisBilinForm x a (N b) = 0) ∧
      (∀ a b, basisBilinForm x (S a) b + basisBilinForm x a (S b) = lm p (zC p u) * basisBilinForm x a b) ∧ N * S - S * N = lm p (zC p q) • N := by
  obtain ⟨N, n1, -⟩ := exists_log_end_formSubmodule (U := U) ht o
  obtain ⟨S, s1, s2⟩ := exists_log_end_formSubmodule (U := U) hs o
  have ad : ∀ {k : MulAut Y.Q} {v : ℤ_[p]ˣ} {K : End ℂ_[p] (formSubmodule (p := p) U)}, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → HasMultiplier₂ k v → (∀ l, (K l).1 = lg k l.1) → ∀ a b, basisBilinForm x (K a) b + basisBilinForm x a (K b) = lm p (zC p v) * basisBilinForm x a b := fun {k v K} sm hm e a b => by
    have h : basisBilinForm x (K a) b = basisBilinForm x a (lm p (zC p v) • b - K b) := by
      rw [basisBilinForm_apply, basisBilinForm_apply]
      simp only [e, Submodule.coe_sub, Submodule.coe_smul]
      exact mu_log_left_eq_mu_smul_sub_log_right sm hm o sf a.2 b.2
    rw [h, map_sub, map_smul, smul_eq_mul]; ring
  refine ⟨N, S, n1, s1, s2, fun a b => by rw [ad ht (hasMultiplier_line_generator_one tp) n1, b0_l1 tp ht, zero_mul], ad hs tp.2.1 s1, LinearMap.ext fun l => Subtype.ext ?_⟩
  simpa [n1, s1] using (fr_op tp hs ht nq o).1 l.1 l.2
theorem bottomWeights_aux {k : MulAut Y.Q} {N : End ℂ_[p] (formSubmodule (p := p) U)} (n1 : ∀ l, (N l).1 = lg k l.1) (j : ℕ) (l) : ((N ^ j) l).1 = (lg k)^[j] l.1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', End.mul_apply, n1, ih, Function.iterate_succ_apply']
theorem b0_hi {k : MulAut Y.Q} (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (o : IsOpen (U : Set Y.Q)) {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom U l) (j : ℕ) : IsZeroExtendedHom U ((lg k)^[j] l) := by
  induction j with
  | zero => exact a
  | succ j ih => rw [Function.iterate_succ_apply']; exact log_form_isForm h o ih
theorem log_iterate_indicator {k : MulAut Y.Q} (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (o : IsOpen (O : Set Y.Q)) (l : Y.Q → ℂ_[p]) (j : ℕ) : (lg k)^[j] (Set.indicator O l) = Set.indicator O ((lg k)^[j] l) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, lg_indicator₂ h o, Function.iterate_succ_apply']
theorem log_smul₂ {k : MulAut Y.Q} (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (o : IsOpen (U : Set Y.Q)) {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom U l) (c : ℂ_[p]) : lg k (c • l) = c • lg k l := by
  have := lg_add_smul_of_form h o (formSubmodule (p := p) U).zero_mem a c
  rwa [zero_add, log_zero_form, zero_add] at this
section
variable (tp : IsInfiniteTwistedPairMultiplier τ s q u) (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1))) (nq : ‖(q : ℤ_[p]) - 1‖ < 1)
  (F : ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → ∀ y, IsRootDifference (zpowers (τ (ofAdd 1))) U y → lg (τ (ofAdd 1)) l = 0 → lg s l y = lm p (zC p q) * l y)
include tp hs ht nq
theorem b0_wd (o : IsOpen (U : Set Y.Q)) {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom U l) : ∀ w : List (zpowers (τ (ofAdd 1))), ∃ e : ℂ_[p], w.foldr (lg ·.1) l = e • (lg (τ (ofAdd 1)))^[w.length] l
  | [] => ⟨1, by simp⟩
  | d :: w => by
    obtain ⟨e, h⟩ := b0_wd o a w
    obtain ⟨_, n, rfl⟩ := d
    have i := b0_hi ht o a w.length
    refine ⟨zC p n * e, ?_⟩
    rw [List.foldr_cons, h, List.length_cons, Function.iterate_succ_apply']
    show lg (τ (ofAdd 1) ^ n) _ = _
    rw [line_generator_zpow, (fr_op tp hs ht nq o).2.2 _ _ ((formSubmodule (p := p) U).smul_mem e i), log_smul₂ ht o i, smul_smul]
include F
theorem eq_zero_on_root_differences_of_log_eq_zero (o : IsOpen (U : Set Y.Q)) {a : ℂ_[p]} (n : a ≠ lm p (zC p q)) {y} (r : IsRootDifference (zpowers (τ (ofAdd 1))) U y) : ∀ (m : ℕ) (f : Y.Q → ℂ_[p]), IsZeroExtendedHom U f → lg (τ (ofAdd 1)) f = 0 → (fun f => lg s f - a • f)^[m] f = 0 → f y = 0 := by
  intro m
  induction m with
  | zero => exact fun f _ _ e => by rw [show f = 0 from e]; rfl
  | succ m ih =>
    intro f h z e
    obtain ⟨w1, w2⟩ := fr_w3 tp hs ht nq o h z
    have t : lg (τ (ofAdd 1)) (lg s f - a • f) = 0 := by rw [sub_eq_add_neg, ← neg_smul, lg_add_smul_of_form ht o w1 h, w2, z]; simp
    have := ih _ ((formSubmodule (p := p) U).sub_mem w1 ((formSubmodule (p := p) U).smul_mem a h)) t (by rwa [Function.iterate_succ_apply] at e)
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, F U o f h y r z, ← sub_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 n.symm)
theorem exists_bottom_weight_eq_int_mul (J : ∀ U, IsOpenCharacteristicSubgroup U → ∀ (l : Y.Q → ℂ_[p]) β, IsZeroExtendedHom U l → lg (τ (ofAdd 1)) l ≠ 0 → lg (τ (ofAdd 1)) (lg (τ (ofAdd 1)) l) = 0 → HasGeneralizedWeight s β (lg (τ (ofAdd 1)) l) → ∃ α : ℚ, (α = -1 ∨ 0 ≤ α) ∧ β = α * lm p (zC p q))
    (C : ∀ U, IsOpenCharacteristicSubgroup U → ∀ (l : Y.Q → ℂ_[p]) (α : ℚ), IsZeroExtendedHom U l → 0 < α → lg (τ (ofAdd 1)) (lg (τ (ofAdd 1)) l) = 0 → HasGeneralizedWeight s (α * lm p (zC p q)) (lg (τ (ofAdd 1)) l) → (∀ y, IsRootDifference (zpowers (τ (ofAdd 1))) U y → lg (τ (ofAdd 1)) l y = 0) → lg (τ (ofAdd 1)) l = 0)
    (L0 : lm p (zC p q) ≠ 0) (o : IsOpen (U : Set Y.Q)) {l : Y.Q → ℂ_[p]} {β : ℂ_[p]} (hl : IsZeroExtendedHom U l) (h1 : lg (τ (ofAdd 1)) l ≠ 0) (h2 : lg (τ (ofAdd 1)) (lg (τ (ofAdd 1)) l) = 0) (h3 : HasGeneralizedWeight s β (lg (τ (ofAdd 1)) l)) :
    ∃ b : ℤ, -1 ≤ b ∧ b ≤ 1 ∧ β = b * lm p (zC p q) := by
  obtain ⟨O, le, cO⟩ := exists_cr_le_of_isOpen o
  have r1 := lg_indicator₂ ht cO.1 l
  have hl' := (Ho_indicator_and_eq_zero_of_restrict hl cO.1 le).1
  have n1 : lg (τ (ofAdd 1)) (Set.indicator O l) ≠ 0 := fun e => h1 ((Ho_indicator_and_eq_zero_of_restrict (log_form_isForm ht o hl) cO.1 le).2 fun y hy => by
    have := congrFun e y
    rwa [r1, Set.indicator_of_mem hy] at this)
  have n2 : lg (τ (ofAdd 1)) (lg (τ (ofAdd 1)) (Set.indicator O l)) = 0 := by rw [r1, lg_indicator₂ ht cO.1, h2]; simp
  have n3 : HasGeneralizedWeight s β (lg (τ (ofAdd 1)) (Set.indicator O l)) := by rw [r1]; exact (hasGeneralizedWeight_indicator_iff hs o cO.1 le (log_form_isForm ht o hl)).2 h3
  obtain ⟨α, ha, hβ⟩ := J O cO _ β hl' n1 n2 n3
  rcases ha with rfl | ha
  · exact ⟨-1, le_rfl, by norm_num, by rw [hβ]; norm_num⟩
  rcases ha.eq_or_lt with rfl | pos
  · exact ⟨0, by norm_num, by norm_num, by rw [hβ]; norm_num⟩
  by_cases a1 : α = 1
  · exact ⟨1, by norm_num, le_rfl, by rw [hβ, a1]; norm_num⟩
  obtain ⟨m, hm⟩ := n3
  refine (n1 (C O cO _ α hl' pos n2 (hβ ▸ ⟨m, hm⟩) fun y r => eq_zero_on_root_differences_of_log_eq_zero tp hs ht nq F cO.1 (a := β) (fun e => a1 ?_) r m _ (log_form_isForm ht cO.1 hl') n2 hm)).elim
  have : ((α : ℂ_[p]) - 1) * lm p (zC p q) = 0 := by rw [sub_mul, one_mul, ← hβ, e, sub_self]
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right L0)
end
end ProPGrothendieck.SO.A.B
