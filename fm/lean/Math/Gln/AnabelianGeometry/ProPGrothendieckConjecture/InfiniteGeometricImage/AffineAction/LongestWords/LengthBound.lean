import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.LongestWords.LayerLogarithms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.LongestWords.UnipotentIdentity

noncomputable section
namespace ProPGrothendieck.SO.A
open Module Filter ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.F (HasGeneralizedWeight)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {t s : MulAut Y.Q}
theorem small_automorphism_zpow (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (a : ℤ) : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (t ^ a) := automorphism_condition_top_iff.2 (cg_cl.1 (Subgroup.zpow_mem (Subgroup.closure {k : MulAut Y.Q | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k}) (Subgroup.subset_closure h) a))
theorem log_apply_zero_function (k : MulAut Y.Q) : lg k (0 : Y.Q → ℂ_[p]) = 0 :=
  funext fun y => (Tendsto.limUnder_eq (tendsto_const_nhds.congr fun j => by simp) : limUnder atTop (fun j : ℕ => ((p : ℂ_[p]) ^ j)⁻¹ * ((0 : Y.Q → ℂ_[p]) ((k ^ p ^ j) y) - (0 : Y.Q → ℂ_[p]) y)) = 0)
theorem log_one_automorphism (f : Y.Q → ℂ_[p]) : lg (1 : MulAut Y.Q) f = 0 :=
  funext fun y => (Tendsto.limUnder_eq (tendsto_const_nhds.congr fun j => by simp) : limUnder atTop (fun j : ℕ => ((p : ℂ_[p]) ^ j)⁻¹ * (f (((1 : MulAut Y.Q) ^ p ^ j) y) - f y)) = 0)
theorem exists_layer_logarithms_and_form {u : ℤ_[p]ˣ} (ht : HasMultiplier₂ t 1) (hs : HasMultiplier₂ s u) (mt : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (ms : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) {O : Subgroup Y.Q} (c : IsOpenCharacteristicSubgroup O) :
    ∃ (V : Submodule ℂ_[p] (Y.Q → ℂ_[p])) (ω : LinearMap.BilinForm ℂ_[p] V) (N S : End ℂ_[p] V), (∀ l, l ∈ V ↔ IsZeroExtendedHom O l) ∧ FiniteDimensional ℂ_[p] V ∧ ω.Nondegenerate ∧ (∀ (a : ℤ) (l : V), lg (t ^ a) l.1 = (a : ℂ_[p]) • (N l).1) ∧
      (∀ l : V, lg s l.1 = (S l).1) ∧ (∀ x y, ω (N x) y + ω x (N y) = 0) ∧ ∀ x y, ω (S x) y + ω x (S y) = ChosenLogarithm (zC p u) * ω x y := by
  obtain ⟨V, ω, hV, fd, nd, H⟩ := exists_layer_logarithms Y O c
  obtain ⟨N, n1, n2, n3, n4⟩ := H t 1 ht
  obtain ⟨S, s1, -, s3, -⟩ := H s u hs
  refine ⟨V, ω, N, S, hV, fd, nd, fun a l => ?_, fun l => by simpa using s1 1 one_ne_zero (by simpa using ms) l, fun x y => by rw [n3, n4.2 IsOfFinOrder.one, zero_mul], s3⟩
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · rcases eq_or_ne n 0 with rfl | n0
    · simp [log_one_automorphism]
    · rw [zpow_natCast, n1 n n0 (by simpa using small_automorphism_zpow mt n) l, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  · rcases eq_or_ne n 0 with rfl | n0
    · simp [log_one_automorphism]
    · rw [zpow_neg, zpow_natCast, ← inv_pow, n2 n n0 (by simpa using small_automorphism_zpow mt (-n)) l, Int.cast_neg, Int.cast_natCast, neg_smul, Nat.cast_smul_eq_nsmul]
variable {V : Submodule ℂ_[p] (Y.Q → ℂ_[p])} {N S : End ℂ_[p] V}
theorem log_word_eq_smul_pow (eN : ∀ (a : ℤ) (l : V), lg (t ^ a) l.1 = (a : ℂ_[p]) • (N l).1) (l : V) : ∀ w : List (Subgroup.zpowers t), ∃ e : ℂ_[p], w.foldr (lg ·.1) l.1 = e • ((N ^ w.length) l).1
  | [] => ⟨1, by simp⟩
  | k :: w => by
    obtain ⟨e, h⟩ := log_word_eq_smul_pow eN l w
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 k.2
    exact ⟨a * e, by rw [List.foldr_cons, h, ← ha, ← Submodule.coe_smul, eN, map_smul, List.length_cons, pow_succ', End.mul_apply, Submodule.coe_smul, smul_smul]⟩
theorem iterate_log_sub_smul_eq_pow (eS : ∀ l : V, lg s l.1 = (S l).1) (β : ℂ_[p]) (m : ℕ) : ∀ z : V, (fun f => lg s f - β • f)^[m] z.1 = (((S - β • 1) ^ m) z).1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro z
    rw [Function.iterate_succ_apply, pow_succ, End.mul_apply, ← ih]
    exact congrArg _ (by simp [eS])
theorem length_le_weight_add_two_of_pow_ne_zero {L c : ℂ_[p]} {O : Subgroup Y.Q} (cO : IsOpenCharacteristicSubgroup O) {ω : LinearMap.BilinForm ℂ_[p] V} [FiniteDimensional ℂ_[p] V] (hV : ∀ l, l ∈ V ↔ IsZeroExtendedHom O l) (nd : ω.Nondegenerate)
    (eN : ∀ (a : ℤ) (l : V), lg (t ^ a) l.1 = (a : ℂ_[p]) • (N l).1) (eS : ∀ l : V, lg s l.1 = (S l).1) (hN : ∀ x y, ω (N x) y + ω x (N y) = 0) (hS : ∀ x y, ω (S x) y + ω x (S y) = c * ω x y) (vu : IsVirtuallyUnipotentOnLayers (.zpowers t))
    (F : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg t (lg s l) - lg s (lg t l) = L • lg t l) (J : ∀ (l : Y.Q → ℂ_[p]) β, IsZeroExtendedHom O l → lg t l ≠ 0 → lg t (lg t l) = 0 → HasGeneralizedWeight s β (lg t l) → ∃ α : ℚ, (α = -1 ∨ 0 ≤ α) ∧ β = α * L)
    {r : ℕ} (r0 : r ≠ 0) (h : N ^ r ≠ 0) : ∃ γ : ℚ, c = γ * L ∧ (r : ℚ) ≤ γ + 2 := by
  have eT : ∀ l : V, lg t l.1 = (N l).1 := fun l => by simpa using eN 1 l
  have cm : N * S - S * N = L • N := LinearMap.ext fun l => Subtype.ext (by simpa [eT, eS] using F l.1 ((hV _).1 l.2))
  obtain ⟨n, n0, N', hL⟩ := vu t (Subgroup.mem_zpowers t) O cO
  obtain ⟨j, hj⟩ := log_nilpotent_of_Lg hL
  have e' : ∀ l : V, N' l.1 = (((n : ℂ_[p]) • N) l).1 := fun l => by
    have a := log_pow_form_eq_smul hL 1 ((hV _).1 l.2)
    rw [pow_one, one_smul, ← zpow_natCast, eN] at a
    simpa using a.symm
  have e2 : ∀ (i : ℕ) (l : V), (N' ^ i) l.1 = ((((n : ℂ_[p]) • N) ^ i) l).1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro l; rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, e', ih]
  have nz : N ^ j = 0 := by
    have : ((n : ℂ_[p]) • N) ^ j = 0 := LinearMap.ext fun l => Subtype.ext ((e2 j l).symm.trans (hj _ ((hV _).1 l.2)))
    rw [smul_pow] at this
    exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 n0))
  classical
  have ex : ∃ j : ℕ, N ^ j = 0 := ⟨j, nz⟩
  obtain ⟨r', hr, h0, h1⟩ : ∃ r', r ≤ r' ∧ N ^ r' ≠ 0 ∧ N ^ (r' + 1) = 0 := by
    have sp := Nat.find_spec ex
    have mn := fun i => Nat.find_min (m := i) ex
    generalize Nat.find ex = j0 at sp mn
    have l : r < j0 := lt_of_not_ge fun g => h (pow_eq_zero_of_le g sp)
    obtain ⟨i, rfl⟩ : ∃ i, j0 = i + 1 := ⟨j0 - 1, by omega⟩
    exact ⟨i, by omega, mn i (by omega), sp⟩
  rcases r' with _ | r'
  · exact (r0 (by omega)).elim
  obtain ⟨x, y, a, b, m, x0, y0, xa, yb, e⟩ := exists_dual_bottoms_longest_blocks nd hN hS cm h0
  have bot : ∀ (x : V) (a : ℂ_[p]), (N ^ (r' + 1)) x ≠ 0 → ((S - a • 1) ^ m) ((N ^ (r' + 1)) x) = 0 → ∃ α : ℚ, (α = -1 ∨ 0 ≤ α) ∧ a = α * L := fun x a x0 xa => by
    have q : lg t ((N ^ r') x).1 = ((N ^ (r' + 1)) x).1 := by rw [eT, ← End.mul_apply, ← pow_succ']
    refine J _ a ((hV _).1 ((N ^ r') x).2) (q ▸ fun o => x0 (Subtype.ext o)) ?_ ⟨m, ?_⟩
    · rw [q, eT, ← End.mul_apply, ← pow_succ', h1]; rfl
    · rw [q, iterate_log_sub_smul_eq_pow eS, xa]; rfl
  obtain ⟨α, ha, rfl⟩ := bot x a x0 xa
  obtain ⟨α', hb, rfl⟩ := bot y b y0 yb
  refine ⟨α + α' + (r' + 1 : ℕ), by rw [← e]; push_cast; ring, ?_⟩
  have : (r : ℚ) ≤ (r' + 1 : ℕ) := by exact_mod_cast hr
  have a1 : -1 ≤ α := ha.elim (fun o => o.ge) fun o => by linarith
  have a2 : -1 ≤ α' := hb.elim (fun o => o.ge) fun o => by linarith
  linarith
end ProPGrothendieck.SO.A
