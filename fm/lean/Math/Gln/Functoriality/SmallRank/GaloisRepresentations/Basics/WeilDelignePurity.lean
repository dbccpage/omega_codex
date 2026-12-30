import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.SteinbergStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.AttachedRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.PadicHodgeTheory
section
open Module Polynomial
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Wf
open WeilDeligneTheory.P
lemma pow_bd {a R C D : ℝ} (R0 : 0 < R) (D0 : 0 < D) (h : ∀ k : ℕ, D * a ^ k ≤ C * R ^ k) : a ≤ R := by
  by_contra c
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / D) ((one_lt_div R0).2 (not_le.1 c))
  rw [div_pow, div_lt_div_iff₀ D0 (pow_pos R0 k)] at hk
  linarith [h k]
lemma sums_bd {M : Multiset ℂ} {R C : ℝ} (R0 : 0 < R) (h : ∀ k : ℕ, ‖(M.map (· ^ k)).sum‖ ≤ C * R ^ k)
    {μ} (hμ : μ ∈ M) : ‖μ‖ ≤ R := by
  classical
  have key : ∀ p : ℂ[X], ∃ C : ℝ, ∀ k : ℕ, ‖(M.map fun a => p.eval a * a ^ k).sum‖ ≤ C * R ^ k := fun p => by
    induction p using Polynomial.induction_on' with
    | add p p' a b =>
      obtain ⟨C, a⟩ := a; obtain ⟨C', b⟩ := b
      refine ⟨C + C', fun k => ?_⟩
      simp only [eval_add, add_mul, Multiset.sum_map_add]
      exact (norm_add_le _ _).trans (add_le_add (a k) (b k))
    | monomial i c =>
      refine ⟨‖c‖ * (C * R ^ i), fun k => ?_⟩
      simp only [eval_monomial, mul_assoc, ← pow_add, Multiset.sum_map_mul_left, norm_mul]
      exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
  obtain ⟨C', h'⟩ := key (∏ ν ∈ M.toFinset.erase μ, (X - Polynomial.C ν))
  refine pow_bd (C := C') (D := ‖(M.count μ : ℂ) * ∏ ν ∈ M.toFinset.erase μ, (μ - ν)‖) R0
    (norm_pos_iff.2 (mul_ne_zero (Nat.cast_ne_zero.2 (Multiset.count_ne_zero.2 hμ))
      (Finset.prod_ne_zero_iff.2 fun ν hν => sub_ne_zero.2 (Finset.ne_of_mem_erase hν).symm))) fun k => ?_
  have := h' k
  rw [Finset.sum_multiset_map_count, Finset.sum_eq_single μ (fun ν a b => by
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨b, a⟩) (by simp)]; simp)
    (fun c => absurd (Multiset.mem_toFinset.2 hμ) c)] at this
  simpa [eval_prod, mul_assoc] using this
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {A s N : End ℂ V} {ν : ℂ}
  {P : ℕ → Submodule ℂ V}
omit [FiniteDimensional ℂ V] in
lemma rel_pow' (h : A * N = ν • (N * A)) (k : ℕ) : A ^ k * N = ν ^ k • (N * A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ', ← pow_succ]
lemma eig_bd (hA : A * N = ν • (N * A)) (hs : s * N = ν • (N * s)) (hν : ν ≠ 0) (hn : IsNilpotent (A - s))
    (hc : Commute A s) (J : EquivariantJordanDecomposition N P) {j} (st : IsStableUnderEnd s (P j)) {R C : ℝ} (R0 : 0 < R)
    (h : ∀ k : ℕ, ‖pr (A ^ k) N j‖ ≤ C * R ^ k) {p} {μ : ℂ} (hp : p ∈ P j) (p0 : p ≠ 0) (e : s p = μ • p) :
    ‖μ‖ * ‖ν‖ ^ j ≤ R := by
  obtain ⟨M, h1, h2⟩ := tri _ (P j) (s.restrict st) rfl
  have n0 : 0 < ‖ν‖ ^ j := pow_pos (norm_pos_iff.2 hν) j
  have hμ : μ ∈ M := by
    have := h1 1 μ
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot.2 ((Submodule.ne_bot_iff _).2
      ⟨⟨p, hp⟩, Subtype.ext (by simp [e]), fun c => p0 (congrArg Subtype.val c)⟩), eq_comm,
      Multiset.prod_eq_zero_iff, Multiset.mem_map] at this
    obtain ⟨b, hb, e⟩ := this
    rwa [show μ = b by linear_combination e]
  rw [← le_div_iff₀ n0]
  refine sums_bd (C := C) (div_pos R0 n0) (fun k => ?_) hμ
  have stk : ∀ v ∈ P j, (s ^ k) v ∈ P j := fun v hv => End.pow_apply_mem_of_forall_mem k st v hv
  have := h k
  rw [primitiveTrace_eq_of_isNilpotent_sub (rel_pow' hA k) (rel_pow' hs k) (pow_ne_zero k hν) (nil_pow_sub hn hc k),
    J.primitiveTrace_eq_pow_mul_trace (rel_pow' hs k) (pow_ne_zero k hν) stk, tO, dif_pos stk, ← End.pow_restrict k st, h2,
    norm_mul, norm_pow, norm_pow, ← pow_mul, mul_comm k, pow_mul] at this
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos n0 k), mul_comm]
  exact this
omit [FiniteDimensional ℂ V] in
lemma gen_nil (hn : IsNilpotent (A - s)) (hc : Commute A s) (μ) :
    A.maxGenEigenspace μ ≤ s.maxGenEigenspace μ := fun v hv => by
  rw [End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  obtain ⟨m, hm⟩ := hn.neg
  have c : Commute (-(A - s)) (A - μ • 1) :=
    (((Commute.refl A).sub_left hc.symm).sub_right ((Commute.one_right _).smul_right μ)).neg_left
  refine ⟨m + k, ?_⟩
  rw [show s - μ • 1 = -(A - s) + (A - μ • 1) by abel, c.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : m ≤ i
  · rw [pow_eq_zero_of_le h hm, zero_mul, zero_mul]; rfl
  · rw [show m + k - i = (m - i) + k by omega, pow_add]
    simp only [End.mul_apply, End.natCast_apply, map_nsmul, hk, map_zero, smul_zero]
lemma gen_map {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {a : End ℂ V}
    {b : End ℂ V'} {f : V →ₗ[ℂ] V'} (h : ∀ v, f (a v) = b (f v)) {μ v} (hv : v ∈ a.maxGenEigenspace μ) :
    f v ∈ b.maxGenEigenspace μ := by
  rw [End.mem_maxGenEigenspace] at hv ⊢
  refine hv.imp fun k hk => ?_
  have := End.commute_pow_left_of_commute (g := a - μ • 1) (f := f) (g₂ := b - μ • 1)
    (LinearMap.ext fun v => by simp [h]) k
  simpa [hk] using congr($this v)
lemma pure_s {q : ℕ} (q1 : 1 < q) {w : ℝ} (hs : s * N = (q : ℂ)⁻¹ • (N * s)) {n} (hn : N ^ n = 0)
    (J : EquivariantJordanDecomposition N P) (st : ∀ j, IsStableUnderEnd s (P j))
    (H : ∀ j, ∀ p ∈ P j, p ≠ 0 → ∀ μ : ℂ, s p = μ • p → ‖μ‖ ^ 2 = (q : ℝ) ^ (w + j)) :
    (∀ μ, ∀ v ∈ s.maxGenEigenspace μ, v ≠ 0 → ∃ i : ℤ, ‖μ‖ ^ 2 = (q : ℝ) ^ (w + i)) ∧
    ∀ i : ℕ, Set.BijOn (N ^ i) (ResidualImage.wtSpace q s (w + i)) (ResidualImage.wtSpace q s (w - i)) := by
  have q1' : (1 : ℝ) < q := by exact_mod_cast q1
  have q0 : (0 : ℝ) < q := by linarith
  have qc : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  obtain ⟨π, h1, h2, h3⟩ := J.comp hn
  let T : ∀ j i : ℕ, End ℂ (P j) := fun j i => (q : ℂ)⁻¹ ^ i • s.restrict (st j)
  have sum : ∀ v, ∑ x, EquivariantJordanDecomposition.ι N P x.1 x.2 (π x v) = v := fun v => by simpa using congr($h3 v)
  have i1 : ∀ j i p, EquivariantJordanDecomposition.ι N P j i (T j i p) = s (EquivariantJordanDecomposition.ι N P j i p) := fun j i p => by
    simp [T, EquivariantJordanDecomposition.ι, rel_ap hs]
  have i2 : ∀ x v, π x (s v) = T x.1 x.2 (π x v) := fun x v => by
    conv_lhs => rw [← sum v]
    simp only [map_sum, ← i1]
    exact (Finset.sum_eq_single x (fun y _ c => congr($(h2 x y c.symm) _)) (by simp)).trans congr($(h1 x) _)
  have K : ∀ j i μ, ∀ u ∈ (T j i).maxGenEigenspace μ, u ≠ 0 →
      ‖μ‖ ^ 2 = (q : ℝ) ^ (w + ((j - 2 * i : ℤ) : ℝ)) := fun j i μ u hu u0 => by
    obtain ⟨k, hk⟩ := (End.mem_genEigenspace_top.1 hu)
    obtain ⟨p, hp⟩ := (End.hasEigenvalue_of_hasGenEigenvalue (f := T j i) (μ := μ) (k := k)
      ((Submodule.ne_bot_iff _).2 ⟨u, End.mem_genEigenspace_nat.2 hk, u0⟩)).exists_hasEigenvector
    have e := congrArg (fun z : P j => (q : ℂ) ^ i • (z : V)) hp.apply_eq_smul
    simp only [T, LinearMap.smul_apply, Submodule.coe_smul, smul_smul, ← mul_pow, mul_inv_cancel₀ qc,
      one_pow, one_smul, LinearMap.coe_restrict_apply] at e
    have := H j p p.2 (fun c => hp.2 (Subtype.ext c)) _ e
    rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← pow_mul, ← Real.rpow_natCast] at this
    rw [eq_div_of_mul_eq (Real.rpow_pos_of_pos q0 _).ne' ((mul_comm _ _).trans this), ← Real.rpow_sub q0]
    congr 1; push_cast; ring
  have mem : ∀ (j i : ℕ) u (a : ℤ), j - 2 * i = a → EquivariantJordanDecomposition.ι N P j i u ∈ ResidualImage.wtSpace q s (w + a) := by
    rintro j i u _ rfl
    have : (⊤ : Submodule ℂ (P j)) ≤ (ResidualImage.wtSpace q s (w + (j - 2 * i : ℤ))).comap (EquivariantJordanDecomposition.ι N P j i) := by
      rw [← End.iSup_maxGenEigenspace_eq_top (T j i)]
      refine iSup_le fun μ u hu => ?_
      by_cases u0 : u = 0
      · simp [u0]
      · exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem (K j i μ u hu u0) (gen_map (i1 j i) hu))
    exact this trivial
  have van : ∀ (a : ℤ), ∀ v ∈ ResidualImage.wtSpace q s (w + a), ∀ x : EquivariantJordanDecomposition.JordanBlockIndex n,
      ((x.1 : ℕ) : ℤ) - 2 * (x.2 : ℕ) ≠ a → π x v = 0 := fun a v hv x c => by
    have : ResidualImage.wtSpace q s (w + a) ≤ LinearMap.ker (π x) := iSup₂_le fun μ hμ u hu => by
      by_contra u0
      have := hμ.symm.trans (K _ _ μ _ (gen_map (i2 x) hu) u0)
      rw [Real.rpow_right_inj q0 q1'.ne', add_right_inj, Int.cast_inj] at this
      exact c this.symm
    exact this hv
  have sh : ∀ k j i u, (N ^ k) (EquivariantJordanDecomposition.ι N P j i u) = EquivariantJordanDecomposition.ι N P j (i + k) u := fun k j i u => by
    simp [EquivariantJordanDecomposition.ι, add_comm i, pow_add]
  refine ⟨fun μ v hv v0 => ?_, fun k => ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, π x v ≠ 0 := by
      by_contra! c
      exact v0 (by rw [← sum v]; simp [c])
    exact ⟨_, K _ _ μ _ (gen_map (i2 x) hv) hx⟩
  rw [show w - k = w + ((-k : ℤ) : ℝ) by push_cast; ring, show w + k = w + ((k : ℤ) : ℝ) by simp]
  refine ⟨fun v hv => ?_, fun v hv v' hv' e => ?_, fun v hv => ?_⟩
  · rw [← sum v, map_sum]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases c : ((x.1 : ℕ) : ℤ) - 2 * (x.2 : ℕ) = k
    · rw [sh]; exact mem _ _ _ _ (by push_cast; omega)
    · simp [van k v hv x c]
  · rw [← sub_eq_zero] at e ⊢
    rw [← map_sub] at e
    have hu := Submodule.sub_mem _ hv hv'
    generalize v - v' = u at e hu
    rw [← sum u]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases c : ((x.1 : ℕ) : ℤ) - 2 * (x.2 : ℕ) = k
    swap
    · simp [van k u hu x c]
    have := congrArg (π ⟨x.1, ⟨x.2 + k, by omega⟩⟩) e
    rw [← sum u, map_sum, map_sum, map_zero, Finset.sum_eq_single x (fun y _ d => ?_) (by simp), sh] at this
    · rw [show π x u = 0 from (congr($(h1 ⟨x.1, ⟨x.2 + k, by omega⟩⟩) _)).symm.trans this, map_zero]
    by_cases c' : ((y.1 : ℕ) : ℤ) - 2 * (y.2 : ℕ) = k
    swap
    · simp [van k u hu y c']
    rw [sh]
    refine congr($(h2 ⟨x.1, ⟨x.2 + k, by omega⟩⟩ ⟨y.1, ⟨y.2 + k, by omega⟩⟩ fun z => d ?_) _)
    obtain ⟨a, b⟩ := x; obtain ⟨a', b'⟩ := y
    obtain rfl : a = a' := congrArg Sigma.fst z
    exact congrArg _ (Fin.ext (by dsimp only at c c'; omega))
  · change v ∈ (ResidualImage.wtSpace q s (w + ((k : ℤ) : ℝ))).map (N ^ k)
    rw [← sum v]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases c : ((x.1 : ℕ) : ℤ) - 2 * (x.2 : ℕ) = -k
    · have := x.2.2
      exact ⟨_, mem x.1 (x.2 - k) (π x v) _ (by omega), by rw [sh, Nat.sub_add_cancel (by omega)]⟩
    · simp [van _ v hv x c]
theorem pure_of {q : ℕ} (q1 : 1 < q) {w : ℝ} {B : End ℂ V} (hB : A * B = 1)
    (hA : A * N = (q : ℂ)⁻¹ • (N * A)) {n} (hn : N ^ n = 0)
    (h : ∀ j : ℕ, ∃ C : ℝ, ∀ k : ℕ, ‖pr (A ^ k) N j‖ ≤ C * ((q : ℝ) ^ ((w - j) / 2)) ^ k ∧
      ‖pr (B ^ k) N j‖ ≤ C * ((q : ℝ) ^ (-((w - j) / 2))) ^ k) : ResidualImage.IsPure q A N w := by
  have q0 : (0 : ℝ) < q := by positivity
  have qc : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  obtain ⟨s, P, h1, h2, h3, J, st⟩ := exists_equivariantJordanDecomposition₂ hA (inv_ne_zero qc)
  have uA : IsUnit A := .of_mul_eq_one _ hB
  have hB' : B * A = 1 := mul_eq_one_comm.1 hB
  obtain ⟨u, rfl⟩ : IsUnit s := by
    simpa using h1.neg.isUnit_add_left_of_commute uA ((Commute.refl A).sub_left h2.symm).neg_left
  have inv : ∀ {a b : End ℂ V}, a * b = 1 → b * a = 1 → a * N = (q : ℂ)⁻¹ • (N * a) →
      b * N = (q : ℂ) • (N * b) := fun {a b} e e' r => by
    have := congrArg (fun z => (q : ℂ) • (b * z * b)) r
    simp only [← mul_assoc, e', one_mul, mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ qc,
      one_smul] at this
    rw [this, mul_assoc, e, mul_one]
  have cB : Commute B u.val := (show Commute (⟨A, B, hB, hB'⟩ : (End ℂ V)ˣ).val u.val from h2).units_inv_left
  have cB' : Commute B u⁻¹.val := cB.units_inv_right
  have nB : IsNilpotent (B - u⁻¹.val) := by
    have c : Commute (B * u⁻¹.val) (A - u.val) :=
      .mul_left (.sub_right (hB'.trans hB.symm) cB) (.sub_right h2.units_inv_right.symm (by simp [Commute, SemiconjBy]))
    have := (c.isNilpotent_mul_left h1).neg
    rwa [mul_sub, cB'.eq, mul_assoc, hB', mul_one, ← cB'.eq, Units.inv_mul_cancel_right, neg_sub] at this
  obtain ⟨a, b⟩ := pure_s (w := w) q1 h3 hn J st fun j p hp p0 μ e => by
    obtain ⟨C, h⟩ := h j
    have e1 : u⁻¹.val (μ • p) = p := by rw [← e, ← End.mul_apply]; simp
    have μ0 : μ ≠ 0 := by rintro rfl; exact p0 (by simpa using e1.symm)
    have b1 := eig_bd hA h3 (inv_ne_zero qc) h1 h2 J (st j) (Real.rpow_pos_of_pos q0 _) (fun k => (h k).1)
      hp p0 e
    have b2 := eig_bd (inv hB hB' hA) (inv u.mul_inv u.inv_mul h3) qc nB cB' J (st_inv u.inv_mul (st j))
      (Real.rpow_pos_of_pos q0 _) (fun k => (h k).2) hp p0 (μ := μ⁻¹)
      (by rw [eq_inv_smul_iff₀ μ0, ← map_smul, e1])
    rw [norm_inv, Complex.norm_natCast] at b1 b2
    have m0 := norm_pos_iff.2 μ0
    rw [Real.rpow_neg q0.le, mul_comm, ← div_eq_mul_inv, ← inv_div,
      inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos q0 _)] at b2
    rw [inv_pow, ← div_eq_mul_inv] at b1
    rw [(div_eq_iff (by positivity)).1 (le_antisymm b1 b2), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_add q0, ← Real.rpow_mul q0.le]
    congr 1; push_cast; ring
  have g : ∀ μ, A.maxGenEigenspace μ = u.val.maxGenEigenspace μ := fun μ =>
    le_antisymm (gen_nil h1 h2 μ) (gen_nil (by simpa using h1.neg) h2.symm μ)
  refine ⟨fun μ hμ => ?_, by simpa only [ResidualImage.wtSpace, g] using b⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  exact a μ v (g μ ▸ (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [hv.apply_eq_smul]⟩) hv.2
end AutomorphicRepresentationsGL.Wf
end
end
section
open NumberField Matrix
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.GaloisRepresentationBasics
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {x y : Pt} {s : G} {n : ℕ}
lemma q_pos (x : Pt) : (0 : ℝ) < x.q := by have := (weil.phi x).2.2.1; positivity
lemma Z_shift (c : ℝ) (φ : Par x) (t g) : Z x (shift c φ) t g = Z x φ t g * nrm x.k x.P c g := by
  rw [Z_apply, Z_apply, ← Multiset.sum_map_mul_right]
  refine congrArg Multiset.sum ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_))
  simp only [Function.comp, TwistedIrreducibleInvariant, Complex.ofReal_add, nrm_add weil, Pi.mul_apply]; ring
lemma Z_ext {φ ψ : Par x} (h : ∀ t, ∀ g ∈ x.W, Z x φ t g = Z x ψ t g) : φ = ψ :=
  Z_inj weil x (funext fun t => funext fun g => by
    by_cases hg : g ∈ x.W
    · exact h t g hg
    · rw [Z_not _ _ _ hg, Z_not _ _ _ hg])
lemma nrm_val (z : ℂ) (g) : nrm x.k x.P z g = ((x.q : ℂ) ^ (-z)) ^ (-deg x.k x.P g) := by
  rw [nrm, ← Complex.cpow_int_mul]; congr 1; push_cast; ring
lemma Z_unr {φ : Par x} (h : Unr φ) (t) {g} (hg : g ∈ x.W) :
    Z x φ t g = ((sat φ).map (· ^ (-deg x.k x.P g))).sum := by
  rw [Z_apply]
  refine congrArg Multiset.sum ((Multiset.map_congr rfl fun a ha => ?_).trans (Multiset.map_map ..).symm)
  have h1 : a.1.2 = 0 := (h a ha).1
  simp only [TwistedIrreducibleInvariant, h1, Pi.mul_apply, (h a ha).2.val weil x hg, nrm_val, Function.comp, mul_zpow]
  simp [sg, locOf]
lemma sat_ne {φ : Par x} (h : Unr φ) : ∀ α ∈ sat φ, α ≠ 0 := by
  simp only [sat, Multiset.mem_map]
  rintro _ ⟨a, ha, rfl⟩
  refine mul_ne_zero (fun e => ?_) fun e => (q_pos x).ne' (by
    exact Complex.ofReal_eq_zero.1 ((Complex.cpow_eq_zero_iff _ _).1 e).1)
  have := (h a ha).2.norm weil x
  rw [show a.1.1.1 (Phi x.k x.P) = 0 from e] at this; simp at this
lemma exists_unramified_with_eigenvalue (x : Pt) (α : ℂ) : ∃ a : IrrF x × ℝ, α ≠ 0 → (locOf x).unr a.1 ∧
    (locOf x).ev a.1 * (((locOf x).q : ℝ) : ℂ) ^ (-(a.2 : ℂ)) = α := by
  let z : ℂ := -Complex.log α / Complex.log x.q
  refine ⟨((⟨_, isIrr_tw weil (trivialIrreducibleWeilCharacter x.k x.P) (z := z.im * Complex.I) (by simp)⟩, 0), z.re), fun h =>
    ⟨⟨rfl, fun g hg => ?_⟩, ?_⟩⟩
  · simp [trivialIrreducibleWeilCharacter_apply ((weil.le x).1 hg), nrm_I weil x _ hg]
  · have l0 : Complex.log x.q ≠ 0 := by
      rw [← Complex.natCast_log]
      exact_mod_cast (Real.log_pos (by exact_mod_cast (weil.phi x).2.2.1)).ne'
    show ((trivialIrreducibleWeilCharacter x.k x.P).1 (Phi x.k x.P) * nrm x.k x.P _ _) * ((x.q : ℝ) : ℂ) ^ _ = _
    rw [trivialIrreducibleWeilCharacter_apply (weil.phi x).1, P.nrm_Phi, one_mul, Complex.ofReal_natCast, ← Complex.cpow_add _ _ (q_ne weil x),
      ← neg_add, add_comm, Complex.re_add_im, Complex.cpow_def_of_ne_zero (q_ne weil x)]
    rw [show Complex.log x.q * -z = Complex.log α by simp only [z]; field_simp, Complex.exp_log h]
lemma unr_ext {φ φ' : Par x} (h : Unr φ) (h' : Unr φ') (e : sat φ = sat φ') : φ = φ' :=
  Z_ext fun t g hg => by rw [Z_unr h t hg, Z_unr h' t hg, e]
lemma unr_of_Z {φ : Par x} {M : Multiset ℂ} (h0 : ∀ α ∈ M, α ≠ 0)
    (h : ∀ t, ∀ g ∈ x.W, Z x φ t g = (M.map (· ^ (-deg x.k x.P g))).sum) : Unr φ ∧ sat φ = M := by
  choose f hf using exists_unramified_with_eigenvalue x
  have u : Unr (l := locOf x) (M.map f) := fun a ha => by
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 ha
    exact (hf α (h0 α hα)).1
  have e : sat (l := locOf x) (M.map f) = M := by
    rw [sat, Multiset.map_map]
    exact (Multiset.map_congr rfl fun α hα => (hf α (h0 α hα)).2).trans (Multiset.map_id' M)
  obtain rfl : φ = M.map f := Z_ext fun t g hg => by rw [h t g hg, Z_unr u t hg, e]
  exact ⟨u, e⟩
lemma sat_card {φ : Par x} (h : Unr φ) : (sat φ).card = parameterDim φ := by
  have := (Z_dim weil x φ).trans (Z_unr h 1 (one_mem _))
  rw [deg_one weil] at this
  simp only [neg_zero, zpow_zero, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this.symm
lemma unr_op {φ : Par x} {ψ : Par y} (h : Unr φ) (F : ℂ → ℂ) (F0 : ∀ α, α ≠ 0 → F α ≠ 0)
    (e : ∀ t, ∀ g ∈ y.W, Z y ψ t g = ((sat φ).map fun α => F α ^ (-deg y.k y.P g)).sum) :
    Unr ψ ∧ sat ψ = (sat φ).map F :=
  unr_of_Z (fun β hβ => by
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hβ
    exact F0 α (sat_ne h α hα)) fun t g hg => by rw [e t g hg, Multiset.map_map]; rfl
lemma sat_shift (c : ℝ) (φ : Par x) : sat (shift c φ) = (sat φ).map (· * (x.q : ℂ) ^ (-(c : ℂ))) := by
  simp only [sat, SymmetricPowerDeduction.Loc.shift, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp, locOf, Complex.ofReal_natCast, Complex.ofReal_add, neg_add, mul_assoc]
  rw [Complex.cpow_add _ _ (q_ne weil x)]
lemma unr_shift (c : ℝ) {φ : Par x} : Unr (shift c φ) ↔ Unr φ := by
  simp only [Unr, SymmetricPowerDeduction.Loc.shift, Multiset.mem_map]
  exact ⟨fun h a ha => h (a.1, a.2 + c) ⟨a, ha, rfl⟩, by rintro h _ ⟨a, ha, rfl⟩; exact h a ha⟩
lemma unr_dual {φ : Par x} (h : Unr φ) : Unr (dualP φ) ∧ sat (dualP φ) = (sat φ).map (·⁻¹) :=
  unr_op h _ (fun _ => inv_ne_zero) fun t g hg => by
    rw [Z_dual weil, Z_unr h t (inv_mem hg), weil_deg_inv₂ weil x hg]; simp
lemma unramified_tensor_char {φ : Par x} (h : Unr φ) {θ} (hθ : IsCh x.k x.P 1 θ) {c : ℂ} (c0 : c ≠ 0)
    (e : ∀ g ∈ x.W, θ g = c ^ (-deg x.k x.P g)) :
    Unr (tenP φ (parameterOfCharacter x θ)) ∧ sat (tenP φ (parameterOfCharacter x θ)) = (sat φ).map (· * c) :=
  unr_op h _ (fun _ a => mul_ne_zero a c0) fun t g hg => by
    rw [z_tenP weil, invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 hθ), Z_unr h t hg, e g hg, ← Multiset.sum_map_mul_right]
    simp only [mul_zpow]
lemma isB_nrm (z : ℂ) : IsSmoothCharacterBounded False x.k x.P 1 (nrm x.k x.P z * WeilDeligneTheory.triv x.W) := by
  have := (IsUnramifiedIrreducible.isB (a := trivialIrreducibleWeilCharacter x.k x.P) fun g hg => trivialIrreducibleWeilCharacter_apply ((weil.le x).1 hg))
  have := (isWeilCharacter_iff.1 this.isWeilCharacter₂).tw weil (z := z) False.elim
  rwa [mul_comm] at this
lemma tensor_normCharacter_eq_shift (φ : Par x) (c : ℝ) : tenP φ (parameterOfCharacter x (nrm x.k x.P c * WeilDeligneTheory.triv x.W)) = shift c φ :=
  Z_ext fun t g hg => by
    rw [z_tenP weil, invariant_parameterOfCharacter weil x (isB_nrm _), Z_shift, Pi.mul_apply, show WeilDeligneTheory.triv x.W g = 1 from trivialIrreducibleWeilCharacter_apply hg,
      mul_one]
section
variable (e : y.P = s • x.P) (h : Tr s x.k y.k)
include e h
lemma trW {g} : g ∈ y.W ↔ s⁻¹ * g * s ∈ x.W := by
  have := x.fd; have := x.max; rw [Pt.W, e]; exact h.WW
lemma trI {g} : g ∈ LocalInertiaGroup y.k y.P ↔ s⁻¹ * g * s ∈ LocalInertiaGroup x.k x.P := by rw [e]; exact h.mem_inertia_smul_iff₂
lemma trd (g) : deg y.k y.P g = deg x.k x.P (s⁻¹ * g * s) := by rw [e]; exact h.deg
lemma residue_card_eq : y.q = x.q := by rw [Pt.q, e]; exact h.qq _
def trA (a : BoundedIrreducibleWeilCharacter x.k x.P) : BoundedIrreducibleWeilCharacter y.k y.P := ⟨_, isIrr_restrictConjCharacter (fun _ => trW e h) (fun _ => (trI e h).1) a⟩
lemma restrictParam_eq_transport (φ : Par x) : resP x y s φ = φ.map fun a => ((trA e h a.1.1, a.1.2), a.2) := by
  rw [← Multiset.bind_singleton]
  refine Multiset.bind_congr fun a _ => ?_
  rw [restrictIndecomposable, boundedConstituents_eq_of_sum_eq weil (M := {trA e h a.1.1}) (by simp [trA])]; rfl
lemma unramified_transport {a} (u : IsUnramifiedIrreducible a) : IsUnramifiedIrreducible (trA e h a) := fun g hg =>
  (restrictConjCharacter_of_mem ((weil.le y).1 hg)).trans (u _ ((trI e h).1 hg))
lemma Z_tr (φ : Par x) (t) {g} (hg : g ∈ y.W) : Z y (resP x y s φ) t g = Z x φ t (s⁻¹ * g * s) := by
  rw [restrictParam_eq_transport e h, Z_apply, Z_apply, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp, TwistedIrreducibleInvariant, Pi.mul_apply, trA, restrictConjCharacter_of_mem hg, nrm_val, trd e h, residue_card_eq e h]
lemma unr_tr {φ : Par x} (u : Unr φ) : Unr (resP x y s φ) ∧ sat (resP x y s φ) = sat φ := by
  simpa using unr_op (ψ := resP x y s φ) u id (fun _ a => a) fun t g hg => by
    rw [Z_tr e h _ _ hg, Z_unr u t ((trW e h).1 hg), trd e h]; rfl
end
lemma unr_res (le : x.IsLocalExtension y) {φ : Par x} (u : Unr φ) : Unr (resP x y 1 φ) ∧
    sat (resP x y 1 φ) = (sat φ).map (· ^ relativeResidueDegree₂ x.k y.k x.P) := by
  obtain ⟨a, f, -, b, c, -⟩ := weil.sub x y le
  have := x.fd; have := x.max
  rw [relativeResidueDegree_eq_of_pow (f := f) (by rw [← b, le.2])]
  refine unr_op u _ (fun _ => pow_ne_zero _) fun t g hg => ?_
  have hg' : g ∈ x.W := (a ▸ hg).1
  refine (Z_res weil (x := x) (y := y) (s := 1) ⟨le.1, one_mem _, by simp [le.2]⟩ φ t g).trans ?_
  rw [restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, Z_unr u t hg', c g hg]
  simp only [← zpow_natCast, ← _root_.zpow_mul, mul_neg]
theorem satRes' : T.SatRes :=
  ⟨fun _ _ _ le u => unr_res le u, fun _ _ _ _ e h u => ⟨(unr_tr e h u).2, residue_card_eq e h⟩, fun _ _ _ => unr_ext⟩
lemma N_iff (V : WeilDeligneRep₂ x.k x.P ℂ n) : V.N = 0 ↔ ∀ a ∈ V.par, a.1.2 = 0 := by
  refine ⟨fun h a ha => ?_, fun h => ?_⟩
  · rw [P.par_N0 V h, parameterOfCharacter] at ha
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha; rfl
  · have e : V.par = (P.ofRep V.ρ V.smooth).par := by
      rw [P.par_N0 (P.ofRep V.ρ V.smooth) rfl]
      refine Z_ext fun t g _ => ?_
      refine Eq.trans ?_ ((congrFun (P.character_par V) g).trans
        (invariant_parameterOfCharacter weil x (b := False) ⟨V.ρ, V.smooth, False.elim, rfl⟩ t g).symm)
      rw [parameterCharacter_eq_invariant weil, Z_apply, Z_apply]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha => by simp [TwistedIrreducibleInvariant, h a ha, sg])
    obtain ⟨V', h1⟩ := P.exists_isFrobeniusSemisimplification V
    obtain ⟨V'', h2⟩ := P.exists_isFrobeniusSemisimplification (P.ofRep V.ρ V.smooth)
    obtain ⟨X, a, -⟩ := P.iso_of_prim (P.isFrobeniusSemisimplification_spec h1).1 (P.isFrobeniusSemisimplification_spec h2).1 fun j => by
      rw [(P.isFrobeniusSemisimplification_spec h1).2, (P.isFrobeniusSemisimplification_spec h2).2, P.prim_of_par e]
    rw [h1.1, h2.1] at a
    exact (Units.mul_right_eq_zero X).1 (a.trans (zero_mul _))
lemma conj_I {E : Type} [Field E] [CharZero E] {ρ ρ' : x.W →* Mat n E} (h : Smooth ρ) (h' : Smooth ρ')
    (e : ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → (ρ g).trace = (ρ' g).trace) :
    ∃ X : GL (Fin n) E, ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → X.val * ρ g = ρ' g * X.val := by
  have le := (weil.le x).1
  have ss : ∀ {ρ : x.W →* Mat n E}, Smooth ρ → IsSemisimpleMatrixRep (ρ.comp (Subgroup.inclusion le)) := by
    rintro ρ ⟨N, a, b⟩ U hU
    let R : Rep n E := fun g => if h : g ∈ x.W then ρ.toHomUnits ⟨g, h⟩ else 1
    have hR : ∀ g (h : g ∈ x.W), (R g).val = ρ ⟨g, h⟩ := fun g h => by simp [R, h]
    have := finiteIndex_gal_of_finiteDimensional N
    obtain ⟨W, w, c⟩ := completelyReducible_of_finiteIndex (S := LocalInertiaGroup x.k x.P) (N := LocalInertiaGroup x.k x.P ⊓ Gal N) (R := R)
      (fun a ha b hb => Units.ext (by
        rw [Units.val_mul, hR a (le ha), hR b (le hb), hR _ (le (mul_mem ha hb)), ← map_mul]; rfl))
      inf_le_left (by rw [Subgroup.inf_subgroupOf_left]; infer_instance)
      (fun U _ => U.exists_isCompl.imp fun W c => ⟨fun g hg v hv => by
        rw [hR g (le hg.1), b _ hg.1 hg.2, one_mulVec]; exact hv, c⟩) U
      fun g hg => by rw [hR g (le hg)]; exact hU ⟨g, hg⟩
    exact ⟨W, fun g => by have := w g g.2; rwa [hR g (le g.2)] at this, c⟩
  obtain ⟨X, hX⟩ := brauer_nesbitt_semisimple₂ (ss h) (ss h') (funext fun g => e _ g.2)
  exact ⟨X, fun g hg => hX ⟨g, hg⟩⟩
lemma rho_eq {E : Type} [Field E] (ρ : x.W →* Mat n E) (h : ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → ρ g = 1)
    (g : x.W) : ρ g = (ρ.toHomUnits ⟨_, (weil.phi x).1⟩ ^ (-deg x.k x.P g)).val := by
  let F : x.W := ⟨_, (weil.phi x).1⟩
  have := h (F ^ deg x.k x.P g * g) ((weil.ker x _ (F ^ deg x.k x.P g * g).2).1.1 (by
    rw [Subgroup.coe_mul, Subgroup.coe_zpow, weil.mul x _ (zpow_mem F.2 _) _ g.2, weil_deg_zpow₃ weil x F.2,
      (weil.phi x).2.1]; simp))
  have h2 : ρ.toHomUnits F ^ deg x.k x.P g * ρ.toHomUnits g = 1 := by
    rw [← map_zpow, ← map_mul]; exact Units.ext this
  rw [_root_.zpow_neg, ← eq_inv_of_mul_eq_one_right h2]; rfl
lemma tr_zpow {u : GL (Fin n) ℂ} {M} (h : u.val.charpoly = pol M) (j : ℤ) :
    (u ^ j).val.trace = (M.map (· ^ j)).sum := by
  have t : ∀ {A : Mat n ℂ} {M}, A.charpoly = pol M → A.trace = M.sum := fun h => by
    rw [trace_eq_sum_roots_charpoly, h, pol, Polynomial.roots_multiset_prod_X_sub_C]
  obtain ⟨m, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa using t (charpoly_pow₂ h m)
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    simpa using t (charpoly_pow₂ (charpoly_inv₂ h u.mul_inv) m)
lemma unr_of (V : WeilDeligneRep₂ x.k x.P ℂ n) (h0 : V.N = 0) (h : ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → V.ρ g = 1) :
    Unr (l := locOf x) V.par ∧ (V.ρ ⟨_, (weil.phi x).1⟩).charpoly = pol (sat (l := locOf x) V.par) := by
  let u := V.ρ.toHomUnits ⟨_, (weil.phi x).1⟩
  have e : u.val.charpoly = pol u.val.charpoly.roots :=
    ((IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _))
  have := unr_of_Z (φ := V.par) (M := u.val.charpoly.roots) (fun α hα e0 => by
      have := (isUnit_iff_isUnit_det _).1 u.isUnit
      rw [det_eq_prod_roots_charpoly, Multiset.prod_eq_zero (e0 ▸ hα)] at this
      exact not_isUnit_zero this) fun t g hg => by
    rw [P.par_N0 V h0, invariant_parameterOfCharacter weil x (b := False) ⟨V.ρ, V.smooth, False.elim, rfl⟩, ch, subgroupExtendByZero_of_mem₂ _ hg,
      rho_eq V.ρ h, tr_zpow e]
  exact ⟨this.1, this.2 ▸ e⟩
lemma of_unr (V : WeilDeligneRep₂ x.k x.P ℂ n) (h : Unr (l := locOf x) V.par) :
    V.N = 0 ∧ ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → V.ρ g = 1 := by
  refine ⟨(N_iff V).2 fun a ha => (h a ha).1, fun g hg => ?_⟩
  obtain ⟨X, hX⟩ := conj_I (x := x) (n := n) (E := ℂ) (ρ' := 1) V.smooth ⟨⊥, inferInstance, fun _ _ _ => rfl⟩ fun g hg => by
    have := congrFun (P.character_par V) g
    rw [parameterCharacter_eq_invariant weil, Z_unr h _ g.2, (mem_localInertiaGroup_iff_deg_eq_zero weil g.2).1 hg, ch, subgroupExtendByZero_coe] at this
    simp [← this, sat_card h, P.par_dim]
  exact (Units.mul_right_inj X).1 (by simpa using hX g hg)
end AutomorphicRepresentationsGL.GaloisRepresentationBasics
namespace AutomorphicRepresentationsGL
theorem satRes : WeilGroupTheorems → T.SatRes := fun _ => GaloisRepresentationBasics.satRes'
end AutomorphicRepresentationsGL
end
end
section
open NumberField Matrix IsNilpotent
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Wf
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL.GaloisRepresentationBasics
variable {n l : ℕ} [Fact l.Prime] {x y : Pt} {E : Type} [Field E] [CharZero E]
lemma wd_spec {r : Rep n (Ql l)} (h : (l : Zb) ∉ x.P) (hr : IsRepQ x.D r) :
    IsAttachedWeilDeligne x.k x.P (fun g => (r g).val) (wd x.k x.P fun g => (r g).val) :=
  Classical.epsilon_spec (groth l n x _ h (fun a ha b hb => by simp [hr.1 a ha b hb])
    (by simp [hom_one hr.1]) hr.2).1
lemma isRep_genericFibre_of_isRep {H : Subgroup G} {ρ : Rep n (Ol l)} (h : IsRep H ρ) : IsRepQ H (gen ρ) :=
  ⟨fun a ha b hb => Units.ext (gen_hom h.1 a ha b hb), h.2⟩
omit [CharZero E] in
lemma map_eq {E' : Type} [Field E'] (ι : E →+* E') {A B : Mat n E} (h : A.map ι = B.map ι) : A = B :=
  Matrix.map_injective ι.injective h
omit [CharZero E] in
lemma mapN {E' : Type} [Field E'] (ι : E →+* E') (V : WeilDeligneRep₂ x.k x.P E n) (j : ℕ) :
    (V.map ι).N ^ j = 0 ↔ V.N ^ j = 0 := by
  have : (V.map ι).N ^ j = (V.N ^ j).map ι := (map_pow ι.mapMatrix V.N j).symm
  rw [this]
  exact ⟨fun h => map_eq ι (h.trans (Matrix.map_zero _ (map_zero _)).symm), fun h => by simp [h]⟩
omit [CharZero E] in
lemma mapN1 {E' : Type} [Field E'] (ι : E →+* E') (V : WeilDeligneRep₂ x.k x.P E n) : (V.map ι).N = 0 ↔ V.N = 0 := by
  simpa using mapN ι V 1
omit [CharZero E] in
lemma map1 {E' : Type} [Field E'] (ι : E →+* E') (V : WeilDeligneRep₂ x.k x.P E n) (g) :
    (V.map ι).ρ g = 1 ↔ V.ρ g = 1 :=
  ⟨fun h => map_eq ι (h.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm),
    fun h => (congrArg ι.mapMatrix h).trans (map_one _)⟩
lemma eq_N0 {r : G → Mat n E} {V : WeilDeligneRep₂ x.k x.P E n} (a : AlgebraicWeilDeligne r V) (h : V.N = 0) (w : x.W) :
    r w = V.ρ w := by
  obtain ⟨c, hc⟩ := a.w w
  simpa [h] using hc
lemma N0_of {r : G → Mat n E} {V : WeilDeligneRep₂ x.k x.P E n} (a : AlgebraicWeilDeligne r V) {t : ℕ} (t0 : t ≠ 0)
    (h : ∀ σ ∈ LocalInertiaGroup x.k x.P, r σ ^ t = 1) : V.N = 0 := by
  obtain ⟨s, N, t1, t2, t3⟩ := a.t
  obtain ⟨σ, u, v, z⟩ := t3 N t1
  have e := unip_fin (t2 σ u v ▸ isNilpotent_exp_sub_one (V.nil.smul _)) t0 (h σ u)
  rw [t2 σ u v] at e
  exact (smul_eq_zero_iff_right z).1 (exp_inj (V.nil.smul _) .zero (e.trans exp_zero.symm))
lemma wd_frob (ι : Ql l ≃+* ℂ) {r : Rep n (Ql l)} (h : (l : Zb) ∉ x.P) (hr : IsRepQ x.D r)
    (u : Unr (wdPar x ι fun g => (r g).val)) : Unram x.k x.P r ∧ ∀ φ, IsFrob x.k x.P φ →
    (r φ⁻¹).val.charpoly.map ι.toRingHom = polyOf (sat (wdPar x ι fun g => (r g).val)) := by
  have a := (wd_spec h hr).awd
  have u1 := (mapN1 _ _).1 (of_unr _ u).1
  have u2 := fun g hg => (map1 _ _ g).1 ((of_unr _ u).2 g hg)
  refine ⟨fun g hg => Units.ext ((eq_N0 a u1 ⟨g, (weil.le x).1 hg⟩).trans (u2 _ hg)), fun φ hφ => ?_⟩
  have m : φ⁻¹ ∈ x.W := inv_mem (mem_weilGroup_of_isFrob hφ)
  have e := (unr_of _ (of_unr _ u).1 (of_unr _ u).2).2
  rw [eq_N0 a u1 ⟨_, m⟩, rho_eq _ u2, ← charpoly_map]
  rw [show deg x.k x.P ((⟨_, m⟩ : x.W) : G) = -1 by
    have := x.fd; have := x.max
    rw [deg_inv (mem_weilGroup_of_isFrob hφ), deg_frob hφ], neg_neg, zpow_one]
  exact e
lemma unr_iff (ι : Ql l ≃+* ℂ) {r : Rep n (Ql l)} (h : (l : Zb) ∉ x.P) (hr : IsRepQ x.D r) :
    Unr (wdPar x ι fun g => (r g).val) ↔ Unram x.k x.P r := by
  refine ⟨fun u => (wd_frob ι h hr u).1, fun u => ?_⟩
  have a := (wd_spec h hr).awd
  have N0 := N0_of a one_ne_zero fun σ hσ => by simp [u σ hσ]
  exact (unr_of _ ((mapN1 _ _).2 N0) fun g hg => (map1 _ _ g).2 (by simp [← eq_N0 a N0 g, u g hg])).1
lemma isSpecial_iff_unramified_regular_monodromy [IsAlgClosed E] (hn : 0 < n) (V : WeilDeligneRep₂ x.k x.P E n) : (∃ V', V.IsFrobeniusSemisimplification V' ∧ V'.IsSpecialUnramifiedTwist) ↔
    (∀ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → V.ρ σ = 1) ∧ V.N ^ (n - 1) ≠ 0 := by
  refine ⟨?_, fun h => ⟨V, P.isFrobeniusSemisimplification_and_isSp_of_pow_ne_zero hn V h.1 h.2⟩⟩
  rintro ⟨V', ⟨h1, F, u, -, -, -, -, h5⟩, α, X, h2, h3⟩
  refine ⟨fun σ hσ => ?_, fun h => ?_⟩
  · have d := (mem_localInertiaGroup_iff_deg_eq_zero weil σ.2).1 hσ
    have := h3 σ
    rw [h5, d, conj_eq] at this
    exact (Units.mul_right_inj X).1 (by simpa using this)
  · have : (X.val * V'.N * X⁻¹.val) ^ (n - 1) = 0 := by rw [Units.conj_pow, h1, h]; simp
    have := congrFun (congrFun (h2 ▸ this) ⟨0, hn⟩) ⟨n - 1, by omega⟩
    rw [jordanBlock_pow_apply] at this; simp at this
lemma isSpecial_iff_isUnramifiedSpecialParam (ι : Ql l ≃+* ℂ) (V : WeilDeligneRep₂ x.k x.P (Ql l) n) (hn : 0 < n) :
    (∃ V', V.IsFrobeniusSemisimplification V' ∧ V'.IsSpecialUnramifiedTwist) ↔ T.IsUnramifiedSpecialParam x n (V.map ι.toRingHom).par := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine Iff.trans ?_ (P.isSp_iff_par_eq_singleton _)
  rw [isSpecial_iff_unramified_regular_monodromy hn, isSpecial_iff_unramified_regular_monodromy hn]
  simp only [map1, ne_eq, mapN]
omit [CharZero E] in
lemma iso_par (ι : E →+* ℂ) {V V' : WeilDeligneRep₂ x.k x.P E n} (h : V.Iso V') : (V.map ι).par = (V'.map ι).par := by
  obtain ⟨X, a, b⟩ := h
  exact P.par_ext (P.prim_iso ⟨Units.map ι.mapMatrix.toMonoidHom X,
    by simpa [WeilDeligneRep₂.map] using congrArg ι.mapMatrix a,
    fun w => by simpa [WeilDeligneRep₂.map] using congrArg ι.mapMatrix (b w)⟩)
lemma wd_par (ι : Ql l ≃+* ℂ) {r : G → Mat n (Ql l)} (h : (l : Zb) ∉ x.P) {V} (hV : IsAttachedWeilDeligne x.k x.P r V) :
    wdPar x ι r = (V.map ι.toRingHom).par :=
  haveI := x.fd; haveI := x.max
  iso_par _ (iso_of_isAttachedWeilDeligne h (Classical.epsilon_spec ⟨V, hV⟩) hV)
lemma special_iff_isUnramifiedSpecialParam (ι : Ql l ≃+* ℂ) (ρ : Rep n (Ol l)) (hn : 0 < n) (h : (l : Zb) ∉ x.P) (hr : IsRep x.D ρ) :
    WeilDeligneTheory.sp l x.k x.P ρ ↔ T.IsUnramifiedSpecialParam x n (wdPar x ι fun g => (gen ρ g).val) :=
  ⟨fun ⟨_, _, _, V, V', a, b⟩ => wd_par ι h a ▸ (isSpecial_iff_isUnramifiedSpecialParam ι V hn).1 ⟨V', b⟩, fun e =>
    let ⟨V', b⟩ := (isSpecial_iff_isUnramifiedSpecialParam ι _ hn).2 e; ⟨x.fd, x.max, hr, _, V', wd_spec h (isRep_genericFibre_of_isRep hr), b⟩⟩
def cj (X : GL (Fin n) E) (V : WeilDeligneRep₂ x.k x.P E n) : WeilDeligneRep₂ x.k x.P E n where
  ρ := { toFun g := X.val * V.ρ g * X⁻¹.val, map_one' := by simp, map_mul' := fun a b => by simp [mul_assoc] }
  N := X.val * V.N * X⁻¹.val
  smooth := V.smooth.imp fun N b => ⟨b.1, fun g u v => by simp [b.2 g u v]⟩
  nil := V.nil.imp fun j hj => by rw [Units.conj_pow, hj]; simp
  rel w := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc (V.ρ w), V.rel]; simp [mul_assoc]
omit [CharZero E] in
lemma weilDeligne_iso_conj (X : GL (Fin n) E) (V : WeilDeligneRep₂ x.k x.P E n) : V.Iso (cj X V) :=
  ⟨X, by simp [cj], fun w => by simp [cj]⟩
lemma iso (ι : Ql l ≃+* ℂ) (r r' : Rep n (Ql l)) (h : (l : Zb) ∉ x.P) (hr : IsRepQ x.D r)
    (e : Iso x.D r r') : (wdPar x ι fun g => (r g).val) = wdPar x ι fun g => (r' g).val := by
  obtain ⟨X, e⟩ := e
  obtain ⟨F, t, a, b, c⟩ := wd_spec h hr
  refine (iso_par _ (weilDeligne_iso_conj X _)).trans (wd_par ι h ⟨F, t, a, b, fun j σ u w v => ?_⟩).symm
  have := c j σ u w v
  dsimp only at this ⊢
  generalize (wd x.k x.P fun g => (r g).val) = V at this
  have k := exp_semi (g := X.val) (M' := t σ • (cj X V).N) (by simp [cj]) (V.nil.smul (t σ))
    ((cj X V).nil.smul _)
  rw [e _ ((weil.le x).2 w.2), Units.val_mul, Units.val_mul, this]
  show _ = X.val * V.ρ w * X⁻¹.val * _
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← Units.mul_inv_cancel_right (exp (t σ • (cj X V).N)) X,
    ← k, mul_assoc, Units.inv_mul_cancel_left]
end AutomorphicRepresentationsGL.Wf
end
end
section
open NumberField Matrix IsNilpotent
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Wf
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL.GaloisRepresentationBasics
variable {n l : ℕ} [Fact l.Prime] {x y : Pt} {s : G}
lemma mII {g : x.W} (h : (g : G) ∈ Ine x.P) : (g : G) ∈ LocalInertiaGroup x.k x.P := ⟨h, ((weil.le x).2 g.2).2⟩
lemma Z_N0 (V : WeilDeligneRep₂ x.k x.P ℂ n) (h : V.N = 0) (t) {g} (hg : g ∈ x.W) :
    Z x V.par t g = (V.ρ ⟨g, hg⟩).trace := by
  rw [P.par_N0 V h, invariant_parameterOfCharacter weil x (b := False) ⟨V.ρ, V.smooth, False.elim, rfl⟩, ch, subgroupExtendByZero_of_mem₂ _ hg]
lemma inertialType_iff {φ : Par x} {q θ} : HasInertialTypeFrobeniusOrbit x n φ q θ ↔ ∃ ρ : x.W →* Mat n ℂ, Smooth ρ ∧
    (∀ t g hg, Z x φ t g = (ρ ⟨g, hg⟩).trace) ∧
    ∀ g : x.W, (g : G) ∈ Ine x.P → ρ g = diagonal fun j : Fin n => ((θ g ^ q ^ j.val : ℂˣ) : ℂ) :=
  ⟨fun ⟨V, a, b, c⟩ => ⟨V.ρ, V.smooth, fun t _ hg => a ▸ Z_N0 V b t hg, c⟩, fun ⟨ρ, a, b, c⟩ =>
    ⟨P.ofRep ρ a, Z_ext fun t g hg => (Z_N0 _ rfl t hg).trans (b t g hg).symm, rfl, c⟩⟩
lemma type_of_param_eq_shift (V : WeilDeligneRep₂ x.k x.P ℂ n) {φ : Par x} {c q θ} (h : V.par = shift (l := locOf x) c φ) :
    HasInertialTypeFrobeniusOrbit x n φ q θ ↔ V.N = 0 ∧ ∃ X : GL (Fin n) ℂ, ∀ g : x.W, (g : G) ∈ Ine x.P →
      X.val * V.ρ g * X⁻¹.val = diagonal fun j : Fin n => ((θ g ^ q ^ j.val : ℂˣ) : ℂ) := by
  constructor
  · rintro ⟨U, a, b, d⟩
    have N0 : V.N = 0 := (N_iff V).2 fun z hz => by
      rw [h, ← a] at hz
      obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
      exact (N_iff U).1 b z' hz'
    obtain ⟨X, hX⟩ := conj_I V.smooth U.smooth fun g hg => by
      rw [← Z_N0 V N0 1 g.2, ← Z_N0 U b 1 g.2, h, Z_shift, a, nrm_I weil x _ hg, mul_one]
    exact ⟨N0, X, fun g hg => (conj_eq.2 (hX g (mII hg))).trans (d g hg)⟩
  · rintro ⟨N0, X, d⟩
    refine inertialType_iff.2 ⟨_, (cj X V).smooth.tw weil (-c), fun t g hg => ?_, fun g hg => ?_⟩
    · have := Z_N0 V N0 t hg
      rw [h, Z_shift] at this
      have e : nrm x.k x.P c g * nrm x.k x.P (-c) g = 1 := by
        rw [← Pi.mul_apply, ← nrm_add weil]; simp
      rw [twistRep_apply₅, trace_smul, show (cj X V).ρ ⟨g, hg⟩ = X.val * V.ρ ⟨g, hg⟩ * X⁻¹.val from rfl,
        trace_mul_cycle, Units.inv_mul, one_mul, ← this]
      show _ = nrm x.k x.P (-c) g * _
      linear_combination (-Z x φ t g) * e
    · rw [twistRep_apply₅, ← d g hg]
      show nrm x.k x.P (-c) g • _ = _
      rw [nrm_I weil x _ (mII hg), one_smul]; rfl
lemma typ (ι : Ql l ≃+* ℂ) (V : WeilDeligneRep₂ x.k x.P (Ql l) n) {φ : Par x} {c q θ}
    (h : (V.map ι.toRingHom).par = shift (l := locOf x) c φ) :
    HasInertialTypeFrobeniusOrbit x n φ q θ ↔ V.N = 0 ∧ ∃ X : GL (Fin n) (Ql l), ∀ g : x.W, (g : G) ∈ Ine x.P →
      X.val * V.ρ g * X⁻¹.val = diagonal fun j : Fin n => ((pull ι θ g ^ q ^ j.val : (Ql l)ˣ) : Ql l) := by
  rw [type_of_param_eq_shift _ h, mapN1]
  refine and_congr_right fun _ => ⟨fun ⟨X, d⟩ => ⟨Units.map ι.symm.toRingHom.mapMatrix.toMonoidHom X,
    fun g hg => ?_⟩, fun ⟨X, d⟩ => ⟨Units.map ι.toRingHom.mapMatrix.toMonoidHom X, fun g hg => ?_⟩⟩
  · have := congrArg ι.symm.toRingHom.mapMatrix (d g hg)
    rw [map_mul, map_mul] at this
    refine Eq.trans ?_ (this.trans ?_)
    · congr 2; ext i j; simp [WeilDeligneRep₂.map]
    · rw [RingHom.mapMatrix_apply, diagonal_map (map_zero _)]; simp [pull]
  · have := congrArg ι.toRingHom.mapMatrix (d g hg)
    rw [map_mul, map_mul] at this
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · rw [RingHom.mapMatrix_apply, diagonal_map (map_zero _)]; simp [pull]
lemma typNe (ι : Ql l ≃+* ℂ) (ρ : Rep n (Ol l)) {φ : Par x} {c q} {θ : G → ℂˣ} {t : ℕ} (t0 : 0 < t)
    (ht : ∀ g, θ g ^ t = 1) (h : (l : Zb) ∉ x.P) (hr : IsRep x.D ρ)
    (e : (wdPar x ι fun g => (gen ρ g).val) = shift (l := locOf x) c φ) :
    HasInertialTypeFrobeniusOrbit x n φ q θ ↔ TypeAt x.k x.P ρ q (pull ι θ) := by
  have a := (wd_spec h (isRep_genericFibre_of_isRep hr)).awd
  rw [typ ι _ e]
  constructor
  · rintro ⟨N0, X, d⟩
    refine ⟨X, fun g hg => ?_⟩
    have := d ⟨g, (weil.le x).1 hg⟩ hg.1
    rw [← eq_N0 a N0] at this
    exact this
  · rintro ⟨X, d⟩
    have N0 := N0_of a t0.ne' fun σ hσ => by
      have := congrArg (· ^ t) (d σ hσ)
      simp only [Units.val_mul, Units.conj_pow, diagonal_pow] at this
      have e : ((fun j : Fin n => ((pull ι θ σ ^ q ^ j.val : (Ql l)ˣ) : Ql l)) ^ t) = fun _ => 1 := by
        funext j
        rw [Pi.pow_apply, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, pull, ← map_pow, ht]
        simp
      rw [e, diagonal_one, conj_eq] at this
      exact (Units.mul_right_inj X).1 (by simpa using this)
    exact ⟨N0, X, fun g hg => by rw [← eq_N0 a N0]; exact d g (mII hg)⟩
lemma trans (φ : Par x) (e : y.P = s • x.P) (h : Tr s x.k y.k) :
    (Unr φ → Unr (resP x y s φ)) ∧ (∀ n, T.IsUnramifiedSpecialParam x n φ → T.IsUnramifiedSpecialParam y n (resP x y s φ)) ∧
    ((∀ a ∈ φ, a.1.2 = 0) → ∀ a ∈ resP x y s φ, a.1.2 = 0) ∧
    ∀ n q θ, HasInertialTypeFrobeniusOrbit x n φ q θ → HasInertialTypeFrobeniusOrbit y n (resP x y s φ) q fun g => θ (s⁻¹ * g * s) := by
  refine ⟨fun u => (unr_tr e h u).1, ?_, fun u a ha => ?_, fun n q θ u => ?_⟩
  · rintro n ⟨a, z, u, rfl⟩
    exact ⟨_, z, unramified_transport e h u, by rw [restrictParam_eq_transport e h]; rfl⟩
  · rw [restrictParam_eq_transport e h] at ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact u b hb
  · obtain ⟨ρ, a, b, c⟩ := inertialType_iff.1 u
    exact inertialType_iff.2 ⟨_, a.cj (fun _ => (trW e h).1) fun _ => (trI e h).1,
      fun t g hg => (Z_tr e h φ t hg).trans (b t _ _), fun g hg => c _ ((trI e h).1 (mII hg)).1⟩
lemma dual (φ : Par x) : (Unr φ → Unr (dualP φ)) ∧ (∀ n, T.IsUnramifiedSpecialParam x n φ → T.IsUnramifiedSpecialParam x n (dualP φ)) ∧
    ∀ n q θ, HasInertialTypeFrobeniusOrbit x n φ q θ → HasInertialTypeFrobeniusOrbit x n (dualP φ) q fun g => (θ g)⁻¹ := by
  refine ⟨fun u => (unr_dual u).1, ?_, fun n q θ u => ?_⟩
  · rintro n ⟨a, z, u, rfl⟩
    exact ⟨((locOf x).dual (a, n - 1)).1, -z, fun g hg => by rw [dual_val]; exact u _ (inv_mem hg), rfl⟩
  · obtain ⟨ρ, a, b, c⟩ := inertialType_iff.1 u
    refine inertialType_iff.2 ⟨_, a.dual, fun t g hg => ?_, fun g hg => ?_⟩
    · rw [Z_dual weil, b t _ (inv_mem hg)]; exact (trace_transpose _).symm
    · have : ρ g⁻¹ = diagonal fun j : Fin n => (((θ g)⁻¹ ^ q ^ j.val : ℂˣ) : ℂ) := by
        refine left_inv_eq_right_inv (a := ρ g) (by rw [← map_mul]; simp) ?_
        rw [c g hg, diagonal_mul_diagonal, ← diagonal_one]
        congr 1; funext j; rw [← Units.val_mul, ← mul_pow]; simp
      show (ρ g⁻¹)ᵀ = _
      rw [this, diagonal_transpose]
lemma aut (ι : Ql l ≃+* ℂ) (σ : ℂ ≃+* ℂ) (V : WeilDeligneRep₂ x.k x.P (Ql l) n) {φ φ' c q θ}
    (h : (V.map ι.toRingHom).par = shift (l := locOf x) c φ)
    (h' : (V.map (ι.trans σ).toRingHom).par = shift (l := locOf x) c φ') (u : HasInertialTypeFrobeniusOrbit x n φ q θ) :
    HasInertialTypeFrobeniusOrbit x n φ' q fun g => Units.map σ.toRingHom.toMonoidHom (θ g) := by
  have : pull (ι.trans σ) (fun g => Units.map σ.toRingHom.toMonoidHom (θ g)) = pull ι θ :=
    funext fun g => Units.ext (by simp [pull])
  rw [typ _ V h', this]; exact (typ ι V h).1 u
end AutomorphicRepresentationsGL.Wf
end
end
section
open NumberField Matrix IsNilpotent
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Wf
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL.GaloisRepresentationBasics
variable {n l : ℕ} [Fact l.Prime] {x : Pt}
lemma irr_bd (a : BoundedIrreducibleWeilCharacter x.k x.P) : ∃ C : ℝ, ∀ g, ‖a.1 g‖ ≤ C := by
  obtain ⟨m, ρ, -, -, ⟨C, h⟩, e⟩ := a.2
  refine ⟨∑ _i : Fin m, |C|, fun g => ?_⟩
  by_cases hg : g ∈ x.W
  · rw [e, ch, subgroupExtendByZero_of_mem₂ _ hg]
    exact norm_sum_le_of_le _ fun i _ => (h _ i i).trans (le_abs_self C)
  · rw [a.not_mem hg, norm_zero]; positivity
lemma norm_multiset_sum_le₂ (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ)) (z : ℝ) (h : ∀ a ∈ M, a.2 = z) : ∃ C : ℝ, ∀ g,
    ‖(M.map fun a => a.1.1 * nrm x.k x.P a.2).sum g‖ ≤ C * ‖nrm x.k x.P z g‖ := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a M ih =>
    obtain ⟨C, b⟩ := ih fun c hc => h c (Multiset.mem_cons_of_mem hc)
    obtain ⟨D, d⟩ := irr_bd a.1
    refine ⟨D + C, fun g => ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, add_mul, Pi.mul_apply,
      h a (Multiset.mem_cons_self ..)]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (d g) (norm_nonneg _))) (b g))
lemma prim_bd (V : WeilDeligneRep₂ x.k x.P ℂ n) {c : ℝ} (h : ∀ a ∈ V.par, a.2 = c) (j : ℕ) : ∃ C : ℝ, ∀ g,
    ‖V.prim j g‖ ≤ C * (x.q : ℝ) ^ (deg x.k x.P g * (c + j / 2)) := by
  by_cases hj : n ≤ j
  · exact ⟨0, by simp [P.prim_big V hj]⟩
  obtain ⟨m, b⟩ := P.isSmoothCharacterBounded_prim V j
  obtain ⟨C, d⟩ := norm_multiset_sum_le₂ (dec x.k x.P (V.prim j)) (c + j / 2) fun a ha => by
    have := h _ (Multiset.mem_sum.2 ⟨j, by simpa using hj, Multiset.mem_map_of_mem _ ha⟩)
    dsimp only at this; linarith
  rw [b.dec weil] at d
  exact ⟨C, fun g => by simpa only [norm_nrm weil, Complex.ofReal_re] using d g⟩
lemma algebraicWeilDeligne_monodromy_relation {E : Type} [Field E] [CharZero E] {r : G → Mat n E} {V : WeilDeligneRep₂ x.k x.P E n} (a : AlgebraicWeilDeligne r V)
    (w : x.W) : r w * V.N = (x.q : E) ^ deg x.k x.P w • (V.N * r w) := by
  obtain ⟨c, hc⟩ := a.w w
  rw [hc, mul_assoc, ← exp_semi (g := V.N) (by simp) (V.nil.smul c) (V.nil.smul c), ← mul_assoc, V.rel,
    smul_mul_assoc, mul_assoc]
lemma isPure_of_const_exponent {r : G → Mat n ℂ} {V : WeilDeligneRep₂ x.k x.P ℂ n} (a : AlgebraicWeilDeligne r V) (hr : IsHom x.D r) (r1 : r 1 = 1)
    {c : ℝ} (h : ∀ a ∈ V.par, a.2 = c) {F : x.W} (hF : deg x.k x.P F = -1) :
    ResidualImage.IsPure x.q (P.L (r F)) (P.L V.N) (-2 * c) := by
  have m := (weil.le x).2 F.2
  refine pure_of (B := P.L (r F⁻¹)) (weil.phi x).2.2.1 ?_ ?_ (P.N_pow V) fun j => ?_
  · rw [← P.L_mul, hom_inv hr r1 m]; exact mulVecLin_one
  · rw [← P.L_mul, algebraicWeilDeligne_monodromy_relation a, P.L_smul, P.L_mul, hF, _root_.zpow_neg_one]
  · obtain ⟨C, b⟩ := prim_bd V h j
    refine ⟨C, fun k => ⟨?_, ?_⟩⟩
    · rw [← P.L_pow, ← hom_pow hr r1 m, ← Subgroup.coe_pow, ← a.pr, ← Real.rpow_natCast,
        ← Real.rpow_mul (q_pos x).le]
      refine (b _).trans (le_of_eq ?_)
      rw [Subgroup.coe_pow, ← zpow_natCast, weil_deg_zpow₃ weil x F.2, hF]
      congr 2; push_cast; ring
    · rw [← P.L_pow, ← hom_pow hr r1 (inv_mem m), ← Subgroup.coe_inv, ← Subgroup.coe_pow, ← a.pr,
        ← Real.rpow_natCast, ← Real.rpow_mul (q_pos x).le]
      refine (b _).trans (le_of_eq ?_)
      rw [Subgroup.coe_pow, ← zpow_natCast, weil_deg_zpow₃ weil x F⁻¹.2, Subgroup.coe_inv,
        weil_deg_inv₂ weil x F.2, hF]
      congr 2; push_cast; ring
end AutomorphicRepresentationsGL.Wf
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL.GaloisRepresentationBasics AutomorphicRepresentationsGL.Wf
theorem weilDeligneFacts_holds : T.WeilDeligneFacts where
  wd _ _ _ _ _ := wd_spec
  unr _ _ _ _ ι _ := unr_iff ι
  frob _ _ _ _ ι _ h hr u := (wd_frob ι h hr u).2
  n0 _ _ _ _ ι V := ⟨(mapN1 _ V).symm.trans (N_iff _), fun a b =>
    (unr_of _ ((mapN1 _ V).2 a) fun g hg => (map1 _ V g).2 (b g hg)).1⟩
  sp _ _ _ _ := isSpecial_iff_isUnramifiedSpecialParam
  specialAwayFromL _ _ _ _ := special_iff_isUnramifiedSpecialParam
  typ _ _ _ _ ι V _ _ _ _ := typ ι V
  typNe _ _ _ _ ι ρ _ _ _ _ _ := typNe ι ρ
  trans _ _ _ := trans
  dual _ := dual
  aut _ _ _ _ ι σ V _ _ _ _ _ := aut ι σ V
  iso _ _ _ _ := iso
  pure l m _ x ι r c φ h hr hc hφ := by
    have := x.fd; have := x.max
    have a := (wd_spec h hr).awd
    obtain ⟨F, t, -, ⟨-, -, t0⟩, e⟩ := wd_spec h hr
    rw [wdPar] at hc
    generalize (wd x.k x.P fun g => (r g).val) = V at a e hc
    let f : x.W := ⟨φ⁻¹, inv_mem (mem_weilGroup_of_isFrob hφ)⟩
    have d : deg x.k x.P f = -1 := by
      show deg x.k x.P φ⁻¹ = _
      rw [deg_inv (mem_weilGroup_of_isFrob hφ), deg_frob hφ]
    refine ⟨V.N, t, -2 * c, V.nil, fun σ hσ => ?_, t0, ?_, ?_⟩
    · obtain ⟨N, n1, n2⟩ := V.smooth
      obtain ⟨k, k0, hk⟩ := exists_pow_Gal N σ
      exact ⟨V.ρ ⟨σ, localInertiaGroup_le_weilGroup hσ⟩, k, k0, by rw [← map_pow]; exact n2 _ (pow_mem hσ k) hk,
        V.comm hσ, e 0 σ hσ ⟨σ, localInertiaGroup_le_weilGroup hσ⟩ (by simp)⟩
    · have := algebraicWeilDeligne_monodromy_relation a f
      rw [d, _root_.zpow_neg_one] at this
      change (r φ⁻¹).val * V.N = (GaloisComparison.qq x.k x.P : Ql l)⁻¹ • (V.N * (r φ⁻¹).val) at this
      rw [this, smul_inv_smul₀ (residueCard_cast_ne_zero₆ (E := Ql l))]
    · have := isPure_of_const_exponent (a.map ι.toRingHom)
        (fun u hu v hv => by dsimp only; rw [hr.1 u hu v hv, Units.val_mul, Matrix.map_mul])
        (by rw [hom_one hr.1, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]) hc d
      rw [toLin'_apply', toLin'_apply']
      exact this
theorem weilDeligneFacts_of_weilGroupTheorems : WeilGroupTheorems → T.WeilDeligneFacts := fun _ => weilDeligneFacts_holds
end AutomorphicRepresentationsGL
end
end
