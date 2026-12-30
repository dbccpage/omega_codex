import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Basic
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.GroupAlgebraFourier
import Mathlib.LinearAlgebra.Lagrange

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

theorem complexBoundedOn_of_entry_le {G : Type} [Fintype G] {t : Matrix G G ℂ} {a b : ℝ} (hG : (card G : ℝ) ≤ Real.exp a)
    (h : ∀ g g', ‖t g g'‖ ≤ Real.exp b) : CBdOn (a + b) t 0 := fun v _ => by
  have k : ∀ g, ‖(t *ᵥ v) g‖ ^ 2 ≤ Real.exp b ^ 2 * (card G * ∑ g, ‖v g‖ ^ 2) := fun g => by
    have : ‖(t *ᵥ v) g‖ ≤ Real.exp b * ∑ g, ‖v g‖ := by
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g' _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h g g') (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (by positivity)
  refine (Finset.sum_le_sum fun g _ => k g).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show 2 * (a + b) = a + (b + b + a) by ring]
  simp only [Real.exp_add, mul_assoc, sq (Real.exp b)]
  gcongr

section
variable {F G σ : Type} [CommRing F] [Group G] [Fintype G] [Fintype σ]
theorem permKronecker_mul_mul (k k' : G) (t t' : Matrix σ σ F) : kr F (k * k') (t' * t) = kr F k' t' * kr F k t := by
  rw [kr, kr, kr, ← Matrix.mul_kronecker_mul, _root_.mul_inv_rev, Four.rightTranslationMatrix_mul]
omit [Fintype G] [Fintype σ] in
theorem permKronecker_one_one [DecidableEq σ] [DecidableEq (G × σ)] : kr F (1 : G) (1 : Matrix σ σ F) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases h : a = c <;> by_cases h' : b = d <;> simp [kr, rightTranslationMatrix₂, Matrix.one_apply, h, h']
omit [Fintype G] [Fintype σ] in
theorem norm_kronecker_entry_le (k : G) (t : Matrix σ σ ℂ) (a b) : ‖kr ℂ k t a b‖ ≤ ‖t a.2 b.2‖ := by
  simp only [kr, rightTranslationMatrix₂, Matrix.kroneckerMap_apply]
  split_ifs <;> simp
omit [Fintype G] [Fintype σ] in
theorem permKronecker_sum_smul {J : Type} (s : Finset J) (k : G) (c : J → F) (t : J → Matrix σ σ F) :
    kr F k (∑ i ∈ s, c i • t i) = ∑ i ∈ s, c i • kr F k (t i) := by
  ext a b
  simp only [kr, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
end

theorem lagrange_pow (T : ℕ) (z : ℂ) : ∃ c : (Fin 1 → ℤ) → ℂ, ∀ k ≤ T,
    z ^ k = ∑ a ∈ Finset.Icc (fun _ => -(T : ℤ)) (fun _ => (T : ℤ)), c a * (a 0 : ℂ) ^ k := by
  classical
  set s : Finset (Fin 1 → ℤ) := Finset.Icc (fun _ => -(T : ℤ)) (fun _ => (T : ℤ)) with hs
  refine ⟨fun a => (Lagrange.basis s (fun a => (a 0 : ℂ)) a).eval z, fun k hk => ?_⟩
  have h := Lagrange.eq_interpolate (s := s) (v := fun a => (a 0 : ℂ)) (f := Polynomial.X ^ k)
    (fun a _ b _ e => funext fun i => by rw [Subsingleton.elim i 0]; exact Int.cast_injective (α := ℂ) e) (by
      rw [Polynomial.degree_X_pow, hs, Pi.card_Icc]
      simp only [Finset.univ_unique, Finset.prod_singleton, Int.card_Icc, Nat.cast_lt]
      omega)
  have := congrArg (Polynomial.eval z) h
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finset_sum, mul_comm] using this

namespace Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd}
theorem one_le_P (S : Setup R Kd) (j) : (1 : ℝ) ≤ S.P₀ j := by have := S.P₀_ge j; exact_mod_cast (by omega)
theorem nat_le_P (S : Setup R Kd) (j n : ℕ) : (n + 1 : ℝ) ≤ (S.P₀ j : ℝ) ^ n := by
  have := S.P₀_ge j
  exact_mod_cast (Nat.lt_pow_self (by omega) : n < S.P₀ j ^ n)
theorem T_lt (S : Setup R Kd) : ∀ᶠ j in (S.U : Filter ℕ), (S.T j + 1 : ℝ) ≤ S.P₀ j := by
  filter_upwards [S.many.eventually_le_const one_pos] with j h
  have a : (S.Pm j).card ≤ (Finset.Ioc (S.P₀ j) (2 * S.P₀ j)).card :=
    Finset.card_le_card_of_injOn (fun P => P.1) (fun P hP => by simpa using S.MemDyadicInterval j P hP) fun _ _ _ _ e => Subtype.ext e
  rw [Nat.card_Ioc] at a
  have b : ((S.Pm j).card : ℝ) ≤ S.P₀ j := by exact_mod_cast (by omega)
  rw [div_le_one (by exact_mod_cast (S.Pm_ne j).card_pos)] at h
  have c : 1 ≤ Real.log (S.P₀ j) := by
    have : (3 : ℝ) ≤ S.P₀ j := by exact_mod_cast S.P₀_ge j
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  exact (le_mul_of_one_le_right (by positivity) c).trans ((S.T_le j).trans (h.trans b))
def IsBoundedAffineMap (S : Setup R Kd) (c j : ℕ) (h : Aff R (S.C j) ℂ) : Prop :=
  (∀ r r', ‖h.a r r'‖ ≤ (S.P₀ j : ℝ) ^ c) ∧ ∀ r x, ‖h.b r x‖ ≤ (S.P₀ j : ℝ) ^ c
theorem polynomiallyBounded_iff {h : S.AC} : PolC h ↔ ∃ c, ∀ᶠ j in (S.U : Filter ℕ), S.IsBoundedAffineMap c j (h j).1 ∧ S.IsBoundedAffineMap c j (h j)⁻¹.1 :=
  exists_congr fun _ => eventually_congr (.of_forall fun _ => ⟨fun a => ⟨⟨fun r r' => a (true, r, .inl r'),
    fun r x => a (true, r, .inr x)⟩, fun r r' => a (false, r, .inl r'), fun r x => a (false, r, .inr x)⟩, fun a => by
      rintro ⟨_ | _, r, x | x⟩
      exacts [a.2.1 r x, a.2.2 r x, a.1.1 r x, a.1.2 r x]⟩)
theorem IsBoundedAffineMap.mul {c c' j} {h h' : Aff R (S.C j) ℂ} (a : S.IsBoundedAffineMap c j h) (b : S.IsBoundedAffineMap c' j h') :
    S.IsBoundedAffineMap (card R + (c + c')) j (h * h') := by
  have p := S.one_le_P j
  have k : ∀ (r) (y : R → ℂ), (∀ i, ‖y i‖ ≤ (S.P₀ j : ℝ) ^ c') → ‖∑ i, h.a r i * y i‖ ≤ card R * (S.P₀ j : ℝ) ^ (c + c') :=
    fun r y hy => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => by
      rw [norm_mul]; exact mul_le_mul (a.1 r i) (hy i) (norm_nonneg _) (by positivity)).trans_eq (by simp [pow_add]))
  have l := mul_le_mul_of_nonneg_right (S.nat_le_P j (card R)) (pow_nonneg (zero_le_one.trans p) (c + c'))
  have m := pow_le_pow_right₀ p (Nat.le_add_right c c')
  rw [← pow_add] at l
  refine ⟨fun r r' => (k r _ fun i => b.1 i r').trans (by linarith [pow_nonneg (zero_le_one.trans p) (c + c')]), fun r x => ?_⟩
  refine (norm_add_le _ _).trans ?_
  have := k r _ fun i => b.2 i x
  rw [Matrix.mul_apply]
  linarith [a.2 r x]
theorem PolC.mul {h h' : S.AC} (a : PolC h) (b : PolC h') : PolC (h * h') := by
  obtain ⟨c, a⟩ := polynomiallyBounded_iff.1 a
  obtain ⟨c', b⟩ := polynomiallyBounded_iff.1 b
  refine polynomiallyBounded_iff.2 ⟨_, (a.and b).mono fun j e => ⟨e.1.1.mul e.2.1, ?_⟩⟩
  rw [Pi.mul_apply, _root_.mul_inv_rev, add_comm c]
  exact e.2.2.mul e.1.2
theorem PolC.inv {h : S.AC} (a : PolC h) : PolC h⁻¹ := by
  obtain ⟨c, a⟩ := polynomiallyBounded_iff.1 a
  exact polynomiallyBounded_iff.2 ⟨c, a.mono fun j e => ⟨e.2, e.1⟩⟩
theorem polynomiallyBounded_const {h : S.AC} (a a' : Matrix R R ℂ) (e : ∀ j, (h j).1 = ⟨a, 0⟩ ∧ (h j)⁻¹.1 = ⟨a', 0⟩) : PolC h := by
  obtain ⟨m, hm⟩ := (Set.finite_range fun p : R × R => ‖a p.1 p.2‖ + ‖a' p.1 p.2‖).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_ge m
  refine polynomiallyBounded_iff.2 ⟨n, .of_forall fun j => ?_⟩
  have k := fun r r' => (hm ⟨(r, r'), rfl⟩).trans (hn.trans ((le_add_of_nonneg_right zero_le_one).trans (S.nat_le_P j n)))
  rw [(e j).1, (e j).2]
  exact ⟨⟨fun r r' => (le_add_of_nonneg_right (norm_nonneg _)).trans (k r r'), by simp⟩,
    fun r r' => (le_add_of_nonneg_left (norm_nonneg _)).trans (k r r'), by simp⟩
theorem polynomiallyBounded_one : PolC (1 : S.AC) := polynomiallyBounded_const 1 1 fun _ => ⟨rfl, rfl⟩
theorem isBoundedAffineMap_shear {c j} {r r' : R} (e : r ≠ r') {z : ℂ} (h : ‖z‖ ≤ (S.P₀ j : ℝ) ^ c) : S.IsBoundedAffineMap c j ⟨1 + single r r' z, 0⟩ := by
  refine ⟨fun a b => ?_, by simp⟩
  have := one_le_pow₀ (n := c) (S.one_le_P j)
  simp only [Matrix.add_apply, Matrix.one_apply, single, of_apply]
  split_ifs with h₁ h₂ h₂
  · exact absurd (h₂.1.trans (h₁.trans h₂.2.symm)) e
  all_goals simpa
theorem map_sh {C : Type} {r r' : R} (e : r ≠ r') (z : ℤ) :
    Aff.map (Int.castRingHom ℂ) (Aff.sh (C := C) e z).1 = ⟨1 + single r r' (z : ℂ), 0⟩ := by
  refine Aff.ext ?_ (Matrix.map_zero _ (by simp))
  ext a b
  change (((1 + single r r' z : Matrix R R ℤ) a b : ℤ) : ℂ) = _
  simp [Matrix.one_apply, single]
theorem sh_add {C F : Type} [CommRing F] {r r' : R} (e : r ≠ r') (a b : F) :
    Aff.sh (C := C) e (a + b) = Aff.sh e a * Aff.sh e b := Units.ext (Aff.ext (by
  change 1 + single r r' (a + b) = (1 + single r r' a) * (1 + single r r' b)
  simp [Matrix.add_mul, Matrix.mul_add, single_add, single_mul_single_of_ne _ _ _ _ e.symm, add_assoc]) (by
  change 0 = (1 + single r r' a) * (0 : Matrix R C F) + 0
  simp))
theorem sh_zero {C F : Type} [CommRing F] {r r' : R} (e : r ≠ r') : Aff.sh (C := C) e (0 : F) = 1 :=
  Units.ext (Aff.ext (by change 1 + single r r' (0 : F) = 1; simp) rfl)
theorem polynomiallyBounded_of_elementary {h : S.IntegralAffineSequences} (hh : h ∈ S.BoundedTranslationShearSubgroup) : PolC (cx h) := by
  have o : ∀ c j r r', ‖((1 : Matrix R R ℤ).map (Int.castRingHom ℂ)) r r'‖ ≤ (S.P₀ j : ℝ) ^ c := fun c j r r' => by
    have := one_le_pow₀ (n := c) (S.one_le_P j)
    by_cases e : r = r' <;> simp [e, this]
  induction hh using Subgroup.closure_induction with
  | mem h hh =>
    obtain ⟨b, ⟨c, hb⟩, rfl⟩ | ⟨r, r', e, z, ⟨c, hz⟩, rfl⟩ := hh
    · refine polynomiallyBounded_iff.2 ⟨c, hb.mono fun j a => ⟨⟨o c j, fun r x => ?_⟩, o c j, fun r x => ?_⟩⟩
      · change ‖((b j r x : ℤ) : ℂ)‖ ≤ _
        simpa [Int.norm_eq_abs] using a (r, x)
      · change ‖((-b j r x : ℤ) : ℂ)‖ ≤ _
        simpa [Int.norm_eq_abs] using a (r, x)
    · refine polynomiallyBounded_iff.2 ⟨c, hz.mono fun j a => ?_⟩
      have i : (Aff.sh (C := S.C j) e (z j))⁻¹ = Aff.sh e (-z j) :=
        inv_eq_of_mul_eq_one_right (by rw [← sh_add, add_neg_cancel, sh_zero])
      simp only [cx, ← map_inv, i, Units.coe_map, map_sh]
      exact ⟨isBoundedAffineMap_shear e (by simpa [Int.norm_eq_abs] using a ()), isBoundedAffineMap_shear e (by simpa [Int.norm_eq_abs] using a ())⟩
  | one => exact (show cx (1 : S.IntegralAffineSequences) = 1 from funext fun j => map_one _) ▸ polynomiallyBounded_one
  | mul h h' _ _ a b => exact (show cx (h * h') = cx h * cx h' from funext fun j => map_mul _ _ _) ▸ a.mul b
  | inv h _ a => exact (show cx h⁻¹ = (cx h)⁻¹ from funext fun j => map_inv _ _) ▸ a.inv
theorem nilpotent_mem_elementary (a : ℕ → Matrix R R ℤ) (R₂ : Set R) (e : ∀ j, a j * a j = 0) (hp : S.Pol (fun j (p : R × R) => a j p.1 p.2))
    (hs : ∀ j r r', a j r r' ≠ 0 → r ∈ R₂ ∧ r' ∉ R₂) : (fun j => Aff.nil (a j) (e j)) ∈ S.BoundedTranslationShearSubgroup := by
  let q : (ℕ → Matrix R R ℤ) → Prop := fun a => (∀ j r r', a j r r' ≠ 0 → r ∈ R₂ ∧ r' ∉ R₂) ∧
    ∃ h ∈ S.BoundedTranslationShearSubgroup, ∀ j, (h j).1 = ⟨1 + a j, 0⟩
  have z : q 0 := ⟨by simp, 1, one_mem _, fun j => Aff.ext (by simp) rfl⟩
  have : q (∑ p : R × R, fun j => single p.1 p.2 (a j p.1 p.2)) := by
    refine Finset.sum_induction _ q ?_ z fun p _ => ?_
    · rintro b b' ⟨s, h, hh, k⟩ ⟨s', h', hh', k'⟩
      refine ⟨fun j r r' n => ?_, h * h', mul_mem hh hh', fun j => ?_⟩
      · by_cases m : b j r r' = 0
        · exact s' j r r' (by simpa [m] using n)
        · exact s j r r' m
      · have : b j * b' j = 0 := by
          ext r r'
          refine Finset.sum_eq_zero fun i _ => ?_
          by_contra n
          exact (s j _ _ (left_ne_zero_of_mul n)).2 (s' j _ _ (right_ne_zero_of_mul n)).1
        rw [Pi.mul_apply, Units.val_mul, k, k']
        exact Aff.ext (by simp [Matrix.add_mul, Matrix.mul_add, this, add_assoc]) (by simp)
    · by_cases n : p.1 = p.2
      · convert z using 1
        funext j
        have : a j p.1 p.2 = 0 := by_contra fun m => (hs j _ _ m).2 (n ▸ (hs j _ _ m).1)
        simp [this]
      · refine ⟨fun j r r' m => ?_, _, Subgroup.subset_closure (.inr ⟨_, _, n, fun j => a j p.1 p.2,
          hp.imp fun c h => h.mono fun j k _ => k p, rfl⟩), fun j => rfl⟩
        simp only [single, of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at m
        exact m.1.1 ▸ m.1.2 ▸ hs j _ _ m.2
  obtain ⟨-, h, hh, k⟩ := this
  convert hh using 1
  funext j
  refine Units.ext (Eq.trans ?_ (k j).symm)
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  exact Aff.ext (congrArg (1 + ·) (matrix_eq_sum_single (a j))) rfl
theorem tau_bd (hT : MonomialMatrixTauStatement) {c j} {h : Aff R (S.C j) ℂ} (a : S.IsBoundedAffineMap c j h) (d e) :
    ‖S.τ j h d e‖ ≤ Real.exp ((card R + c : ℕ) * S.H₀ j) := by
  have p := S.one_le_P j
  refine ((hT.1 R _ _ _).bd h _ (one_le_pow₀ p) a.1 a.2 d e).trans ?_
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (S.nat_le_P j _) (by positivity)) _).trans ?_
  rw [← pow_add, ← pow_mul, ← Real.exp_log (x := _ ^ _) (by positivity), Real.log_pow, Real.exp_le_exp, Nat.cast_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (S.T_le j)) (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg p)
end Setup

end HeightLimitLattices
