import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.GaloisActionSpecialisation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
section

open scoped TensorProduct Matrix
open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}

def tx (A : Type) [CommRing A] [Algebra ℤ_[p] A] (x : Fl p) : BmaxPlusWithCoefficients p A := rB p A (iR p A (tm x))
theorem frobenius_teichmuller_ainf (x : Fl p) : φA (tm x) = tm (x ^ p) := by
  simp [φA, WittVector.map_teichmuller, frobenius_def]
theorem frobenius_teichmuller_bmax (x : Fl p) : (mφ p A).B (tx A x) = tx A x ^ p := by
  rw [tx, Mor.morphism_map_toBmax, Mor.morphism_map_ainf, ← map_pow, ← map_pow, ← map_pow]
  exact congrArg _ (congrArg _ (frobenius_teichmuller_ainf x))
theorem exists_entries_mem_scaledAmaxLattice (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) : ∃ a, ∀ i j, X i j ∈ FB p A a := by
  choose a ha using fun i j => exists_mem_FB (X i j)
  obtain ⟨b, hb⟩ := (Set.finite_range fun x : Fin n × Fin n => a x.1 x.2).bddBelow
  exact ⟨b, fun i j => FB_le_FB_of_le (hb ⟨(i, j), rfl⟩) (ha i j)⟩
theorem matrix_mul_mem_scaledAmaxLattice {a b} {X Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hX : ∀ i j, X i j ∈ FB p A a)
    (hY : ∀ i j, Y i j ∈ FB p A b) (i j) : (X * Y) i j ∈ FB p A (a + b) := by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem_scaledAmaxLattice (hX i k) (hY k j)
theorem pow_mem_FB_mul {a : ℤ} {x : BmaxPlusWithCoefficients p A} (h : x ∈ FB p A a) (k : ℕ) : x ^ k ∈ FB p A (k * a) := by
  induction k with
  | zero => simpa using algebraMap_mem_FB_zero (1 : AmaxWithCoefficients p A)
  | succ k ih => rw [pow_succ]; push_cast; rw [add_mul, one_mul]; exact mul_mem_scaledAmaxLattice ih h

section
variable (hM : T.AmaxCoefficientProperties p A) {x : Fl p} (hx : nF x < 1) (u v : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))
include hM hx
theorem contr : ∃ k : ℕ, ∀ (c : ℤ) (E : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)), (∀ i j, E i j ∈ FB p A c) →
    ∃ E' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A), (∀ i j, E' i j ∈ FB p A (c + 1)) ∧
      u * (tx A x ^ p ^ k • E).map (mφ p A).B * v = tx A x ^ p ^ k • E' := by
  obtain ⟨N, hN⟩ := hM.small x hx
  obtain ⟨a, ha⟩ := exists_entries_mem_scaledAmaxLattice u
  obtain ⟨b, hb⟩ := exists_entries_mem_scaledAmaxLattice v
  have h2 := (Fact.out : p.Prime).two_le
  let k := N * (1 - a - b).toNat
  have hy : tx A x ^ (p ^ k * (p - 1)) ∈ FB p A (1 - a - b).toNat := by
    obtain ⟨d, hd⟩ : ∃ d, p ^ k * (p - 1) = k + d := Nat.exists_eq_add_of_le
      ((Nat.lt_pow_self (by omega)).le.trans (Nat.le_mul_of_pos_right _ (by omega)))
    rw [hd, pow_add, pow_mul]
    simpa [tx, rB] using mul_mem_scaledAmaxLattice (pow_mem_FB_mul ((mem_FB_natCast_iff_SmB 1 _).2 hN) (1 - a - b).toNat)
      (pow_mem_FB_mul (algebraMap_mem_FB_zero (algebraMap (AinfWithCoefficients p A) (AmaxWithCoefficients p A) (iR p A (tm x)))) d)
  refine ⟨k, fun c E hE => ⟨tx A x ^ (p ^ k * (p - 1)) • (u * E.map (mφ p A).B * v), fun i j => ?_, ?_⟩⟩
  · exact FB_le_FB_of_le (by omega) (mul_mem_scaledAmaxLattice hy (matrix_mul_mem_scaledAmaxLattice (matrix_mul_mem_scaledAmaxLattice ha fun i j => map_mem_FB_of_mem_FB _ (hE i j)) hb i j))
  · rw [map_smul_one, map_pow, frobenius_teichmuller_bmax, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← pow_add, ← pow_mul]
    congr 2
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
omit hM hx in
theorem deepen (k : ℕ) (E : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) :
    ∃ E', u * (tx A x ^ p ^ k • E).map (mφ p A).B * v = tx A x ^ p ^ (k + 1) • E' :=
  ⟨_, by rw [map_smul_one, map_pow, frobenius_teichmuller_bmax, Matrix.mul_smul, Matrix.smul_mul, ← pow_mul, pow_succ']⟩

theorem eq_zero_of_tx_dvd_of_eq_mul_map_mul (Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (h : ∀ i j, tx A x ∣ Y i j)
    (e : Y = u * Y.map (mφ p A).B * v) : Y = 0 := by
  obtain ⟨k, hk⟩ := contr hM hx u v
  have h1 : ∀ m, ∃ E, Y = tx A x ^ p ^ m • E := fun m => by
    induction m with
    | zero => choose E hE using h; exact ⟨Matrix.of E, Matrix.ext fun i j => by simpa using hE i j⟩
    | succ m ih =>
      obtain ⟨E, hE⟩ := ih
      obtain ⟨E', hE'⟩ := deepen (x := x) u v m E
      exact ⟨E', by rw [← hE', ← hE, ← e]⟩
  obtain ⟨E, hE⟩ := h1 k
  obtain ⟨c, hc⟩ := exists_entries_mem_scaledAmaxLattice E
  have h2 : ∀ m : ℕ, ∃ E : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A), (∀ i j, E i j ∈ FB p A (c + m)) ∧
      Y = tx A x ^ p ^ k • E := fun m => by
    induction m with
    | zero => exact ⟨E, by simpa using hc, hE⟩
    | succ m ih =>
      obtain ⟨E, h1, h2⟩ := ih
      obtain ⟨E', h3, h4⟩ := hk _ E h1
      exact ⟨E', by push_cast; rwa [← add_assoc], by rw [← h4, ← h2, ← e]⟩
  obtain ⟨b, hb⟩ := exists_mem_FB (tx A x ^ p ^ k)
  ext i j
  refine eq_zero_of_forall_mem_FB_add hM (b + c) _ fun m => ?_
  obtain ⟨E', h3, h4⟩ := h2 m
  rw [add_assoc, h4]
  exact mul_mem_scaledAmaxLattice hb (h3 i j)

theorem dwork_exists_solution (h : ∀ i j, tx A x ∣ (u * v - 1) i j) : ∃ X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A),
    (∀ i j, tx A x ∣ (X - 1) i j) ∧ X = u * X.map (mφ p A).B * v := by
  obtain ⟨k, hk⟩ := contr hM hx u v
  let L : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A) → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A) :=
    fun X => u * X.map (mφ p A).B * v
  have Ls : ∀ X Y, L X - L Y = L (X - Y) := fun X Y => by
    simp only [L, Matrix.map_sub _ (map_sub _), Matrix.mul_sub, Matrix.sub_mul]
  have dv : ∀ m (E : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) i j, tx A x ∣ (tx A x ^ p ^ m • E) i j :=
    fun m E i j => (dvd_pow_self _ (pow_pos (Fact.out : p.Prime).pos m).ne').mul_right _
  have h1 : ∀ m, ∃ X E, (∀ i j, tx A x ∣ (X - 1) i j) ∧ L X - X = tx A x ^ p ^ m • E := fun m => by
    induction m with
    | zero =>
      choose E hE using h
      exact ⟨1, Matrix.of E, by simp, Matrix.ext fun i j => by
        simpa [L, Matrix.map_one _ (map_zero _) (map_one _)] using hE i j⟩
    | succ m ih =>
      obtain ⟨X, E, a, b⟩ := ih
      obtain ⟨E', hE'⟩ := deepen (x := x) u v m E
      refine ⟨L X, E', fun i j => ?_, by rw [Ls, b]; exact hE'⟩
      have := dv m E i j
      rw [← b] at this
      simpa using dvd_add this (a i j)
  obtain ⟨X₀, E₀, a0, b0⟩ := h1 k
  obtain ⟨c, hc⟩ := exists_entries_mem_scaledAmaxLattice E₀
  choose! T hT1 hT2 using hk
  let E : ℕ → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A) := fun m =>
    Nat.rec (motive := fun _ => Matrix _ _ _) E₀ (fun m Y => T (c + m) Y) m
  have hE : ∀ m : ℕ, ∀ i j, E m i j ∈ FB p A (c + m) := fun m => by
    induction m with
    | zero => simpa [E] using hc
    | succ m ih => push_cast; rw [← add_assoc]; exact hT1 _ _ ih
  have hS : ∀ m, L (X₀ + tx A x ^ p ^ k • ∑ i ∈ Finset.range m, E i) =
      X₀ + tx A x ^ p ^ k • ∑ i ∈ Finset.range (m + 1), E i := fun m => by
    induction m with
    | zero => simpa [sub_eq_iff_eq_add', E] using b0
    | succ m ih =>
      have e : tx A x ^ p ^ k • E (m + 1) = L (tx A x ^ p ^ k • E m) := (hT2 _ _ (hE m)).symm
      rw [Finset.sum_range_succ _ (m + 1), smul_add, ← add_assoc, e]
      conv_rhs => rw [← ih]
      rw [← sub_eq_iff_eq_add', Ls, Finset.sum_range_succ, smul_add, ← add_assoc, add_sub_cancel_left]
  choose S hS' using fun i j => exists_limit_of_sub_mem_FB_add hM c (fun m => (∑ i ∈ Finset.range m, E i) i j)
    fun m => by simpa [Finset.sum_range_succ] using hE m i j
  refine ⟨X₀ + tx A x ^ p ^ k • Matrix.of S, fun i j => ?_, ?_⟩
  · rw [add_sub_right_comm]; exact dvd_add (a0 i j) (dv _ _ i j)
  · obtain ⟨b, hb⟩ := exists_mem_FB (tx A x ^ p ^ k)
    refine (sub_eq_zero.1 (Matrix.ext fun i j => eq_zero_of_forall_mem_FB_add hM (b + c) _ fun m => ?_)).symm
    have e : L (X₀ + tx A x ^ p ^ k • Matrix.of S) - (X₀ + tx A x ^ p ^ k • Matrix.of S) =
        L (tx A x ^ p ^ k • (Matrix.of S - ∑ i ∈ Finset.range m, E i)) -
          tx A x ^ p ^ k • (Matrix.of S - ∑ i ∈ Finset.range (m + 1), E i) := by
      rw [smul_sub, smul_sub, ← add_sub_add_left_eq_sub (tx A x ^ p ^ k • Matrix.of S)
        (tx A x ^ p ^ k • ∑ i ∈ Finset.range m, E i) X₀, ← Ls, hS]; abel
    change (L _ - _) i j ∈ _
    have hm : ∀ i j, (Matrix.of S - ∑ i ∈ Finset.range m, E i) i j ∈ FB p A (c + m) :=
      fun i j => hS' i j m
    rw [e, show L _ = _ from hT2 (c + m) _ hm, ← smul_sub, add_assoc]
    exact mul_mem_scaledAmaxLattice hb (sub_mem (FB_le_FB_of_le (by omega) (hT1 (c + m) _ hm i j))
      (FB_le_FB_of_le (by push_cast; omega) (hS' i j (m + 1))))
end

theorem mπ_eq (hA : T.Ai p) : mπ p A = ⟨AlgHom.id _ _, piA p, hA.pi⟩ := dif_pos hA.pi
theorem eq_zero_of_pow_eq_self_of_tiltNorm_lt_one (hF : T.TiltProperties p) {y : Fl p} {k} (hk : 0 < k) (e : y ^ p ^ k = y) (h : nF y < 1) : y = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, p ^ k = d + 1 + 1 := ⟨p ^ k - 2, by
    have := Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt; omega⟩
  by_contra h0
  rw [hd, pow_succ] at e
  have e1 : y ^ d * y = 1 := mul_right_cancel₀ h0 (by rw [← pow_succ, e, one_mul])
  have e2 := (hF.dvd y 1).1 (Dvd.intro_left _ e1)
  simp [nF] at e2 h
  linarith
theorem pi0_small (hF : T.TiltProperties p) {x : Fl p} (h : nF x < 1) : pi0 p x = 0 := by
  obtain ⟨h1, k, hk, e⟩ := hF.pi0 x
  refine eq_zero_of_pow_eq_self_of_tiltNorm_lt_one hF hk e ?_
  have := hF.add x (-(x - pi0 p x))
  rw [hF.neg, neg_sub, add_sub_cancel] at this
  exact this.trans_lt (max_lt h h1)
theorem tiltNorm_pFlat_lt_one₂ (hF : T.TiltProperties p) : nF (pb p) < 1 := by
  rw [nF, hF.pb]; simpa using norm_p_lt (p := p)
theorem ainfProj_teichmuller_eq_zero (hF : T.TiltProperties p) {x : Fl p} (h : nF x < 1) : piA p (tm x) = 0 := by
  simp [piA, WittVector.map_teichmuller, pi0_small hF h]
theorem ainfProj_xi (hF : T.TiltProperties p) : piA p (xi p) = p := by
  rw [xi, map_sub, ainfProj_teichmuller_eq_zero hF (tiltNorm_pFlat_lt_one₂ hF), map_natCast, sub_zero]
theorem exists_common_divisor_nF_lt_one (hF : T.TiltProperties p) {ι : Type} [Finite ι] (x : ι → Fl p) (h : ∀ i, nF (x i) < 1) :
    ∃ y, nF y < 1 ∧ ∀ i, y ∣ x i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨pb p, tiltNorm_pFlat_lt_one₂ hF, isEmptyElim⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => nF (x i)
    exact ⟨x i, h i, fun j => (hF.dvd _ _).2 (hi j)⟩

theorem dwork_isUnit_frobenius (hF : T.TiltProperties p) (hA : T.Ai p) (hM : T.AmaxCoefficientProperties p A) {h : ℕ}
    {𝒜 ℬ : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (e : 𝒜 * ℬ = iR p A (xi p) ^ h • (1 : Matrix _ _ _)) :
    IsUnit (𝒜.map ((rB p A).comp (mφ p A).R)) ∧
    IsUnit (𝒜.map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R))) := by
  have key : ∀ f : AinfWithCoefficients p A →+* BmaxPlusWithCoefficients p A, IsUnit (f (iR p A (xi p))) → IsUnit (𝒜.map f) := fun f hf => by
    obtain ⟨u, hu⟩ := hf.pow h
    refine IsUnit.of_mul_eq_one (u⁻¹.val • ℬ.map f) ?_
    rw [Matrix.mul_smul, ← Matrix.map_mul, e, map_smul_one, map_pow, ← hu, smul_smul,
      Matrix.map_one _ (map_zero _) (map_one _)]
    simp
  obtain ⟨u, hu⟩ := hM.frobenius_xi_eq_p_mul_unit
  refine ⟨key _ ?_, key _ ?_⟩
  · rw [RingHom.comp_apply, Mor.morphism_map_ainf, rB, RingHom.comp_apply]
    erw [hu]
    rw [map_mul, map_natCast]
    exact isUnit_p_bmaxPlus.mul (u.isUnit.map _)
  · rw [RingHom.comp_apply, RingHom.comp_apply, Mor.morphism_map_ainf, mπ_eq hA]
    simpa [ainfProj_xi hF] using isUnit_p_bmaxPlus

theorem dworkA (hF : T.TiltProperties p) (hA : T.Ai p) (hM : T.AmaxCoefficientProperties p A) : T.DworkA p A := by
  intro n h 𝒜 ℬ hn e
  obtain ⟨⟨a, ha⟩, b, hb⟩ := dwork_isUnit_frobenius hF hA hM e
  choose x hx1 hx2 using fun ij : Fin n × Fin n => (hn ij.1 ij.2).1
  obtain ⟨y, hy1, hy2⟩ := exists_common_divisor_nF_lt_one hF x hx1
  have hab : ∀ i j, tx A y ∣ (a.val - b.val) i j := fun i j => by
    have := map_dvd ((rB p A).comp (mφ p A).R)
      ((map_dvd (iR p A) (map_dvd (WittVector.teichmuller p) (hy2 (i, j)))).trans (hx2 (i, j)))
    rw [RingHom.comp_apply, ← Mor.morphism_map_toBmax, map_sub] at this
    rw [ha, hb]
    exact (frobenius_teichmuller_bmax (A := A) y ▸ dvd_pow_self _ (Fact.out : p.Prime).ne_zero).trans this
  have mulr : ∀ (z : BmaxPlusWithCoefficients p A) (X Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)), (∀ i j, z ∣ X i j) →
      ∀ i j, z ∣ (X * Y) i j := fun z X Y h i j => by
    rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => (h i k).mul_right _
  obtain ⟨X, x1, x2⟩ := dwork_exists_solution hM hy1 a.val b⁻¹.val (by
    simpa [Matrix.sub_mul] using mulr _ _ b⁻¹.val hab)
  obtain ⟨X', y1, y2⟩ := dwork_exists_solution hM hy1 b.val a⁻¹.val fun i j => by
    simpa [Matrix.sub_mul] using (mulr _ _ a⁻¹.val hab i j).neg_right
  have inv : X * X' = 1 := sub_eq_zero.1 (eq_zero_of_tx_dvd_of_eq_mul_map_mul hM hy1 a.val a⁻¹.val _ (fun i j => by
      simpa [Matrix.sub_mul] using dvd_add (mulr _ _ X' x1 i j) (y1 i j)) (by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
      conv_lhs => rw [x2, y2]
      simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]))
  refine ⟨⟨⟨X, X', inv, mul_eq_one_comm.1 inv⟩, ⟨⟨y, hy1, x1⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [← ha, ← hb]; exact (Units.eq_mul_inv_iff_mul_eq b).1 x2
  · rintro X₁ ⟨⟨z, hz1, hz2⟩, e1⟩
    obtain ⟨w, hw1, hw2⟩ := exists_common_divisor_nF_lt_one hF ![y, z] (by simp [Fin.forall_fin_two, hy1, hz1])
    have t1 : ∀ k, tx A w ∣ tx A (![y, z] k) := fun k =>
      map_dvd _ (map_dvd _ (map_dvd (WittVector.teichmuller p) (hw2 k)))
    refine Units.ext (sub_eq_zero.1 (eq_zero_of_tx_dvd_of_eq_mul_map_mul hM hw1 a.val b⁻¹.val _ (fun i j => ?_) ?_))
    · simpa using dvd_sub ((t1 1).trans (hz2 i j)) ((t1 0).trans (x1 i j))
    · rw [← ha, ← hb] at e1
      rw [Matrix.map_sub _ (map_sub _), Matrix.mul_sub, Matrix.sub_mul, ← x2, ← e1,
        Units.mul_inv_cancel_right]
  · rintro Y ⟨z, hz1, hz2⟩ e1
    rw [← hb] at e1
    exact eq_zero_of_tx_dvd_of_eq_mul_map_mul hM hz1 b.val b⁻¹.val Y hz2 ((Units.eq_mul_inv_iff_mul_eq b).2 e1)

theorem dwork (hF : T.TiltProperties p) (hA : T.Ai p) (hM : T.Max p) : T.Dwork p :=
  fun A _ _ h => dworkA hF hA (hM A h)

theorem mkDat (hF : T.TiltProperties p) (hA : T.Ai p) (hM : T.Max p) (hD : T.DRs p) : T.MkDat p := by
  rintro A _ _ E _ n lam o 𝒜 hc ⟨hn, Z, Y, ℬ, h, e1, e2, e3⟩ ⟨H, H', e4⟩
  have hM := hM A hc
  have hD := hD A hc
  obtain ⟨⟨X, hX, -⟩, -⟩ := dworkA hF hA hM n h 𝒜 ℬ hn e3
  obtain ⟨-, b, hb⟩ := dwork_isUnit_frobenius hF hA hM e3
  obtain ⟨u, hu⟩ := hM.t_mu.symm
  obtain ⟨m, hm⟩ := hD.mu1.pow h
  let X' := Matrix.GeneralLinearGroup.map (ιH hD) X
  have hZ : Z.map (coeffAinfToBdRPlus p A) * (m⁻¹.val • Y.map (coeffAinfToBdRPlus p A)) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.map_mul, e2, map_smul_one, map_pow, ← hm, smul_smul,
      Matrix.map_one _ (map_zero _) (map_one _)]
    simp
  have k : 𝒜.map (coeffAinfToBdRPlus p A) * X.val.map (iota p A) * (X'⁻¹ * H'⁻¹).val = H.val * Del lam o := by
    have : X.val.map (iota p A) = X'.val := by rw [← ιH_eq hD]; rfl
    rw [this, e4, Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left, Matrix.mul_assoc,
      Units.mul_inv, Matrix.mul_one]
  refine ⟨⟨(Z.map (mφ p A).R).map (rB p A) * X.val, u.val ^ h • (X⁻¹.val * (Y.map (mφ p A).R).map (rB p A)),
    h, ?_, b, ?_, fun i j => ?_, X'⁻¹ * H'⁻¹, ⟨_, _, hZ, mul_eq_one_comm.1 hZ⟩ * H, ?_⟩, X, H, hX, hb, k⟩
  · rw [Matrix.mul_smul, Matrix.mul_assoc, Units.mul_inv_cancel_left, ← Matrix.map_mul,
      ← Matrix.map_mul, e2, map_smul_one, map_smul_one, smul_smul, ← hu, map_pow, map_pow, Mor.morphism_map_ainf,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), ← mul_pow,
      mul_comm]
    congr 5
    change φA (tm _ - 1) = _
    rw [map_sub, frobenius_teichmuller_ainf, map_one]; rfl
  · rw [Matrix.mul_assoc, hb, hX.2, Matrix.map_mul, ← Matrix.mul_assoc]
    congr 1
    conv_lhs => rw [e1, Matrix.map_mul, Matrix.map_mul]
    congr 1 <;> (ext i j; simp [Mor.morphism_map_toBmax])
  · obtain ⟨U, h1, h2⟩ := (hn i j).2
    refine ⟨U, h1, fun g hg => ?_⟩
    simp only [hb, Matrix.map_apply, RingHom.comp_apply, Mor.morphism_map_toBmax, σR_φR]
    exact congrArg _ (congrArg _ (h2 g hg))
  · rw [Units.val_mul (_ : GL _ _) H, Matrix.mul_assoc (Units.val _), ← k, e1, ← ιH_eq hD, Matrix.map_mul,
      Matrix.map_mul, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    congr 1
    · ext i j; exact deRhamEmbedding_toBmax hD _
    · congr 1; ext i j; exact deRhamEmbedding_toBmax hD _
end
end PadicHodge
end
section

open scoped TensorProduct Matrix Classical

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n N : ℕ}

theorem valRing (hF : T.TiltProperties p) : ValuationRing (Fl p) :=
  { cond' := fun a b => by
      rcases le_total (nF a) (nF b) with h | h
      · obtain ⟨c, hc⟩ := (hF.dvd b a).2 h; exact ⟨c, .inr hc.symm⟩
      · obtain ⟨c, hc⟩ := (hF.dvd a b).2 h; exact ⟨c, .inl hc.symm⟩ }
theorem XiGeneratorFamily.act' (hF : T.TiltProperties p) (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ) :
    (X.sf n st).Act X.u fun ψ i => ψ = X.j (st i).1 := by
  refine ⟨X.u0, fun h => ?_, fun ψ i => ⟨by rintro rfl; exact X.act _, X.inact _ _⟩⟩
  have := (hF.dvd _ 1).1 h.dvd
  have h1 := X.u1
  simp [nF] at this h1
  linarith
theorem mat_red (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (ψ) :
    (X.sf n st).mat (tupleReduction X st h) ψ = (X.mat st h).map (red ψ).toRingHom := by
  rw [XiGeneratorFamily.mat, tupleProduct_map]; simp only [partialDiagonal_map]; rfl

theorem path (hP : T.Pts p) (hM : T.Mov p) (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ) {z z'}
    (c : (X.sf n st).Conn z z') (ρ : LRep p n)
    (h : ∃ t, X.Pt st t ∧ tupleReduction X st t = z ∧ IsAttachedToMatrix (lamOf n st) (X.mat st t) ρ) :
    ∃ t, X.Pt st t ∧ tupleReduction X st t = z' ∧ IsAttachedToMatrix (lamOf n st) (X.mat st t) ρ := by
  induction c with
  | refl => exact h
  | @tail a b _ s ih =>
    obtain ⟨t, h1, rfl, h3⟩ := ih
    rcases s with s | s | s
    · obtain ⟨t', c, k1, k2, k3, k4⟩ := hP.eq E X n N st t b h1 s
      exact ⟨t', k1, k2, k4 ▸ hM.conj E n _ _ c k3 ρ h3⟩
    · obtain ⟨t', k1, rfl⟩ := hP.ex E X n N st b
      exact ⟨t', k1, rfl, (hM.fam E X n N st t t' h1 k1 s ρ).1 h3⟩
    · obtain ⟨t', k1, rfl⟩ := hP.ex E X n N st b
      exact ⟨t', k1, rfl, (hM.fam E X n N st t' t k1 h1 s ρ).2 h3⟩

theorem IsAttachedToMatrix.exact (hD : T.DeRhamRingEmbedding p (OE E)) {lam : Sg E → Fin n → ℕ} {𝒜 ρ} (h : IsAttachedToMatrix lam 𝒜 ρ) :
    Exact lam (AlgHom.id ℤ_[p] (OE E)) (𝒜.map (algebraMap _ _)) := by
  obtain ⟨δ, ⟨X, H, -, -, e⟩, -⟩ := h
  let X' := Matrix.GeneralLinearGroup.map (ιH hD) X
  have : X.val.map (iota p _) = X'.val := by rw [← ιH_eq hD]; rfl
  refine ⟨H, (X' * δ.γ)⁻¹, ?_⟩
  rw [← e, this, Matrix.mul_assoc _ X'.val, ← Units.val_mul, Units.mul_inv_cancel_right]

theorem nice_tensorAinfInclusion {E' : PadicCoeffField p} (h : E ≤ E') {r : IntegersTensorAinf E} (hr : Nice r) : Nice (tensorAinfInclusion h r) := by
  have k : ∀ (f : Ainf p →ₐ[ℤ_[p]] Ainf p) r, tensorAinfInclusion h (coeffTensorMap _ f r) = coeffTensorMap _ f (tensorAinfInclusion h r) := fun f r => by
    induction r using TensorProduct.inductionOn with
    | tmul a b => simp [tensorAinfInclusion, coeffTensorMap]
    | add a b ha hb => simp only [map_add, ha, hb]
  obtain ⟨⟨x, h1, h2⟩, U, h3, h4⟩ := hr
  refine ⟨⟨x, h1, ?_⟩, U, h3, fun g hg => ?_⟩
  · have := map_dvd (tensorAinfInclusion h) h2
    rw [map_sub, k] at this
    simpa [tensorAinfInclusion] using this
  · simpa only [k] using congrArg (tensorAinfInclusion h) (h4 g hg)
theorem reduction_tensorAinfInclusion {E' : PadicCoeffField p} (h : E ≤ E') (ψ : SpecialFibreComponents E') (r : IntegersTensorAinf E) :
    red ψ (tensorAinfInclusion h r) = red (ψ.comp (inc h)) r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorAinfInclusion, red]
  | add a b ha hb => simp only [map_add, ha, hb]
theorem card_div (m : ℕ) (Q : Fin N → Fin m → Prop) :
    (Finset.univ.filter fun k : Fin (N * m) => Q k.divNat k.modNat).card =
      ∑ c, (Finset.univ.filter fun i => Q i c).card := by
  rw [← Finset.card_map finProdFinEquiv.symm.toEmbedding]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, ← Finset.sum_product', ← Finset.card_filter]
  congr 1
  ext ⟨i, c⟩
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_symm,
    Finset.mem_product]
  have := finProdFinEquiv.symm_apply_apply (i, c)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at this
  rw [this.1, this.2]

theorem succ_div' (k m : ℕ) : (k + 1) / (m + 1) = k / (m + 1) + if k % (m + 1) = m then 1 else 0 := by
  have h1 := Nat.div_add_mod k (m + 1)
  have h2 := Nat.mod_lt k m.succ_pos
  generalize k / (m + 1) = q at *
  generalize k % (m + 1) = r at *
  subst h1
  rw [add_assoc, Nat.mul_add_div m.succ_pos]
  split_ifs with h
  · rw [h, Nat.div_self m.succ_pos]
  · rw [Nat.div_eq_of_lt (by omega)]
theorem snoc_val {α : Type} (w : Fin N → α) (e : α) (i : Fin (N + 1)) :
    (Fin.snoc w e : Fin (N + 1) → α) i = if h : i.val < N then w ⟨i, h⟩ else e := by
  induction i using Fin.lastCases <;> simp
theorem snoc_div {α : Type} (m : ℕ) (w : Fin N → α) (e : α) (K : Fin (N * (m + 1) + 1)) (i : Fin (N + 1))
    (hi : i.val = K.val / (m + 1)) :
    (Fin.snoc (fun k : Fin (N * (m + 1)) => w k.divNat) e : Fin (N * (m + 1) + 1) → α) K =
      (Fin.snoc w e : Fin (N + 1) → α) i := by
  rw [snoc_val, snoc_val]
  have : K.val < N * (m + 1) ↔ i.val < N := by rw [hi, Nat.div_lt_iff_lt_mul m.succ_pos]
  by_cases h : i.val < N
  · rw [dif_pos h, dif_pos (this.2 h)]; exact congrArg w (Fin.ext hi.symm)
  · rw [dif_neg h, dif_neg (mt this.1 h)]
theorem card_fib {α β : Type} [Fintype α] (s : Fin N → α) (j : α → β) (ψ : β) (Q : Fin N → Prop) :
    (Finset.univ.filter fun i => ψ = j (s i) ∧ Q i).card =
      ∑ σ, if ψ = j σ then (Finset.univ.filter fun i : {i // s i = σ} => Q i.1).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := s) (t := Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Subtype.exists,
      Function.Embedding.subtype_apply, exists_and_left, exists_prop]
    exact ⟨fun k => ⟨i, k.1.2, k.2, rfl⟩, by rintro ⟨_, a, b, rfl⟩; exact ⟨⟨b ▸ h, a⟩, b⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i hi rfl
    exact h (Finset.mem_filter.1 hi).2.1
theorem card_filter_univ_eq_natCard {α : Type} [Fintype α] (Q : α → Prop) {_ : DecidablePred Q} :
    (Finset.univ.filter Q).card = Nat.card {i // Q i} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem card_div' (m : ℕ) (Q : Fin N → Fin m → Prop) :
    Nat.card {k : Fin (N * m) // Q k.divNat k.modNat} = ∑ c, Nat.card {i // Q i c} := by
  simpa only [card_filter_univ_eq_natCard] using card_div m Q
theorem card_fib' {α β : Type} [Fintype α] (s : Fin N → α) (j : α → β) (ψ : β) (Q : Fin N → Prop) :
    Nat.card {i // ψ = j (s i) ∧ Q i} =
      ∑ σ, if ψ = j σ then Nat.card {i : {i // s i = σ} // Q i.1} else 0 := by
  simpa only [card_filter_univ_eq_natCard] using card_fib s j ψ Q
theorem exists_eq_diagonalUnit_mul_permUnit {V : Type} [CommRing V] (w : Fin N → Equiv.Perm (Fin n)) (v : Fin n → V) (i)
    (x : GL (Fin n) V) (h : x.val = dgT w v i) : ∃ v' : Fin n → Vˣ,
      x = dgU v' * pmU V (((Fin.cons 1 w : Fin (N + 1) → _) i)⁻¹ * (Fin.snoc w 1 : Fin (N + 1) → _) i) := by
  rw [dgT, ← permMatrix_map_mul₂] at h
  generalize ((Fin.cons 1 w : Fin (N + 1) → _) i)⁻¹ * (Fin.snoc w 1 : Fin (N + 1) → _) i = s at h ⊢
  split_ifs at h
  · have : IsUnit (Matrix.diagonal v) := by
      have := ((pmU V s)⁻¹ * x).isUnit
      rwa [Units.val_mul, h, show pm V s = (pmU V s).val from rfl, Units.inv_mul_cancel_left] at this
    choose v' hv using Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 this)
    refine ⟨_, Eq.trans (Units.ext ?_) (permUnit_mul_diagonalUnit _ v')⟩
    rw [h, ← funext hv]; rfl
  · exact ⟨1, Units.ext (by rw [h, diagonalUnit_one, one_mul, Matrix.mul_one]; rfl)⟩

def stS {E' : PadicCoeffField p} {m : ℕ} (b : Sg E × Fin m ≃ Sg E') (st : Fin N → Sg E × ℕ) :
    Fin (N * m) → Sg E' × ℕ := fun k => (b ((st k.divNat).1, k.modNat), (st k.divNat).2)
def dU {T : Type} [CommRing T] (n : ℕ) (u : Tˣ) (a : ℕ) : GL (Fin n) T :=
  dgU fun l => if l.val < a then u else 1
theorem partialDiagonalUnit_val {T : Type} [CommRing T] (u : Tˣ) (a : ℕ) : (dU n u a).val = Dm n u.val a := by
  simp only [dU, dgU, Dm, apply_ite Units.val, Units.val_one]
def unitAbsorbedTuple {E' : PadicCoeffField p} (h : E ≤ E') (u : Sg E → (IntegersTensorAinf E')ˣ) (st : Fin N → Sg E × ℕ)
    (t : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (i : Fin (N + 1)) : GL (Fin n) (IntegersTensorAinf E') :=
  (Fin.cons 1 (fun i => dU n (u (st i).1) (st i).2) : Fin (N + 1) → _) i *
    Matrix.GeneralLinearGroup.map (tensorAinfInclusion h).toRingHom (t i)
def tS {E' : PadicCoeffField p} (m : ℕ) (h : E ≤ E') (u : Sg E → (IntegersTensorAinf E')ˣ) (st : Fin N → Sg E × ℕ)
    (t : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) : Fin (N * (m + 1) + 1) → GL (Fin n) (IntegersTensorAinf E') :=
  Fin.cons (unitAbsorbedTuple h u st t 0) fun k => if k.modNat = Fin.last m then unitAbsorbedTuple h u st t k.divNat.succ else 1

theorem exists_subdivision_point_attached (hD : T.DRs p) (hN : T.Nat p) (hT : T.CoeffAinfFacts p) (hM : T.Mov p) (X : XiGeneratorFamily E)
    (st : Fin N → Sg E × ℕ) (t₁ : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (ρ : LRep p n) (q1 : X.Pt st t₁)
    (q3 : IsAttachedToMatrix (lamOf n st) (X.mat st t₁) ρ) (m : ℕ) :
    ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (hE' : E ≤ E') (X' : XiGeneratorFamily E')
      (b : Sg E × Fin (m + 1) ≃ Sg E') (u : Sg E → (IntegersTensorAinf E')ˣ),
      (∀ σ i, (X'.j (b (σ, i))).comp (inc hE') = X.j σ) ∧
      (Function.Injective fun ψ : SpecialFibreComponents E' => ψ.comp (inc hE')) ∧
      (∀ σ, (∏ i, X'.ξ (b (σ, i))) * u σ = tensorAinfInclusion hE' (X.ξ σ)) ∧
      X'.Pt (stS b st) (tS m hE' u st t₁) ∧
      IsAttachedToMatrix (lamOf n (stS b st)) (X'.mat (stS b st) (tS m hE' u st t₁)) ρ ∧
      ∀ g : SpecialFibreComponents E → GL (Fin n) (Cfl p), (∀ ψ, (g (frobeniusInvComponent ψ)).val.map (X.sf n st).φF =
          (g ψ).val * ((X.sf n st).mat (tupleReduction X st t₁) ψ).map (algebraMap _ _)) →
        ∀ ψ : SpecialFibreComponents E', (g ((frobeniusInvComponent ψ).comp (inc hE'))).val.map (X'.sf n (stS b st)).φF =
          (g (ψ.comp (inc hE'))).val *
            ((X'.sf n (stS b st)).mat (tupleReduction X' _ (tS m hE' u st t₁)) ψ).map (algebraMap _ _) := by
  obtain ⟨E', _, hE', X', b, b1, b2, b3⟩ := hT.ram E X (m + 1) m.succ_pos
  choose u hu using fun σ => (b3 σ).symm
  obtain ⟨S, S1, -, -, -⟩ := hT.nice E' inferInstance
  have un : ∀ σ, Nice (u σ).val := fun σ => by
    have : ∀ s : Finset (Fin (m + 1)), ∀ r, Nice ((∏ i ∈ s, X'.ξ (b (σ, i))) * r) → Nice r := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => exact fun r hr => ih r (hT.div E' X' _ _ (by
          rwa [Finset.prod_insert ha, mul_assoc] at hr))
    exact this _ _ (hu σ ▸ nice_tensorAinfInclusion hE' (X.nice σ))
  let st' := stS b st
  let t' := unitAbsorbedTuple hE' u st t₁
  let t₂ := tS m hE' u st t₁
  have mat2 : X'.mat st' t₂ = (X.mat st t₁).map (tensorAinfInclusion hE').toRingHom := by
    have := tup_subdivision_eq_tup_Dm_prod m (fun i => (t' i).val) (fun i c => X'.ξ (b ((st i).1, c))) fun i => (st i).2
    rw [XiGeneratorFamily.mat, XiGeneratorFamily.mat, tupleProduct_map]
    refine Eq.trans ?_ (this.trans ?_)
    · congr 1; funext k
      induction k using Fin.cases <;> simp [t₂, tS, t', apply_ite Units.val]
    · simp only [tup, t', unitAbsorbedTuple, Fin.cons_zero, Fin.cons_succ, one_mul, Units.val_mul, partialDiagonalUnit_val, ← Matrix.mul_assoc,
        ← partialDiagonal_mul, hu, partialDiagonal_map]
      rfl
  have lam2 : lamOf n st' = fun σ' : Sg E' => lamOf n st (σ'.comp (IntermediateField.inclusion hE')) := by
    funext σ' l
    obtain ⟨⟨σ, c⟩, rfl⟩ := b.surjective σ'
    rw [(b1 σ c).1, lamOf, lamOf, card_filter_univ_eq_natCard, card_filter_univ_eq_natCard]
    refine Eq.trans (card_div' (m + 1) fun i c' => b ((st i).1, c') = b (σ, c) ∧ l.val < (st i).2) ?_
    rw [Finset.sum_eq_single c (fun c' _ hc => by simp [hc]) (by simp)]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  have q4 : IsAttachedToMatrix (lamOf n st') (X'.mat st' t₂) ρ := by rw [lam2, mat2]; exact hM.ext E E' hE' n _ _ ρ q3
  have nt' : ∀ i a c, Nice ((t' i).val a c) := fun i a c => by
    rw [← S1, show t' i = _ * _ from rfl, Units.val_mul, Matrix.mul_apply]
    refine sum_mem fun k _ => mul_mem ?_ ((S1 _).2 (nice_tensorAinfInclusion hE' (q1.1 i k c)))
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero, Units.val_one, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    | succ i =>
      rw [Fin.cons_succ, partialDiagonalUnit_val, Dm, Matrix.diagonal_apply]
      split_ifs; exacts [(S1 _).2 (un _), one_mem _, zero_mem _]
  have pt2 : X'.Pt st' t₂ := ⟨fun k a c => by
    induction k using Fin.cases with
    | zero => exact nt' _ _ _
    | succ k =>
      simp only [t₂, tS, Fin.cons_succ]
      split_ifs
      · exact nt' _ _ _
      · rw [← S1, Units.val_one, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _],
    q4.exact (hD _ (hN.fin E' inferInstance).1)⟩
  refine ⟨E', inferInstance, hE', X', b, u, fun σ i => (b1 σ i).2, b2.1, hu, pt2, q4, fun g hg ψ => ?_⟩
  have := hg (AlgHom.comp ψ (inc hE'))
  erw [mat_red] at this
  erw [mat_red, mat2]
  refine this.trans (congrArg _ ?_)
  ext i j; exact congrArg (algebraMap (Fl p) _) (reduction_tensorAinfInclusion hE' ψ _).symm
end
end PadicHodge
end
section

open scoped TensorProduct Matrix
open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
  {lam : Sg E → Fin n → ℕ}

structure Bas (p : ℕ) [Fact p.Prime] : Prop where
  c : T.Coord p
  M : T.Max p
  D : T.DRs p
  N : T.Nat p
  C : T.Cmp p
  L : T.L5 p
  R : T.Real p
  U : T.Unit p
  law : T.HodgeTateDeRhamProperties p

theorem inc_comp {E E' E'' : PadicCoeffField p} (h : E ≤ E') (h' : E' ≤ E'') :
    (inc h').comp (inc h) = inc (h.trans h') := rfl
theorem toAlgClosure_inclusion {E E' : PadicCoeffField p} (h : E ≤ E') (ρ : Γ p → GL (Fin n) (OE E)) :
    toL (fun g => Matrix.GeneralLinearGroup.map (inc h).toRingHom (ρ g)) = toL ρ := rfl
theorem isIntegralRepOn_toAlgClosure {E : PadicCoeffField p} (H) (ρ : Γ p → GL (Fin n) (OE E)) : IsIntegralRepOn H (toL ρ) :=
  fun g _ i j => ((ρ g).val i j).2.2
theorem crys_conj (hL : T.HodgeTateDeRhamProperties p) {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p))
    (ho : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H) (e : ∀ g ∈ H', ρ' g = X * ρ g * X⁻¹)
    (h : Crys H ρ) : Crys H' ρ' :=
  (hL.res n H H' ρ ρ' X 1 ho (by simpa using fun g hg => hle hg) (by simpa using e)).1 h
theorem rel_symm (hL : T.HodgeTateDeRhamProperties p) {ρ ρ' : LRep p n} (h : Rel ρ ρ') : Rel ρ' ρ := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
  refine .head ?_ ih
  rcases h with (⟨H, X, h1, h2, h3, h4⟩ | ⟨H, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩)
  · exact .inl ⟨H, X⁻¹, crys_conj hL X h1.1.1 le_rfl h4 h1, h3, h2, fun g hg => by
      rw [h4 g hg]; group⟩
  · exact .inr ⟨H, X, 𝒜, r, M, y, x, h1, h2, h3, h4, h5, h6, h8, h7⟩

theorem GalOn.mono {A : Type} [CommRing A] [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A} {δ : Dat lam o}
    {H H' : Subgroup (Γ p)} {ρ} (h : GalOn δ H ρ) (ho : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H) : GalOn δ H' ρ :=
  ⟨ho, fun a ha b hb => h.hom a (hle ha) b (hle hb), fun g hg => h.one g (hle hg),
    fun k => (h.cont k).imp fun _ hU => ⟨hU.1, fun g a b => hU.2 g a (hle b)⟩,
    fun g hg => h.inv g (hle hg), fun g hg => h.fixγ g (hle hg), fun g hg => h.fixE g (hle hg)⟩

theorem rel_of_eq (B : Bas p) {E' : PadicCoeffField p} (hE : FiniteDimensional ℚ_[p] E') {h : E ≤ E'}
    {δ δ' : Dat lam (inc h)} (h1 : δ'.A0 = δ.A0) (h2 : δ'.γ = δ.γ) {H H' ρ ρ'} (g1 : GalOn δ H ρ)
    (g2 : GalOn δ' H' ρ') : Rel (toL ρ) (toL ρ') := by
  have hA := (B.N.fin E' hE).1
  obtain ⟨c, c', k, e1, e2⟩ := (B.L _ E n lam _ δ hA).uq δ' h1 h2
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e3 : (((p : Qp p) ^ k)⁻¹ • c.map (OE E').val) * (((p : Qp p) ^ k)⁻¹ • c'.map (OE E').val) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, e1, smul_smul]
    ext i j
    by_cases hij : i = j <;> simp [hij, two_mul, pow_add, Matrix.one_apply]
    field_simp
  let X : GL (Fin n) (Qp p) := ⟨_, _, e3, mul_eq_one_comm.1 e3⟩
  have ho := g1.op.inter g2.op
  refine .single (.inl ⟨H ⊓ H', X, (B.R n E E' h lam δ _ ρ hE (g1.mono ho inf_le_left)).1,
    isIntegralRepOn_toAlgClosure _ _, isIntegralRepOn_toAlgClosure _ _, fun g hg => ?_⟩)
  have e4 : (ρ' g).val * c = c * (ρ g).val := by
    refine δ.galois_matrix_unique₂ (B.c _ hA) (B.M _ hA) g ?_
    have e5 := congrArg (·.map (mσ _ g).B) e2
    simp only [map_smul_one, Matrix.map_mul, map_pow, map_natCast, Matrix.map_map] at e5
    have e6 : ((mσ (OE E') g).B ∘ ((rB p _).comp (aR p (OE E')))) = (rB p _).comp (aR p (OE E')) := by
      funext y; simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, g1.inv g hg.1, ← e2, ← e6,
      ← e5, e6, Matrix.mul_smul, g2.inv g hg.2]
  rw [eq_mul_inv_iff_mul_eq]
  ext1
  change (ρ' g).val.map (OE E').val * (_ • c.map _) = (_ • c.map _) * (ρ g).val.map (OE E').val
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, e4]

theorem norm_of_dvd {E' : PadicCoeffField p} (k : ℕ) (a : OE E') (h : (p : OE E') ^ k ∣ a) :
    ‖(a : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ k := by
  obtain ⟨b, rfl⟩ := h
  push_cast
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) b.2.2

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
def ptR (S : Dom E A) (x : S.X) (ρ : Γ p → GL (Fin n) A) : Γ p → GL (Fin n) (OE (S.fld x)) :=
  fun g => Matrix.GeneralLinearGroup.map (S.pt x).toRingHom (ρ g)

theorem rel_fam (B : Bas p) (S : Dom E A) {δ : Dat lam S.o} {H ρ} (hg : GalOn δ H ρ) (x y : S.X) :
    Rel (toL (ptR S x ρ)) (toL (ptR S y ρ)) := by
  have k : ∀ g (m : ℕ) z i j, (p : A) ^ m ∣ ((ρ g).val - 1) i j →
      ‖((toL (ptR S z ρ) g).val - 1) i j‖ ≤ ‖(p : Qp p)‖ ^ m := fun g m z i j h => by
    have h' := map_dvd (S.pt z) h
    rw [map_pow, map_natCast] at h'
    have := norm_of_dvd m _ h'
    convert this using 2
    by_cases e : i = j <;> simp [e, toL, ptR]
  have hp : ‖(p : Qp p)‖ < 1 := by
    have := norm_p_lt (p := p)
    rwa [← PadicComplex.coe_natCast, PadicComplex.norm_extends] at this
  refine .single (.inr ⟨H, S.X, S.𝒜, fun z => toL (ptR S z ρ), fun γ => Finset.univ.val.map fun l =>
    (lam ((γ⁻¹ : Γ p).toAlgHom.comp E.val) l : ℤ), x, y, S.dom, S.closed,
    fun g _ i j => S.mem _, fun z g h i j => by simpa using k g 1 z i j (by simpa using hg.one g h i j),
    fun ε hε => ?_, fun z => ?_, rfl, rfl⟩)
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hp
    obtain ⟨U, h1, h2⟩ := hg.cont m
    exact ⟨U, h1, fun g a b z i j => (k g m z i j (h2 g a b i j)).trans hm.le⟩
  · obtain ⟨δ', -, h2⟩ := (B.L _ E n lam _ δ S.coef).map _ (S.pt z) _ (B.N.fin _ (S.fin z)).1 (S.pt_o z)
    obtain ⟨r1, r2, r3⟩ := B.R n E _ (S.le z) lam δ' H _ (S.fin z) (h2 H ρ hg)
    exact ⟨r1, r2, fun γ => r3 γ _ fun a => by simp⟩

def Dom.res {E' : PadicCoeffField p} (h : E ≤ E') (S : Dom E' A) : Dom E A :=
  { S with
    o := S.o.comp (inc h)
    le := fun x => h.trans (S.le x)
    pt_o := fun x => by rw [← AlgHom.comp_assoc, S.pt_o]; rfl }

theorem IsSmallInDeRham.mono (hD : T.DeRhamRingEmbedding p A) {κ κ' m m' : ℕ} {y} (h : IsSmallInDeRham p A κ' m' y) (h1 : κ ≤ κ')
    (h2 : m ≤ m') : IsSmallInDeRham p A κ m y :=
  (mem_GD_natCast_iff_SmD hD _ _ _).1 (GD_le_GD_of_le_of_le hD h1 (by exact_mod_cast h2) ((mem_GD_natCast_iff_SmD hD _ _ _).2 h))
theorem IsSmallInDeRham.map {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') {κ m y}
    (h : IsSmallInDeRham p A κ m y) : IsSmallInDeRham p A' κ m (xD x y) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨(mx x).R r, xD x d, by simp [xD_rD_eq_rD_mx, xD_xiD]⟩

theorem approx (B : Bas p) (hA : Coef p A) {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat lam o) (κ m : ℕ) :
    ∃ (δ' : Dat lam o) (H : _) (ρ : _), δ'.A0 = δ.A0 ∧
      (∀ i j, IsSmallInDeRham p A κ m ((δ'.γ.val - δ.γ.val) i j)) ∧ GalOn δ' H ρ := by
  obtain ⟨κ₀, m₀, h⟩ := (B.L _ E n lam _ δ hA).near
  choose y h1 h2 using fun i j => B.C.dens A hA (δ.γ.val i j) (max κ κ₀) (max m m₀)
  obtain ⟨δ', e1, e2⟩ := h (Matrix.of y) fun i j =>
    (h2 i j).mono (B.D A hA) (le_max_right _ _) (le_max_right _ _)
  obtain ⟨H, ρ, hg⟩ := (B.L _ E n lam _ δ' hA).gal (e2 ▸ h1)
  exact ⟨δ', H, ρ, e1, fun i j => e2 ▸ (h2 i j).mono (B.D A hA) (le_max_left _ _) (le_max_left _ _), hg⟩

theorem Over.eq {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] {x : A →ₐ[ℤ_[p]] A'}
    {o : OE E →ₐ[ℤ_[p]] A} {o' : OE E →ₐ[ℤ_[p]] A'} {δ₁ δ₂ : Dat lam o} {δ₁' δ₂' : Dat lam o'}
    (h1 : Over x δ₁ δ₁') (h2 : Over x δ₂ δ₂') (e : δ₁.A0 = δ₂.A0) : δ₁'.A0 = δ₂'.A0 :=
  Units.ext (by rw [h1.2.1, h2.2.1, e])
theorem Over.near {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] {x : A →ₐ[ℤ_[p]] A'}
    {o : OE E →ₐ[ℤ_[p]] A} {o' : OE E →ₐ[ℤ_[p]] A'} {δ₁ δ₂ : Dat lam o} {δ₁' δ₂' : Dat lam o'}
    (h1 : Over x δ₁ δ₁') (h2 : Over x δ₂ δ₂') {κ m}
    (e : ∀ i j, IsSmallInDeRham p A κ m ((δ₁.γ.val - δ₂.γ.val) i j)) (i j) :
    IsSmallInDeRham p A' κ m ((δ₁'.γ.val - δ₂'.γ.val) i j) := by
  rw [h1.2.2, h2.2.2]
  simpa using (e i j).map x

def Dom.sD (S : Dom E A) : BdRPlusWithCoefficients p A := coeffAinfToBdRPlus p A (aR p A S.s)
theorem Dom.sD_pt (S : Dom E A) (x) : xD (S.pt x) S.sD = coeffAinfToBdRPlus p _ (aR p _ (S.pt x S.s)) := by
  rw [Dom.sD, xD_rD_eq_rD_mx, Mor.morphism_map_coeff]; rfl

theorem interp (B : Bas p) {E' : PadicCoeffField p} (hE : FiniteDimensional ℚ_[p] E') {h : E ≤ E'}
    (δ : Dat lam (inc h)) : ∃ κ m, ∀ (δ₁ δ₂ : Dat lam (inc h)) H₁ H₂ ρ₁ ρ₂, δ₁.A0 = δ.A0 →
      δ₂.A0 = δ.A0 → (∀ i j, IsSmallInDeRham p _ κ m ((δ₁.γ.val - δ.γ.val) i j)) →
      (∀ i j, IsSmallInDeRham p _ κ m ((δ₂.γ.val - δ.γ.val) i j)) → GalOn δ₁ H₁ ρ₁ → GalOn δ₂ H₂ ρ₂ →
      Rel (toL ρ₁) (toL ρ₂) := by
  obtain ⟨A, _, _, S, -⟩ := B.U E' 1 hE (by simp) (by simp)
  have hA := (B.N.fin E' hE).1
  obtain ⟨δA, o1, -⟩ := (B.L _ E n lam _ δ hA).map A S.o (S.res h).o S.coef rfl
  obtain ⟨κ, m, hn⟩ := (B.L _ E n lam _ δA S.coef).near
  refine ⟨κ, m, fun δ₁ δ₂ H₁ H₂ ρ₁ ρ₂ a1 a2 n1 n2 g1 g2 => ?_⟩
  obtain ⟨δs, s1, s2⟩ := hn ((1 - S.sD) • δ₁.γ.val.map (xD S.o) + S.sD • δ₂.γ.val.map (xD S.o))
    fun i j => by
      obtain ⟨r, d, e⟩ := (n1 i j).map S.o
      obtain ⟨r', d', e'⟩ := (n2 i j).map S.o
      refine ⟨(1 - aR p A S.s) * r + aR p A S.s * r', (1 - S.sD) * d + S.sD * d', ?_⟩
      simp only [o1.2.2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, map_sub, map_add, map_mul, map_one, Dom.sD] at e e' ⊢
      linear_combination (1 - coeffAinfToBdRPlus p A (aR p A S.s)) * e + coeffAinfToBdRPlus p A (aR p A S.s) * e'
  obtain ⟨H, ρ, hg⟩ := (B.L _ E n lam _ δs S.coef).gal fun i j =>
    ⟨H₁ ⊓ H₂, g1.op.inter g2.op, fun g hg => by
      have b1 := congrFun (congrFun (g1.fixγ g hg.1) i) j
      have b2 := congrFun (congrFun (g2.fixγ g hg.2) i) j
      have b3 : gD A g S.sD = S.sD := by rw [Dom.sD, gD_rD_eq_rD_galois, Mor.morphism_map_coeff]; rfl
      simp only [Matrix.map_apply] at b1 b2
      simp [s2, b3, ← xD_gD_comm, b1, b2]⟩
  have key : ∀ (x : S.X) (δ' : Dat lam (inc h)) H' ρ', δ'.A0 = δ.A0 → GalOn δ' H' ρ' →
      δs.γ.val.map (xD (S.pt x)) = δ'.γ.val.map (xD (inc (S.le x))) →
      Rel (toL ρ') (toL (ptR (S.res h) x ρ)) := fun x δ' H' ρ' a g e => by
    have hx := (B.N.fin _ (S.fin x)).1
    obtain ⟨d1, b1, c1⟩ := (B.L _ E n lam _ δ' hA).map _ (inc (S.le x)) (inc (h.trans (S.le x))) hx rfl
    obtain ⟨d2, b2, c2⟩ := (B.L _ E n lam _ δs S.coef).map _ (S.pt x) (inc (h.trans (S.le x))) hx
      ((S.res h).pt_o x)
    refine rel_of_eq B (S.fin x) (Units.ext ?_) (Units.ext ?_) (c1 _ _ g) (c2 _ _ hg)
    · rw [b1.2.1, b2.2.1, s1, o1.2.1, a, Matrix.map_map, ← S.pt_o x]
      congr 1; funext y; exact mx_B_mx_B_eq_comp _ _ y
    · rw [b1.2.2, b2.2.2, e]
  refine ((key S.x0 δ₁ _ _ a1 g1 ?_).trans (rel_fam B (S.res h) hg S.x0 S.x1)).trans
    (rel_symm B.law (key S.x1 δ₂ _ _ a2 g2 ?_))
  · ext i j; simp [s2, S.sD_pt, S.s0, xD_xD_eq_comp, S.pt_o]
  · ext i j; simp [s2, S.sD_pt, S.s1, xD_xD_eq_comp, S.pt_o]
end
end PadicHodge
end
section

open scoped TensorProduct Matrix
open Ideal Polynomial

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
  {lam : Sg E → Fin n → ℕ} {E' : PadicCoeffField p} {h : E ≤ E'}

theorem IsAttachedToDatum.left {o : OE E →ₐ[ℤ_[p]] OE E'} {δ : Dat lam o} {ρ ρ'} (h1 : IsAttachedToDatum δ ρ) (h2 : Rel ρ' ρ) :
    IsAttachedToDatum δ ρ' := fun κ m => by
  obtain ⟨δ', H, r, a, b, c, d⟩ := h1 κ m
  exact ⟨δ', H, r, a, b, c, h2.trans d⟩
theorem IsAttachedToDatum.congr {o : OE E →ₐ[ℤ_[p]] OE E'} {δ δ' : Dat lam o} {ρ} (h1 : IsAttachedToDatum δ ρ) (a : δ'.A0 = δ.A0)
    (b : δ'.γ = δ.γ) : IsAttachedToDatum δ' ρ := fun κ m => by simpa only [a, b] using h1 κ m
theorem exists_isAttachedToDatum (B : Bas p) (hE : FiniteDimensional ℚ_[p] E') (δ : Dat lam (inc h)) : ∃ ρ, IsAttachedToDatum δ ρ := by
  have hA := (B.N.fin E' hE).1
  obtain ⟨κ₀, m₀, hi⟩ := interp B hE δ
  obtain ⟨δ₀, H₀, ρ₀, a0, n0, g0⟩ := approx B hA δ κ₀ m₀
  refine ⟨toL ρ₀, fun κ m => ?_⟩
  obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1⟩ := approx B hA δ (max κ κ₀) (max m m₀)
  exact ⟨δ₁, H₁, ρ₁, a1, fun i j => (n1 i j).mono (B.D _ hA) (le_max_left _ _) (le_max_left _ _), g1,
    hi _ _ _ _ _ _ a0 a1 n0
      (fun i j => (n1 i j).mono (B.D _ hA) (le_max_right _ _) (le_max_right _ _)) g0 g1⟩
theorem rel_of_isAttachedToDatum (B : Bas p) (hE : FiniteDimensional ℚ_[p] E') {δ : Dat lam (inc h)} {ρ ρ'}
    (h1 : IsAttachedToDatum δ ρ) (h2 : IsAttachedToDatum δ ρ') : Rel ρ ρ' := by
  obtain ⟨κ₀, m₀, hi⟩ := interp B hE δ
  obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1, r1⟩ := h1 κ₀ m₀
  obtain ⟨δ₂, H₂, ρ₂, a2, n2, g2, r2⟩ := h2 κ₀ m₀
  exact (r1.trans (hi _ _ _ _ _ _ a1 a2 n1 n2 g1 g2)).trans (rel_symm B.law r2)
theorem isAttachedToDatum_iff_of_extension (B : Bas p) {E'' : PadicCoeffField p} (h' : E' ≤ E'') (hE : FiniteDimensional ℚ_[p] E'')
    {δ : Dat lam (inc h)} {δ' : Dat lam (inc (h.trans h'))} (ho : Over (inc h') δ δ') (ρ) :
    IsAttachedToDatum δ ρ ↔ IsAttachedToDatum δ' ρ := by
  have hE' : FiniteDimensional ℚ_[p] E' :=
    Module.Finite.of_injective (IntermediateField.inclusion h').toLinearMap
      (IntermediateField.inclusion h').injective
  have fw : ∀ ρ, IsAttachedToDatum δ ρ → IsAttachedToDatum δ' ρ := fun ρ ha κ m => by
    obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1, r1⟩ := ha κ m
    obtain ⟨d, b, c⟩ := (B.L _ E n lam _ δ₁ (B.N.fin _ hE').1).map _ (inc h') (inc (h.trans h'))
      (B.N.fin _ hE).1 rfl
    exact ⟨d, H₁, _, b.eq ho a1, b.near ho n1, c _ _ g1, r1⟩
  refine ⟨fw ρ, fun ha => ?_⟩
  obtain ⟨ρ₀, h0⟩ := exists_isAttachedToDatum B hE' δ
  exact h0.left (rel_of_isAttachedToDatum B hE ha (fw _ h0))
theorem isAttachedToDatum_of_family (B : Bas p) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : Dom E A) (δ : Dat lam S.o)
    (x y : S.X) (δx : Dat lam (inc (S.le x))) (δy : Dat lam (inc (S.le y))) (ox : Over (S.pt x) δ δx)
    (oy : Over (S.pt y) δ δy) (ρ) (ha : IsAttachedToDatum δx ρ) : IsAttachedToDatum δy ρ := fun κ m => by
  obtain ⟨κ₀, m₀, hi⟩ := interp B (S.fin x) δx
  obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1⟩ := approx B S.coef δ (max κ κ₀) (max m m₀)
  obtain ⟨dx, bx, cx⟩ := (B.L _ E n lam _ δ₁ S.coef).map _ (S.pt x) _ (B.N.fin _ (S.fin x)).1 (S.pt_o x)
  obtain ⟨dy, by', cy⟩ := (B.L _ E n lam _ δ₁ S.coef).map _ (S.pt y) _ (B.N.fin _ (S.fin y)).1 (S.pt_o y)
  obtain ⟨δ₂, H₂, ρ₂, a2, n2, g2, r2⟩ := ha κ₀ m₀
  refine ⟨dy, H₁, _, by'.eq oy a1, by'.near oy fun i j =>
    (n1 i j).mono (B.D _ S.coef) (le_max_left _ _) (le_max_left _ _), cy _ _ g1,
    (r2.trans (hi _ _ _ _ _ _ a2 (bx.eq ox a1) n2 (bx.near ox fun i j =>
      (n1 i j).mono (B.D _ S.coef) (le_max_right _ _) (le_max_right _ _)) g2 (cx _ _ g1))).trans
      (rel_fam B S g1 x y)⟩

set_option maxHeartbeats 800000 in
theorem isAttachedToDatum_of_lattice (B : Bas p) (hE : FiniteDimensional ℚ_[p] E') (δ δ' : Dat lam (inc h))
    (u u' : GL (Fin n) (BdRPlusWithCoefficients p (OE E'))) (a : δ'.A0 = δ.A0) (b : δ'.γ = δ.γ * u)
    (c : Del lam (inc h) * u.val = u'.val * Del lam (inc h)) (ρ) (ha : IsAttachedToDatum δ ρ) : IsAttachedToDatum δ' ρ := by
  have hA := (B.N.fin E' hE).1
  let L : GL (Fin n) (BdRPlusWithCoefficients p (OE E')) → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E'))[X] :=
    fun v => (1 - X : (BdRPlusWithCoefficients p (OE E'))[X]) • (1 : Matrix _ _ _) + (X : (BdRPlusWithCoefficients p (OE E'))[X]) • v.val.map C
  have ev : ∀ {T : Type} [CommRing T] (f : BdRPlusWithCoefficients p (OE E') →+* T) (s : T) v,
      (L v).det.eval₂ f s = ((1 - s) • (1 : Matrix _ _ _) + s • v.val.map f).det := fun f s v => by
    rw [← coe_eval₂RingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases e : i = j <;> simp [L, e] <;> ring
  obtain ⟨A, _, _, S, hu⟩ := B.U E' ((L u).det * (L u').det) hE
    (by rw [eval_mul, eval, eval, ev, ev]; simp)
    (by rw [eval_mul, eval, eval, ev, ev]
        simp only [sub_self, zero_smul, one_smul, zero_add]
        exact (Matrix.isUnits_det_units u).mul (Matrix.isUnits_det_units u'))
  rw [eval₂_mul, ev, ev, IsUnit.mul_iff, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.isUnit_iff_isUnit_det] at hu
  obtain ⟨⟨w, hw⟩, w', hw'⟩ := hu
  obtain ⟨δA, o1, -⟩ := (B.L _ E n lam _ δ hA).map A S.o (S.res h).o S.coef rfl
  let δs : Dat lam (S.res h).o := { δA with
    γ := δA.γ * w
    M := δA.M * w'
    lat := by
      have := congrArg (·.map (xD S.o)) c
      simp only [Matrix.map_mul, Dat.map_xD_Del_eq_Del_comp] at this
      rw [Units.val_mul, ← Matrix.mul_assoc, δA.lat, Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        hw, hw', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      exact congrArg (fun Y => δA.M.val * (_ + _ • Y)) this }
  have key : ∀ (x : S.X) (δ₁ : Dat lam (inc h)), δ₁.A0 = δ.A0 →
      δs.γ.val.map (xD (S.pt x)) = δ₁.γ.val.map (xD (inc (S.le x))) →
      ∃ d, Over ((S.res h).pt x) δs d ∧ (IsAttachedToDatum δ₁ ρ ↔ IsAttachedToDatum (o := inc ((S.res h).le x)) d ρ) :=
    fun x δ₁ a e => by
    have hx := (B.N.fin _ (S.fin x)).1
    obtain ⟨d1, b1, -⟩ := (B.L _ E n lam _ δ₁ hA).map _ (inc (S.le x)) (inc (h.trans (S.le x))) hx rfl
    obtain ⟨d2, b2, -⟩ := (B.L _ E n lam _ δs S.coef).map _ (S.pt x) (inc (h.trans (S.le x))) hx
      ((S.res h).pt_o x)
    have e1 : d2.A0 = d1.A0 := Units.ext (by
      rw [b1.2.1, b2.2.1, a, ← S.pt_o x]
      change δA.A0.val.map _ = _
      rw [o1.2.1, Matrix.map_map]
      congr 1; funext y; exact mx_B_mx_B_eq_comp _ _ y)
    have e2 : d2.γ = d1.γ := Units.ext (by rw [b1.2.2, b2.2.2, e])
    exact ⟨d2, b2, (isAttachedToDatum_iff_of_extension B (S.le x) (S.fin x) b1 ρ).trans
      ⟨fun k => k.congr e1 e2, fun k => k.congr e1.symm e2.symm⟩⟩
  have pt : ∀ x, δs.γ.val.map (xD (S.pt x)) = δ.γ.val.map (xD (inc (S.le x))) *
      ((1 - xD (S.pt x) S.sD) • (1 : Matrix _ _ _) + xD (S.pt x) S.sD • u.val.map (xD (inc (S.le x)))) :=
    fun x => by
    change (δA.γ.val * w.val).map _ = _
    rw [Matrix.map_mul, o1.2.2, hw, ← S.pt_o x]
    congr 1
    · ext i j; exact xD_xD_eq_comp _ _ _
    · ext i j
      by_cases e : i = j <;> simp [e, xD_xD_eq_comp, Dom.sD]
  obtain ⟨d0, p0, q0⟩ := key S.x0 δ rfl (by rw [pt, S.sD_pt, S.s0]; simp)
  obtain ⟨d1, p1, q1⟩ := key S.x1 δ' a (by
    rw [pt, S.sD_pt, S.s1, b, Units.val_mul, Matrix.map_mul, map_one, map_one, sub_self, zero_smul,
      one_smul, zero_add])
  exact q1.2 (isAttachedToDatum_of_family B (S.res h) δs _ _ d0 d1 p0 p1 ρ (q0.1 ha))

theorem isAttachedToDatum_of_basis_change (B : Bas p) (hF : T.FundamentalExactSequenceAllCoeffs p) (hE : FiniteDimensional ℚ_[p] E') (δ δ' : Dat lam (inc h))
    (c : GL (Fin n) (BmaxPlusWithCoefficients p (OE E'))) (sm : ∀ i j, Smooth (fun g => (mσ _ g).B) (c.val i j))
    (e1 : c.val * δ'.A0.val = δ.A0.val * c.val.map (mφ p _).B)
    (e2 : c.val.map (iota p _) * δ'.γ.val = δ.γ.val) (ρ) (ha : IsAttachedToDatum δ ρ) : IsAttachedToDatum δ' ρ := fun κ m => by
  have hA := (B.N.fin E' hE).1
  have hD := B.D _ hA
  let S := ab (B.M _ hA) hD (hF _ hA)
  let c' := Matrix.GeneralLinearGroup.map (ιH hD) c
  have hc : c'.val = c.val.map (iota p _) := by rw [← ιH_eq hD]; rfl
  obtain ⟨b, hb⟩ := Ab.exists_hasEntriesInLattice (S := S) κ c'⁻¹.val
  obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1, r1⟩ := ha κ (m - b).toNat
  obtain ⟨U, u1, u2⟩ := smoothM _ _ sm
  let δ₂ : Dat lam (inc h) :=
    { P := δ₁.P * c.val
      Q := c⁻¹.val * δ₁.Q
      c := δ₁.c
      PQ := by rw [Matrix.mul_assoc, Units.mul_inv_cancel_left, δ₁.PQ]
      A0 := δ'.A0
      phi := by rw [Matrix.map_mul, δ₁.phi, Matrix.mul_assoc, Matrix.mul_assoc, e1, a1]
      sm := δ'.sm
      γ := c'⁻¹ * δ₁.γ
      M := δ₁.M
      lat := by
        rw [← δ₁.lat, ← ιH_eq hD, Matrix.map_mul, Units.val_mul, Matrix.mul_assoc]
        exact congrArg _ (Units.mul_inv_cancel_left c' _) }
  have g2 := g1.mono (g1.op.inter u1) (inf_le_left (b := U))
  refine ⟨δ₂, H₁ ⊓ U, ρ₁, rfl, fun i j => ?_, ⟨g2.op, g2.hom, g2.one, g2.cont, fun g hg => ?_,
    fun g hg => ?_, g2.fixE⟩, r1⟩
  · have : δ₂.γ.val - δ'.γ.val = c'⁻¹.val * (δ₁.γ.val - δ.γ.val) := by
      rw [← e2, ← hc, Matrix.mul_sub, Units.inv_mul_cancel_left]; rfl
    rw [this, ← mem_GD_natCast_iff_SmD hD]
    exact (hb.mul (S := S) fun i j => (mem_GD_natCast_iff_SmD hD _ _ _).2 (n1 i j)).mono le_rfl (by omega) i j
  · change _ * (δ₁.P * c.val).map _ = δ₁.P * c.val
    rw [Matrix.map_mul, ← Matrix.mul_assoc, g2.inv g hg, u2 g hg.2]
  · have f1 : c'.val.map (gD _ g) = c'.val := by
      rw [hc]
      conv_rhs => rw [← u2 g hg.2]
      ext i j; exact (hD.iota_σ g _).symm
    have : c'.val * δ₂.γ.val = δ₁.γ.val := Units.mul_inv_cancel_left c' _
    refine (Units.mul_right_inj c').1 ?_
    rw [this, ← g2.fixγ g hg, ← this, Matrix.map_mul, f1]

theorem attachedRepresentationLaws_of_Bas_FS (B : Bas p) (hF : T.FundamentalExactSequenceAllCoeffs p) : T.AttachedRepresentationLaws p where
  symm _ _ _ := rel_symm B.law
  ex _ _ _ _ _ _ δ hE := ⟨exists_isAttachedToDatum B hE δ, fun _ _ => rel_of_isAttachedToDatum B hE,
    fun H ρ g _ _ => ⟨δ, H, ρ, rfl, fun _ _ => ⟨0, 0, by simp⟩, g, .refl⟩,
    isAttachedToDatum_of_lattice B hE δ, isAttachedToDatum_of_basis_change B hF hE δ⟩
  fam _ _ _ _ _ _ _ := isAttachedToDatum_of_family B
  ext _ _ _ _ _ h' _ _ _ _ hE := isAttachedToDatum_iff_of_extension B h' hE
end
end PadicHodge
end
section

open scoped Matrix Classical

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem norm_algebraMap_padicInt_eq (a : ℤ_[p]) : ‖algebraMap ℤ_[p] (Qp p) a‖ = ‖a‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  exact PadicAlgCl.norm_extends p _
theorem norm_eps (g : Γ p) (c : ℤ) : ‖((epsL g ^ c : (Qp p)ˣ) : Qp p)‖ = 1 := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, show ‖(epsL g : Qp p)‖ = 1 from
    (norm_algebraMap_padicInt_eq _).trans (PadicInt.norm_units _), one_zpow]
theorem eps_near (c : ℤ) (ε : ℝ) (hε : 0 < ε) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, ‖((epsL g ^ c : (Qp p)ˣ) : Qp p) - 1‖ ≤ ε := by
  have h1 : Continuous fun g : Γ p => ((cyclotomicCharacter (Qp p) p g.toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) :=
    Units.continuous_val.comp ((cyclotomicCharacter.continuous p ℚ_[p] (Qp p)).zpow c)
  have h2 := h1.continuousAt (x := 1) (Metric.closedBall_mem_nhds _ hε)
  obtain ⟨K, hK, h3⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h2
  refine ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fun g hg => ?_⟩
  have h4 := h3 hg
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, ← norm_algebraMap_padicInt_eq,
    show (1 : Γ p).toRingEquiv = 1 from rfl] at h4
  rw [epsL, ← map_zpow]
  simpa [-Units.val_zpow_eq_zpow_val, -map_zpow] using h4
def twL (c : ℤ) (ρ : LRep p n) : LRep p n := fun g =>
  Units.map (algebraMap (Qp p) (Matrix (Fin n) (Fin n) (Qp p))).toMonoidHom (epsL g ^ c) * ρ g
theorem tateTwist_val (c : ℤ) (ρ : LRep p n) (g) :
    (twL c ρ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val := scalarUnit_mul_val _ _
theorem tateTwist_neg_tateTwist (c : ℤ) (ρ : LRep p n) : twL (-c) (twL c ρ) = ρ := by
  funext g; simp [twL, ← mul_assoc, ← map_mul]
theorem IsIntegralRepOn.tw {H} {ρ : LRep p n} (h : IsIntegralRepOn H ρ) (c : ℤ) : IsIntegralRepOn H (twL c ρ) := fun g hg i j => by
  rw [tateTwist_val, Matrix.smul_apply, norm_smul, norm_eps, one_mul]; exact h g hg i j
theorem tateTwist_diagonal (c : ℤ) (χ : Fin n → Γ p → (Qp p)ˣ) :
    twL c (dgL χ) = dgL fun l g => epsL g ^ c * χ l g := by
  funext g; ext1
  rw [tateTwist_val]; simp [dgL, ← Matrix.diagonal_smul]
theorem tw_near (c : ℤ) {ρ : LRep p n} {g} {ε : ℝ} (h1 : ‖((epsL g ^ c : (Qp p)ˣ) : Qp p) - 1‖ ≤ ε)
    {i j} (h2 : ‖((ρ g).val - 1) i j‖ ≤ ε) : ‖((twL c ρ g).val - 1) i j‖ ≤ ε := by
  have : ((twL c ρ g).val - 1) i j = ((epsL g ^ c : (Qp p)ˣ) : Qp p) * ((ρ g).val - 1) i j +
      (((epsL g ^ c : (Qp p)ˣ) : Qp p) - 1) * (1 : Matrix (Fin n) (Fin n) (Qp p)) i j := by
    simp only [tateTwist_val, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rwa [norm_mul, norm_eps, one_mul]
  · rw [Matrix.one_apply]
    split_ifs
    · rwa [mul_one]
    · simpa using (norm_nonneg _).trans h1

theorem Rel.tw (hL : T.HodgeTateDeRhamProperties p) (c : ℤ) {ρ ρ' : LRep p n} (h : Rel ρ ρ') : Rel (twL c ρ) (twL c ρ') := by
  induction h with
  | refl => exact .refl
  | @tail a b _ h ih =>
  refine ih.tail ?_
  rcases h with (⟨H, X, h1, h2, h3, h4⟩ | ⟨H, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, rfl, rfl⟩)
  · refine .inl ⟨H, X, (hL.twist n H a _ c fun g _ => tateTwist_val c a g).1 h1, h2.tw c, h3.tw c,
      fun g hg => Units.ext ?_⟩
    simp only [tateTwist_val, h4 g hg, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul]
  · have hp : (0 : ℝ) < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    obtain ⟨U, u1, u2⟩ := eps_near (p := p) c _ hp
    have ho : IsOpen ((H ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := (h6 x).1.1.1.inter u1
    refine .inr ⟨H ⊓ U, X, 𝒜, fun z => twL c (r z), fun γ => (M γ).map (· - c), x, y, h1, h2,
      fun g hg i j => ?_, fun z g hg i j => tw_near c (u2 g hg.2) (h4 z g hg.1 i j), fun ε hε => ?_,
      fun z => ?_, rfl, rfl⟩
    · convert 𝒜.smul_mem (h3 g hg.1 i j) ((epsL g ^ c : (Qp p)ˣ) : Qp p) using 1
      funext z
      simp [tateTwist_val, Algebra.smul_def, PadicComplex.coe_eq]
    · obtain ⟨V, v1, v2⟩ := h5 ε hε
      obtain ⟨V', w1, w2⟩ := eps_near (p := p) c _ hε
      exact ⟨V ⊓ V', v1.inter w1, fun g a b z i j => tw_near c (w2 g a.2) (v2 g a.1 b.1 z i j)⟩
    · obtain ⟨k1, k2, k3⟩ := h6 z
      have R := hL.res n H (H ⊓ U) (r z) (r z) 1 1 ho (by simp; exact fun _ h _ => h) (by simp)
      have Tw := hL.twist n (H ⊓ U) (r z) _ c fun g _ => tateTwist_val c (r z) g
      refine ⟨Tw.1 (R.1 k1), Tw.2.2.1 (R.2.2.1 k2), fun γ i => ?_⟩
      rw [Tw.2.2.2, ← ((R.2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ k2)).2 γ (M γ)).1 (by simpa using k3 γ) (i + c),
        ← Multiset.count_map_eq_count' (· - c) _ (sub_left_injective) (i + c), add_sub_cancel_right]

theorem weights_bdd (hL : T.HodgeTateDeRhamProperties p) {H} {ρ : LRep p n} (h : Crys H ρ) : ∃ c : ℕ, ∀ γ (i : ℤ),
    Module.finrank (Qp p) (HodgeTateSpace H ρ γ i) ≠ 0 → -c ≤ i ∧ i ≤ c := by
  choose M _ hM using (hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ h)).2
  have : Finite (Γ p ⧸ H) := H.quotient_finite_of_isOpen h.1.1
  obtain ⟨c, hc⟩ := (Set.finite_range fun q : Γ p ⧸ H => ((M q.out).map Int.natAbs).sum).bddAbove
  refine ⟨c, fun γ i hi => ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul H γ
  rw [← hL.dep n H ρ γ g g.2, ← hg, ← hM, Multiset.count_ne_zero] at hi
  have := (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Int.natAbs hi)).trans (hc ⟨_, rfl⟩)
  omega

theorem localPotDiagonalizable_of_bounded (h0 : T.LocalPotDiagonalizableBounded p) (hL : T.HodgeTateDeRhamProperties p) : T.LocalPotDiagonalizable p := by
  intro n H ρ h1 h2
  obtain ⟨c, hc⟩ := weights_bdd hL h1
  have Tw := hL.twist n H ρ _ (-c) fun g _ => tateTwist_val (-c) ρ g
  obtain ⟨χ, H', k1, k2, k3⟩ := h0 n (2 * c) H _ (Tw.1 h1) (h2.tw _) fun γ i hi => by
    rw [Tw.2.2.2] at hi
    have := hc γ _ hi
    omega
  have := k3.tw hL (- -c)
  rw [tateTwist_neg_tateTwist, tateTwist_diagonal] at this
  refine ⟨_, H', ?_, ?_, this⟩ <;> rw [← tateTwist_diagonal]
  exacts [(hL.twist n H' _ _ _ fun g _ => tateTwist_val _ _ g).1 k1, k2.tw _]
end
end PadicHodge
end
section

open scoped TensorProduct Matrix Classical

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ}

theorem zero_le_tiltNorm (x : Fl p) : 0 ≤ nF x := norm_nonneg _
theorem tiltNorm_apply_le_one (hF : T.TiltProperties p) (x : Fl p) : nF x ≤ 1 := by
  simpa [nF] using (hF.dvd 1 x).1 (one_dvd x)
theorem tiltNorm_map_pow (x : Fl p) (k : ℕ) : nF (x ^ k) = nF x ^ k := by simp [nF]
theorem exists_dvd_pFlat_pow (hF : T.TiltProperties p) {d : Fl p} (hd : d ≠ 0) : ∃ N, d ∣ pb p ^ N := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (lt_of_le_of_ne (zero_le_tiltNorm d) (mt (hF.zero d).1 hd ∘ Eq.symm)) (tiltNorm_pFlat_lt_one₂ hF)
  exact ⟨N, (hF.dvd _ _).2 (by rw [tiltNorm_map_pow]; exact hN.le)⟩
theorem pb_ne_zero_of_Fl1 (hF : T.TiltProperties p) : pb p ≠ 0 := fun h => by
  have := hF.pb
  rw [h, show (0 : Fl p).untilt = 0 from Perfection.teichmuller_zero] at this
  exact p_ne_zero (p := p) (by simpa using congrArg Subtype.val this.symm)
theorem clear_den (hF : T.TiltProperties p) {ι : Type} [Finite ι] (g : ι → Cfl p) :
    ∃ (N : ℕ) (G : ι → Fl p), ∀ i, algebraMap _ _ (G i) = algebraMap (Fl p) (Cfl p) (pb p) ^ N * g i := by
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Fl p)) g
  obtain ⟨N, c, hc⟩ := exists_dvd_pFlat_pow hF (nonZeroDivisors.ne_zero hd)
  choose G hG using h
  exact ⟨N, fun i => c * G i, fun i => by
    rw [← map_pow, hc, map_mul, hG, map_mul, Algebra.smul_def]; ring⟩
theorem tiltNorm_sum_le (hF : T.TiltProperties p) {ι : Type} (s : Finset ι) (f : ι → Fl p) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ i, nF (f i) ≤ m) : nF (∑ i ∈ s, f i) ≤ m := by
  induction s using Finset.induction with
  | empty => rwa [Finset.sum_empty, (hF.zero 0).2 rfl]
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hF.add _ _).trans (max_le (h a) ih)

theorem sol_int (hF : T.TiltProperties p) {J : Type} [Finite J] (prev : J → J) (hs : Function.Surjective prev)
    (g : J → Matrix (Fin n) (Fin n) (Cfl p)) (a : J → Matrix (Fin n) (Fin n) (Fl p))
    (e : ∀ ψ i j, g (prev ψ) i j ^ p = (g ψ * (a ψ).map (algebraMap (Fl p) (Cfl p))) i j) :
    ∃ G : J → Matrix (Fin n) (Fin n) (Fl p), ∀ ψ, (G ψ).map (algebraMap _ _) = g ψ := by
  obtain ⟨N, G, hG⟩ := clear_den hF fun x : J × Fin n × Fin n => g x.1 x.2.1 x.2.2
  have inj := IsFractionRing.injective (Fl p) (Cfl p)
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  have key : ∀ x, pb p ^ N ∣ G x := by
    intro x
    have : Nonempty (J × Fin n × Fin n) := ⟨x⟩
    obtain ⟨⟨ψ', i, j⟩, hm⟩ := Finite.exists_max fun x => nF (G x)
    obtain ⟨ψ, rfl⟩ := hs ψ'
    refine (hF.dvd _ _).2 ((hm x).trans ?_)
    have e1 : G (prev ψ, i, j) ^ p = (pb p ^ N) ^ q * ∑ k, G (ψ, i, k) * a ψ k j := inj (by
      rw [map_pow, hG, mul_pow, e, Matrix.mul_apply]
      simp only [map_mul, map_pow, map_sum, hG, Matrix.map_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show ∀ y : Cfl p, y ^ p = y ^ q * y from fun y => by rw [← pow_succ, ← hq]]; ring)
    have e2 := congrArg nF e1
    rw [hF.mul, tiltNorm_map_pow, tiltNorm_map_pow] at e2
    have e3 := tiltNorm_sum_le hF Finset.univ (fun k => G (ψ, i, k) * a ψ k j) (zero_le_tiltNorm (G (prev ψ, i, j)))
      fun k => by
        rw [hF.mul]; exact (mul_le_of_le_one_right (zero_le_tiltNorm _) (tiltNorm_apply_le_one hF _)).trans (hm _)
    by_contra hlt
    rw [not_le] at hlt
    have h0 := (zero_le_tiltNorm _).trans_lt hlt
    have hq0 : q ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    have h1 := pow_lt_pow_left₀ hlt (zero_le_tiltNorm _) hq0
    have h2 : nF (G (prev ψ, i, j)) ^ p = nF (G (prev ψ, i, j)) ^ q * nF (G (prev ψ, i, j)) := by
      rw [← pow_succ, ← hq]
    have h3 := mul_le_mul_of_nonneg_left e3 (pow_nonneg (zero_le_tiltNorm (pb p ^ N)) q)
    nlinarith
  choose G' hG' using key
  refine ⟨fun ψ => Matrix.of fun i j => G' (ψ, i, j), fun ψ => Matrix.ext fun i j => ?_⟩
  have := hG (ψ, i, j)
  rw [hG', map_mul, map_pow] at this
  exact mul_left_cancel₀ (pow_ne_zero _ ((map_ne_zero_iff _ inj).2 (pb_ne_zero_of_Fl1 hF))) this

theorem frobeniusInvComponent_surjective : Function.Surjective (frobeniusInvComponent : SpecialFibreComponents E → SpecialFibreComponents E) := fun ψ =>
  ⟨⟨(frobenius (Fl p) p).comp ψ.toRingHom, fun a => by simpa using frob_alg a⟩,
    AlgHom.ext fun a => (frobeniusEquiv (Fl p) p).symm_apply_apply _⟩
theorem tensorAinfMap_frobenius {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (r : IntegersTensorAinf E) :
    (mφ p A).R (toR o r) = toR o (coeffTensorMap _ φA r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [toR, coeffTensorMap, Mor.R_tmul, mφ, mx]
  | add a b ha hb => simp only [map_add, ha, hb]
theorem tensorAinfMap_id (r : IntegersTensorAinf E) : toR (AlgHom.id ℤ_[p] (OE E)) r = algebraMap _ _ r := mx_id_R_apply _
theorem unif_dvd {ϖ : OE E} (h : IsUnif E ϖ) : ϖ ∣ p ∧ ∃ k, (p : OE E) ∣ ϖ ^ k := by
  have dv : ∀ a b : OE E, (a : Qp p) ≠ 0 → ‖(b : Qp p)‖ ≤ ‖(a : Qp p)‖ → a ∣ b := fun a b ha hb =>
    ⟨⟨b / a, div_mem b.2.1 a.2.1, by rwa [norm_div, div_le_one (norm_pos_iff.2 ha)]⟩,
      Subtype.ext (mul_div_cancel₀ _ ha).symm⟩
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : ‖(p : Qp p)‖ < 1 := by
    have := norm_p_lt (p := p)
    rwa [← PadicComplex.coe_natCast, PadicComplex.norm_extends] at this
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hp) h.2.2.1
  exact ⟨dv _ _ h.2.1 (by simpa using h.2.2.2 p (natCast_mem E p) hp1),
    k, dv _ _ (by simpa using hp) (by simpa using hk.le)⟩

theorem exists_frobenius_trivialization_matrix (hF : T.TiltProperties p) (hN : T.Nat p) (hT : T.CoeffAinfFacts p) (hZ : T.FrobeniusMatrixLifting p) {h : ℕ}
    (𝒜 ℬ : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))
    (e : 𝒜 * ℬ = ((1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ h)) • (1 : Matrix _ _ _))
    (g : SpecialFibreComponents E → GL (Fin n) (Cfl p)) (hg : ∀ ψ i j, (g (frobeniusInvComponent ψ)).val i j ^ p =
      ((g ψ).val * (𝒜.map (red ψ)).map (algebraMap (Fl p) (Cfl p))) i j) :
    ∃ Z Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E)), Z.map (mφ p _).R = Z * 𝒜.map (algebraMap _ _) ∧
      Z * Y = iR p (OE E) (mu1 p) ^ h • (1 : Matrix (Fin n) (Fin n) _) := by
  have := hT.fin E inferInstance
  obtain ⟨hA, -, ϖ', hϖ⟩ := hN.fin E inferInstance
  let ϖ : OE E := ⟨ϖ', hϖ.1, hϖ.2.2.1.le⟩
  have inj := IsFractionRing.injective (Fl p) (Cfl p)
  obtain ⟨G, hG⟩ := sol_int hF frobeniusInvComponent frobeniusInvComponent_surjective (fun ψ => (g ψ).val) _ hg
  obtain ⟨N, G', hG'⟩ := clear_den hF fun x : SpecialFibreComponents E × Fin n × Fin n => (g x.1)⁻¹.val x.2.1 x.2.2
  choose Z _ hZ' using fun i j => hT.surj E inferInstance fun ψ => G ψ i j
  choose Y _ hY using fun i j => hT.surj E inferInstance fun ψ => G' (ψ, i, j)
  have dv : ∀ r : IntegersTensorAinf E, (∀ ψ, algebraMap _ (Cfl p) (red ψ r) = 0) →
      aR p _ ϖ ∣ algebraMap _ (AinfWithCoefficients p (OE E)) r := fun r hr =>
    map_dvd (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E))) ((hT.ker E inferInstance ϖ r hϖ).1 fun ψ =>
      inj (by rw [hr, map_zero]))
  have gG : ∀ ψ i j, algebraMap _ _ (G ψ i j) = (g ψ).val i j := fun ψ i j =>
    congrFun (congrFun (hG ψ) i) j
  obtain ⟨Z₁, Y₁, h1, h2, -⟩ := hZ _ hA n h N ϖ (𝒜.map (algebraMap _ _)) (ℬ.map (algebraMap _ _))
    ((Matrix.of Z).map (algebraMap _ _)) ((Matrix.of Y).map (algebraMap _ _)) (unif_dvd hϖ).1
    (unif_dvd hϖ).2 (by
      rw [← Matrix.map_mul, e, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), ← map_pow]; rfl)
    (fun i j => by
      convert dv (coeffTensorMap _ φA (Z i j) - (Matrix.of Z * 𝒜) i j) fun ψ => ?_ using 1
      · simp [← tensorAinfMap_id, tensorAinfMap_frobenius, Matrix.mul_apply]
      · simp [hT.red_φ, hZ', gG, hg, Matrix.mul_apply])
    (fun i j => by
      convert dv ((Matrix.of Z * Matrix.of Y) i j - ((1 : OE E) ⊗ₜ tm (pb p)) ^ N *
        (1 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) i j) fun ψ => ?_ using 1
      · rw [map_sub, map_mul, map_pow, ← Matrix.map_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, Matrix.one_apply, apply_ite (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E))), map_one, map_zero]
        rfl
      · have := congrFun (congrFun (g ψ).mul_inv i) j
        rw [Matrix.mul_apply] at this
        simp only [Matrix.mul_apply, map_sub, map_sum, map_mul, map_pow, Matrix.of_apply, hZ', hY, gG,
          hG', mul_left_comm ((g ψ).val _ _), ← Finset.mul_sum, this]
        by_cases hij : i = j <;> simp [hij, red, Matrix.one_apply])
  exact ⟨Z₁, Y₁, h1, h2⟩

theorem att_of_isDatOf_of_isDatOf (B : Bas p) (hW : T.Dwork p) {E' : PadicCoeffField p} (hE : FiniteDimensional ℚ_[p] E') {h : E ≤ E'}
    {lam : Sg E → Fin n → ℕ} {𝒜} (hb : IsNiceBreuilKisinFargues 𝒜) {δ δ' : Dat lam (inc h)} (h1 : IsDatOf 𝒜 δ)
    (h2 : IsDatOf 𝒜 δ') {ρ} (ha : IsAttachedToDatum δ ρ) : IsAttachedToDatum δ' ρ := by
  obtain ⟨hn, -, -, ℬ, k, -, -, e⟩ := hb
  obtain ⟨X, H, a1, a2, a3⟩ := h1
  obtain ⟨X', H', b1, b2, b3⟩ := h2
  obtain rfl := (hW _ (B.N.fin _ hE).1 n k 𝒜 ℬ hn e).1.unique a1 b1
  refine isAttachedToDatum_of_lattice B hE δ δ' (δ.γ⁻¹ * δ'.γ) (H⁻¹ * H') (Units.ext (b2.trans a2.symm)) (by group) ?_ ρ ha
  rw [Units.val_mul H⁻¹, Matrix.mul_assoc, ← b3, Units.eq_inv_mul_iff_mul_eq, ← Matrix.mul_assoc, ← a3,
    Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel_left]

variable (E) in
def cmp (hC : T.Cmp p) : (Sg E → BdRPlus p) ≃+* BdRPlusWithCoefficients p (OE E) :=
  RingEquiv.ofBijective
    ({ toFun := fun b => ∑ σ, eS E σ * jD p _ (b σ)
       map_one' := by simpa using (hC.idem E).1.complete
       map_mul' := fun a b => by simpa using (idem_mul (hC.idem E).1 _ _).symm
       map_zero' := by simp
       map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib] } : (Sg E → BdRPlus p) →+* _)
    (hC.bij E)
theorem cmp_apply (hC : T.Cmp p) (b : Sg E → BdRPlus p) : cmp E hC b = ∑ σ, eS E σ * jD p _ (b σ) := rfl
theorem cmp_const (hC : T.Cmp p) (b : BdRPlus p) : cmp E hC (fun _ => b) = jD p _ b := by
  rw [cmp_apply, ← Finset.sum_mul, (hC.idem E).1.complete, one_mul]
theorem cmp_coef (hC : T.Cmp p) (a : OE E) :
    cmp E hC (fun σ => algClosureToBdRPlus p (σ ⟨a, a.2.1⟩)) = coeffAinfToBdRPlus p _ (aR p _ a) := by
  rw [cmp_apply, ← one_mul (coeffAinfToBdRPlus p _ _), ← (hC.idem E).1.complete, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ => by rw [mul_comm, ← (hC.idem E).2, mul_comm]
theorem cmp_single (hC : T.Cmp p) (σ : Sg E) : cmp E hC (Pi.single σ 1) = eS E σ := by
  rw [cmp_apply, Finset.sum_eq_single σ (fun τ _ h => by simp [h]) (by simp)]; simp
theorem gD_cmp_eq_cmp_galois (hC : T.Cmp p) (g : Γ p) (hg : ∀ (σ : Sg E) a, g (σ a) = σ a) (b : Sg E → BdRPlus p) :
    gD _ g (cmp E hC b) = cmp E hC fun σ => σDp g (b σ) := by
  simp only [cmp_apply, map_sum, map_mul, hC.fix E g _ (hg _), hC.jσ]
theorem Del_cmp (hC : T.Cmp p) (lam : Sg E → Fin n → ℕ) : Del lam (AlgHom.id ℤ_[p] (OE E)) =
    Matrix.diagonal fun l => cmp E hC fun σ => aD p (xi p) ^ lam σ l := by
  simp only [Del, cmp_apply, xD_id_apply, map_pow, jD_aD_eq_rD_iR, xiD]
end
end PadicHodge
end
section

open scoped TensorProduct Matrix Classical

namespace PadicHodge.Mv
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] {A' : Type} [CommRing A'] [Algebra ℤ_[p] A']
  {lam : Sg E → Fin n → ℕ}

theorem mx_R_comm_mPi_R (hA : T.Ai p) (x : A →ₐ[ℤ_[p]] A') (y) :
    (mx x).R ((mπ p A).R y) = (mπ p A').R ((mx x).R y) := by
  rw [mπ_eq hA, mπ_eq hA]
  exact (Mor.sq _ (mx x) (mx x) _ (fun _ => rfl) (fun _ => rfl)).1 y
theorem πR_φR (hA : T.Ai p) (y) : (mπ p A).R ((mφ p A).R y) = (mφ p A).R ((mπ p A).R y) := by
  rw [mπ_eq hA]
  exact (Mor.sq (mφ p A) ⟨AlgHom.id _ _, piA p, hA.pi⟩ ⟨AlgHom.id _ _, piA p, hA.pi⟩ (mφ p A) (fun _ => rfl)
    (fun _ => WittVector.ext fun _ => map_pow (pi0 p) _ _)).1 y
theorem mx_R_iR_eq_iR (x : A →ₐ[ℤ_[p]] A') (b) : (mx x).R (iR p A b) = iR p A' b := Mor.morphism_map_ainf _ _

theorem isNiceWithCoefficients_map (hA : T.Ai p) (x : A →ₐ[ℤ_[p]] A') {r} (h : IsNiceWithCoefficients r) : IsNiceWithCoefficients ((mx x).R r) := by
  obtain ⟨⟨y, h1, h2⟩, U, h3, h4⟩ := h
  refine ⟨⟨y, h1, ?_⟩, U, h3, fun g hg => ?_⟩
  · simpa only [mx_R_iR_eq_iR, map_sub, mx_R_comm_mPi_R hA] using map_dvd (mx x).R h2
  · simpa only [mx_R_comm_galois, mx_R_comm_mPi_R hA] using congrArg (mx x).R (h4 g hg)
theorem isNiceBreuilKisinFargues_map (hA : T.Ai p) (x : A →ₐ[ℤ_[p]] A') {𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (h : IsNiceBreuilKisinFargues 𝒜) :
    IsNiceBreuilKisinFargues (𝒜.map (mx x).R) := by
  obtain ⟨h0, Z, Y, ℬ, k, h1, h2, h3⟩ := h
  refine ⟨fun i j => isNiceWithCoefficients_map hA x (h0 i j), Z.map (mx x).R, Y.map (mx x).R, ℬ.map (mx x).R, k,
    ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, ← h1]; ext i j; exact (mx_R_comm_frobenius x _).symm
  · rw [← Matrix.map_mul, h2, map_smul_one, map_pow, mx_R_iR_eq_iR, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, h3, map_smul_one, map_pow, mx_R_iR_eq_iR, Matrix.map_one _ (map_zero _) (map_one _)]

theorem datOf_map (hA : T.Ai p) (hN : T.Nat p) (c : Coef p A) (c' : Coef p A') (x : A →ₐ[ℤ_[p]] A')
    {o : OE E →ₐ[ℤ_[p]] A} {o' : OE E →ₐ[ℤ_[p]] A'} (e : x.comp o = o') {δ : Dat lam o} {δ' : Dat lam o'}
    {𝒜} (h : IsDatOf 𝒜 δ) (ov : Over x δ δ') : IsDatOf (𝒜.map (mx x).R) δ' := by
  obtain ⟨X, H, ⟨⟨y, y1, y2⟩, a1⟩, a2, a3⟩ := h
  have k1 : (𝒜.map (mx x).R).map ((rB p A').comp ((mφ p A').R.comp (mπ p A').R)) =
      (𝒜.map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R))).map (mx x).B := by
    ext i j; simp [Mor.morphism_map_toBmax, mx_R_comm_frobenius, mx_R_comm_mPi_R hA]
  refine ⟨Matrix.GeneralLinearGroup.map (mx x).B X, Matrix.GeneralLinearGroup.map (xD x) H,
    ⟨⟨y, y1, fun i j => ?_⟩, ?_⟩, by rw [ov.2.1, a2, k1], ?_⟩
  · have := map_dvd (mx x).B (y2 i j)
    rw [Mor.morphism_map_toBmax, mx_R_iR_eq_iR] at this
    convert this using 1
    by_cases e : i = j <;> simp [e]
  · have := congrArg (·.map (mx x).B) a1
    simp only [Matrix.map_mul] at this
    rw [k1]
    refine this.trans ?_
    congr 1 <;> ext i j
    · simp [Mor.morphism_map_toBmax, mx_R_comm_frobenius]
    · simp [coeffMap_frobenius_comm]
  · have := congrArg (·.map (xD x)) a3
    simp only [Matrix.map_mul, Dat.map_xD_Del_eq_Del_comp, e] at this
    rw [ov.2.2]
    refine Eq.trans ?_ this
    congr 2 <;> ext i j
    · simp [xD_rD_eq_rD_mx]
    · exact hN.iota_x A A' x c c' _

variable (B : Bas p) (hF : T.TiltProperties p) (hA : T.Ai p)
include B hF hA
theorem attB_iff_att_of_isDatOf {E' : PadicCoeffField p} (hE : FiniteDimensional ℚ_[p] E') (h : E ≤ E')
    {𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)} (bk : IsNiceBreuilKisinFargues (𝒜.map (algebraMap _ (AinfWithCoefficients p (OE E)))))
    (ex : Exact lam (AlgHom.id ℤ_[p] (OE E)) (𝒜.map (algebraMap _ _))) {δ' : Dat lam (inc h)}
    (d : IsDatOf (𝒜.map (toR (inc h))) δ') (ρ) : IsAttachedToMatrix lam 𝒜 ρ ↔ IsAttachedToDatum δ' ρ := by
  have c := (B.N.fin E inferInstance).1
  have c' := (B.N.fin E' hE).1
  have key : ∀ δ : Dat lam (AlgHom.id ℤ_[p] (OE E)), IsDatOf (𝒜.map (algebraMap _ _)) δ →
      (IsAttachedToDatum δ ρ ↔ IsAttachedToDatum δ' ρ) := fun δ hδ => by
    obtain ⟨δ₁, o1, -⟩ := (B.L _ E n lam _ δ c).map _ (inc h) (inc h) c' rfl
    have d1 := datOf_map hA B.N c c' (inc h) rfl hδ o1
    have b1 := isNiceBreuilKisinFargues_map hA (inc h) bk
    exact (isAttachedToDatum_iff_of_extension B (h := le_refl E) h hE o1 ρ).trans
      ⟨att_of_isDatOf_of_isDatOf B (dwork hF hA B.M) hE b1 d1 d, att_of_isDatOf_of_isDatOf B (dwork hF hA B.M) hE b1 d d1⟩
  obtain ⟨δ, hδ⟩ := mkDat hF hA B.M B.D _ E n lam _ _ c bk ex
  exact ⟨fun ⟨δ, h1, h2⟩ => (key δ h1).1 h2, fun h => ⟨δ, hδ, (key δ hδ).2 h⟩⟩

omit hF in
theorem ext (E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (ρ)
    (ha : IsAttachedToMatrix lam 𝒜 ρ) :
    IsAttachedToMatrix (fun σ' : Sg E' => lam (σ'.comp (IntermediateField.inclusion h))) (𝒜.map (tensorAinfInclusion h)) ρ := by
  obtain ⟨δ, d, a⟩ := ha
  have c := (B.N.fin E inferInstance).1
  have c' := (B.N.fin E' inferInstance).1
  obtain ⟨δ₁, o1, -⟩ := (B.L _ E n lam _ δ c).map _ (inc h) (inc h) c' rfl
  have d1 := datOf_map hA B.N c c' (inc h) rfl d o1
  have a1 := (isAttachedToDatum_iff_of_extension B (h := le_refl E) h inferInstance o1 ρ).1 a
  have e : Del lam (inc h) = Del (fun σ' : Sg E' => lam (σ'.comp (IntermediateField.inclusion h)))
      (AlgHom.id ℤ_[p] (OE E')) := by
    simp only [Del, xD_id_apply, B.C.ext E E' h, Finset.sum_mul]
    congr 1; funext l
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ' _ => by simp
  let t : Dat lam (inc h) → Dat (fun σ' : Sg E' => lam (σ'.comp (IntermediateField.inclusion h)))
      (AlgHom.id ℤ_[p] (OE E')) := fun δ => { δ with lat := e ▸ δ.lat }
  refine ⟨t δ₁, ?_, fun κ m => ?_⟩
  · have : (𝒜.map (tensorAinfInclusion h)).map (algebraMap _ (AinfWithCoefficients p (OE E'))) =
        (𝒜.map (algebraMap _ _)).map (mx (inc h)).R := by
      ext i j
      simp only [Matrix.map_apply]
      induction 𝒜 i j using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => exact (Mor.R_tmul (mx (inc h)) a b).symm
      | add a b ha hb => simp only [map_add, ha, hb]
    obtain ⟨X, H, x1, x2, x3⟩ := d1
    exact ⟨X, H, this ▸ x1, this ▸ x2, by rw [this, ← e]; exact x3⟩
  · obtain ⟨δ', H, r, b1, b2, g, b4⟩ := a1 κ m
    obtain ⟨U, u1, u2⟩ := exists_open_subgroup_fix_embeddings E'
    have g2 := g.mono (g.op.inter u1) (inf_le_left (b := U))
    exact ⟨t δ', H ⊓ U, r, b1, b2, ⟨g2.op, g2.hom, g2.one, g2.cont, g2.inv, g2.fixγ,
      fun g hg => u2 g hg.2⟩, b4⟩

theorem exists_isAttachedToDatum_frobenius_conj (hFS : T.FundamentalExactSequenceAllCoeffs p) {𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E))} (c : GL (Fin n) (AinfWithCoefficients p (OE E)))
    (hc : ∀ i j, IsNiceWithCoefficients (c.val i j)) {δ : Dat lam (AlgHom.id ℤ_[p] (OE E))} (d : IsDatOf 𝒜 δ) {ρ}
    (a : IsAttachedToDatum δ ρ) : ∃ δ' : Dat lam (AlgHom.id ℤ_[p] (OE E)),
      IsDatOf (c⁻¹.val * 𝒜 * c.val.map (mφ p _).R) δ' ∧ IsAttachedToDatum δ' ρ := by
  obtain ⟨X, H, ⟨⟨y, y1, y2⟩, a1⟩, a2, a3⟩ := d
  have hD := B.D _ (B.N.fin E inferInstance).1
  let f0 := (rB p (OE E)).comp ((mφ p _).R.comp (mπ p _).R)
  let f1 := (rB p (OE E)).comp (mφ p _).R
  let G := fun {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') =>
    Matrix.GeneralLinearGroup.map (n := Fin n) f
  let c0 := G f0 c
  let c1 := G f1 c
  let φ := (mφ p (OE E)).B
  let ι := ιH hD
  have hι : ∀ Y : GL (Fin n) (BmaxPlusWithCoefficients p (OE E)), Y.val.map (iota p _) = (G ι Y).val := fun Y => by
    rw [← ιH_eq hD]; rfl
  have s0 : ∀ i j, Smooth (fun g => (mσ _ g).B) (c0.val i j) := fun i j => by
    obtain ⟨U, h1, h2⟩ := (hc i j).2
    refine ⟨U, h1, fun g hg => ?_⟩
    change (mσ _ g).B (rB p _ ((mφ p _).R ((mπ p _).R _))) = rB p _ ((mφ p _).R ((mπ p _).R _))
    rw [Mor.morphism_map_toBmax, σR_φR]
    exact congrArg _ (congrArg _ (h2 g hg))
  obtain ⟨U, u1, u2⟩ := smoothM _ _ s0
  obtain ⟨V, v1, v2⟩ := smoothM _ _ δ.sm
  have k0 : (c⁻¹.val * 𝒜 * c.val.map (mφ p _).R).map f0 = c0⁻¹.val * 𝒜.map f0 * (G φ c0).val := by
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 1; ext i j; simp [f0, G, c0, φ, Mor.morphism_map_toBmax, πR_φR hA]
  have k1 : (c⁻¹.val * 𝒜 * c.val.map (mφ p _).R).map f1 = c1⁻¹.val * 𝒜.map f1 * (G φ c1).val := by
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 1; ext i j; simp [f1, G, c1, φ, Mor.morphism_map_toBmax]
  have k2 : (c⁻¹.val * 𝒜 * c.val.map (mφ p _).R).map (coeffAinfToBdRPlus p _) =
      (G (coeffAinfToBdRPlus p _) c)⁻¹.val * 𝒜.map (coeffAinfToBdRPlus p _) * (G ι c1).val := by
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 1; ext i j; simp [f1, G, c1, ι, deRhamEmbedding_toBmax]
  let δ' : Dat lam (AlgHom.id ℤ_[p] (OE E)) :=
    { P := δ.P * c0.val
      Q := c0⁻¹.val * δ.Q
      c := δ.c
      PQ := by rw [Matrix.mul_assoc, Units.mul_inv_cancel_left, δ.PQ]
      A0 := c0⁻¹ * δ.A0 * G φ c0
      phi := by
        rw [Matrix.map_mul, δ.phi, mul_assoc c0⁻¹, Units.val_mul c0⁻¹, Matrix.mul_assoc δ.P c0.val,
          Units.mul_inv_cancel_left, Matrix.mul_assoc]; rfl
      sm := fun i j => ⟨U ⊓ V, u1.inter v1, fun g hg => by
        have e0 : G (mσ _ g).B c0 = c0 := Units.ext (u2 g hg.1)
        have e1 : G (mσ _ g).B δ.A0 = δ.A0 := Units.ext (v2 g hg.2)
        have e2 : G (mσ _ g).B (G φ c0) = G φ (G (mσ _ g).B c0) :=
          Units.ext (Matrix.ext fun i j => σB_φB g _)
        have : G (mσ _ g).B (c0⁻¹ * δ.A0 * G φ c0) = c0⁻¹ * δ.A0 * G φ c0 := by
          rw [map_mul, map_mul, map_inv, e2, e0, e1]
        exact congrArg (fun Y : GL (Fin n) _ => Y.val i j) this⟩
      γ := (G ι c0)⁻¹ * δ.γ
      M := δ.M
      lat := by
        rw [← δ.lat, ← ιH_eq hD, Matrix.map_mul, Units.val_mul, Matrix.mul_assoc]
        exact congrArg _ (Units.mul_inv_cancel_left (G ι c0) _) }
  refine ⟨δ', ⟨c1⁻¹ * X * c0, (G (coeffAinfToBdRPlus p _) c)⁻¹ * H, ⟨?_, ?_⟩, ?_, ?_⟩,
    isAttachedToDatum_of_basis_change B hFS (h := le_refl E) inferInstance δ δ' c0 s0 ?_ ?_ ρ a⟩
  · choose x hx1 hx2 using fun ij : Fin n × Fin n => (hc ij.1 ij.2).1
    obtain ⟨z, z1, z2⟩ := exists_common_divisor_nF_lt_one hF x hx1
    obtain ⟨w, w1, w2⟩ := exists_common_divisor_nF_lt_one hF ![y, z] (by simp [Fin.forall_fin_two, y1, z1])
    have t1 : ∀ k, tx (OE E) w ∣ tx (OE E) (![y, z] k) := fun k =>
      map_dvd _ (map_dvd _ (map_dvd (WittVector.teichmuller p) (w2 k)))
    have hab : ∀ i j, tx (OE E) z ∣ (c1.val - c0.val) i j := fun i j => by
      have := map_dvd f1
        ((map_dvd (iR p _) (map_dvd (WittVector.teichmuller p) (z2 (i, j)))).trans (hx2 (i, j)))
      rw [RingHom.comp_apply, ← Mor.morphism_map_toBmax, map_sub] at this
      exact (frobenius_teichmuller_bmax (A := OE E) z ▸ dvd_pow_self _ (Fact.out : p.Prime).ne_zero).trans this
    refine ⟨w, w1, fun i j => ?_⟩
    have : (c1⁻¹ * X * c0).val - 1 = c1⁻¹.val * ((X.val - 1) * c0.val - (c1.val - c0.val)) := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [this, Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_left ?_ _
    rw [Matrix.sub_apply, Matrix.mul_apply]
    exact dvd_sub (Finset.dvd_sum fun l _ => ((t1 0).trans (y2 k l)).mul_right _) ((t1 1).trans (hab k j))
  · change _ * Matrix.map _ f0 = Matrix.map _ f1 * (G φ _).val
    change _ * Matrix.map _ f0 = Matrix.map _ f1 * (G φ _).val at a1
    rw [k0, k1, map_mul, map_mul, map_inv]
    simp only [Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]
    rw [← Matrix.mul_assoc X.val, a1, Matrix.mul_assoc]
  · change _ = Matrix.map _ f0
    rw [k0, ← a2]; rfl
  · rw [k2, hι, map_mul, map_mul, map_inv, Units.val_mul _ H, Matrix.mul_assoc _ H.val, ← a3, hι]
    simp only [δ', Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]
  · simp only [δ', Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]; rfl
  · rw [hι]; exact Units.mul_inv_cancel_left (G ι c0) _

theorem conj (hFS : T.FundamentalExactSequenceAllCoeffs p) (hT : T.CoeffAinfFacts p) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (c : GL (Fin n) (IntegersTensorAinf E))
    (hc : ∀ i j, Nice (c.val i j)) (ρ) (ha : IsAttachedToMatrix lam 𝒜 ρ) :
    IsAttachedToMatrix lam (c⁻¹.val * 𝒜 * c.val.map (coeffTensorMap _ φA)) ρ := by
  obtain ⟨δ, d, a⟩ := ha
  obtain ⟨S, s1, -, -, s2⟩ := hT.nice E inferInstance
  obtain ⟨δ', d', a'⟩ := exists_isAttachedToDatum_frobenius_conj B hF hA hFS (Matrix.GeneralLinearGroup.map (algebraMap _ _) c)
    (fun i j => (congrArg IsNiceWithCoefficients (tensorAinfMap_id (c.val i j))).mp (s2 _ ((s1 _).2 (hc i j)) _ (AlgHom.id _ _))) d a
  refine ⟨δ', ?_, a'⟩
  convert d' using 1
  rw [Matrix.map_mul, Matrix.map_mul]
  refine congrArg₂ _ rfl (Matrix.ext fun i j => ?_)
  simp [← tensorAinfMap_id, tensorAinfMap_frobenius]

end
end PadicHodge.Mv
end
section

open scoped TensorProduct Matrix Classical
open Polynomial

namespace PadicHodge.Mv
noncomputable section

theorem int_of_span {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field K] [Algebra V K]
    [IsFractionRing V K] {q : ℕ} (hq : 2 ≤ q) {s : Set K} (hs : s.Finite)
    (h : ∀ x ∈ s, x ^ q ∈ Submodule.span V s) : ∀ x ∈ s, ∃ a, algebraMap V K a = x := by
  intro x hx
  let v := ValuationRing.valuation V K
  have iv : ∀ y, v y ≤ 1 ↔ ∃ a, algebraMap V K a = y := fun y => ValuationRing.mem_integer_iff V K y
  obtain ⟨y, hy, m⟩ := Set.exists_max_image s v hs ⟨x, hx⟩
  have : ∀ z ∈ Submodule.span V s, v z ≤ v y := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz => exact m z hz
    | zero => simp
    | add a b _ _ ha hb => exact (v.map_add a b).trans (max_le ha hb)
    | smul c a _ ha =>
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((iv _).2 ⟨c, rfl⟩)).trans ha
  refine (iv x).1 ((m x hx).trans (not_lt.1 fun h1 => ?_))
  have h2 := this _ (h y hy)
  rw [map_pow] at h2
  exact (lt_self_pow₀ h1 hq).not_ge h2

theorem tup_mem_submonoid {T : Type} [CommRing T] {n N : ℕ} (M : Submonoid (Matrix (Fin n) (Fin n) T))
    {h : Fin (N + 1) → _} {D : Fin N → _} (a : ∀ i, h i ∈ M) (b : ∀ i, D i ∈ M) : tup h D ∈ M :=
  mul_mem (a 0) (list_prod_mem fun x hx => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact mul_mem (b i) (a _))
def entM {T : Type} [CommRing T] (n : ℕ) (S : Subring T) : Submonoid (Matrix (Fin n) (Fin n) T) where
  carrier := {X | ∀ i j, X i j ∈ S}
  one_mem' i j := by rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  mul_mem' a b i j := by rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (a i k) (b k j)
def dvM {T : Type} [CommRing T] (n : ℕ) (c : T) : Submonoid (Matrix (Fin n) (Fin n) T) where
  carrier := {X | ∃ (k : ℕ) (Y : Matrix (Fin n) (Fin n) T), X * Y = c ^ k • (1 : Matrix _ _ _)}
  one_mem' := ⟨0, 1, by simp⟩
  mul_mem' := by
    rintro X X' ⟨k, Y, a⟩ ⟨k', Y', b⟩
    exact ⟨k' + k, Y' * Y, by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X', b, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, a,
        smul_smul, pow_add]⟩
theorem Dm_mem_dvM_of_dvd {T : Type} [CommRing T] (n : ℕ) {c d : T} (h : d ∣ c) (a) : Dm n d a ∈ dvM n c := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨1, Matrix.diagonal fun l => if l.val < a then e else d * e, ?_⟩
  rw [Dm, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  congr 1; funext l; by_cases h : l.val < a <;> simp [h]
theorem mem_divisibility_set_of_isUnit {T : Type} [CommRing T] (n : ℕ) (c : T) {X} (h : IsUnit X) : X ∈ dvM n c :=
  let ⟨Y, e⟩ := h.exists_right_inv; ⟨0, Y, by simpa using e⟩

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n N : ℕ}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] {A' : Type} [CommRing A'] [Algebra ℤ_[p] A']

theorem polynomial_solution_integral (hF : T.TiltProperties p) {J : Type} [Finite J] (prev : J → J) (hs : Function.Surjective prev)
    (φ : Cfl p →+* Cfl p) (hφ : ∀ x, φ x = x ^ p)
    (g : J → Matrix (Fin n) (Fin n) (Cfl p)[X]) (a : J → Matrix (Fin n) (Fin n) (Fl p)[X])
    (e : ∀ ψ, (g (prev ψ)).map (mapRingHom φ) = g ψ * (a ψ).map (mapRingHom (algebraMap _ _))) :
    ∃ G : J → Fin n → Fin n → (Fl p)[X], ∀ ψ i j, (G ψ i j).map (algebraMap _ _) = g ψ i j := by
  have := valRing hF
  let s : Set (Cfl p) := {x | ∃ ψ i j k, x = (g ψ i j).coeff k}
  have hs' : s.Finite := by
    refine (Set.finite_iUnion fun x : J × Fin n × Fin n =>
      ((g x.1 x.2.1 x.2.2).coeffs.finite_toSet.insert 0)).subset ?_
    rintro _ ⟨ψ, i, j, k, rfl⟩
    refine Set.mem_iUnion.2 ⟨(ψ, i, j), ?_⟩
    by_cases h : (g ψ i j).coeff k = 0
    · exact .inl h
    · exact .inr (coeff_mem_coeffs h)
  have key := int_of_span (V := Fl p) (Fact.out : p.Prime).two_le hs' (by
    rintro _ ⟨ψ, i, j, k, rfl⟩
    obtain ⟨ψ, rfl⟩ := hs ψ
    have := congrArg (coeff · k) (congrFun (congrFun (e ψ) i) j)
    simp only [Matrix.map_apply, coe_mapRingHom, coeff_map, hφ, Matrix.mul_apply, finsetSum_coeff,
      coeff_mul] at this
    rw [this]
    refine sum_mem fun l _ => sum_mem fun u _ => ?_
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, _, _, rfl⟩))
  choose G hG using fun ψ i j => (mem_lifts (f := algebraMap (Fl p) (Cfl p)) (g ψ i j)).1
    ((lifts_iff_coeff_lifts _).2 fun k => key _ ⟨ψ, i, j, k, rfl⟩)
  exact ⟨G, hG⟩

theorem exists_clear_denominators_polynomial (hF : T.TiltProperties p) {ι : Type} [Finite ι] (g : ι → (Cfl p)[X]) :
    ∃ (N : ℕ) (G : ι → (Fl p)[X]), ∀ i, (G i).map (algebraMap _ _) =
      C (algebraMap (Fl p) (Cfl p) (pb p)) ^ N * g i := by
  obtain ⟨N, G, h⟩ := clear_den hF fun x : Σ i, (g i).support => (g x.1).coeff x.2
  choose G hG using fun i => (mem_lifts (f := algebraMap (Fl p) (Cfl p))
    (C (algebraMap (Fl p) (Cfl p) (pb p)) ^ N * g i)).1 ((lifts_iff_coeff_lifts _).2 fun k => by
      rw [← C_pow, coeff_C_mul]
      by_cases hk : k ∈ (g i).support
      · exact ⟨_, h ⟨i, k, hk⟩⟩
      · exact ⟨0, by rw [notMem_support_iff.1 hk, mul_zero, map_zero]⟩)
  exact ⟨N, G, hG⟩

variable (E) in
def NicePolynomialSubring : Subring (IntegersTensorAinf E)[X] := Subring.closure (insert X (C '' {r | Nice r}))
theorem X_mem_nicePolynomialSubring : X ∈ NicePolynomialSubring E := Subring.subset_closure (.inl rfl)
theorem C_mem_nicePolynomialSubring {r : IntegersTensorAinf E} (h : Nice r) : C r ∈ NicePolynomialSubring E := Subring.subset_closure (.inr ⟨r, h, rfl⟩)
theorem exists_nicePolynomial_lift (hT : T.CoeffAinfFacts p) (b : SpecialFibreComponents E → (Fl p)[X]) :
    ∃ r ∈ NicePolynomialSubring E, ∀ ψ : SpecialFibreComponents E, r.map (red ψ).toRingHom = b ψ := by
  have := hT.fin E inferInstance
  obtain ⟨D, hD⟩ := (Set.finite_range fun ψ => (b ψ).natDegree).bddAbove
  choose r h1 h2 using fun k => hT.surj E inferInstance fun ψ => (b ψ).coeff k
  refine ⟨∑ k ∈ Finset.range (D + 1), C (r k) * X ^ k,
    sum_mem fun k _ => mul_mem (C_mem_nicePolynomialSubring (h1 k)) (pow_mem X_mem_nicePolynomialSubring _), fun ψ => ?_⟩
  rw [as_sum_range' (b ψ) (D + 1) (Nat.lt_succ_of_le (hD ⟨ψ, rfl⟩))]
  simp [Polynomial.map_sum, h2, C_mul_X_pow_eq_monomial]
theorem nice_eval_of_mem_nicePolynomialSubring (hT : T.CoeffAinfFacts p) {r} (h : r ∈ NicePolynomialSubring E) {c} (hc : Nice c) : Nice (r.eval c) := by
  obtain ⟨S, s1, -⟩ := hT.nice E inferInstance
  refine (s1 _).1 (show r ∈ S.toSubring.comap (evalRingHom c) from (Subring.closure_le.2 ?_) h)
  rintro _ (rfl | ⟨r, h, rfl⟩) <;> simpa [s1]
theorem liftX2 (hT : T.CoeffAinfFacts p) (b : SpecialFibreComponents E → (Fl p)[X]) {r₀ r₁} (n0 : Nice r₀) (n1 : Nice r₁)
    (e0 : ∀ ψ : SpecialFibreComponents E, (b ψ).eval 0 = red ψ r₀) (e1 : ∀ ψ : SpecialFibreComponents E, (b ψ).eval 1 = red ψ r₁) :
    ∃ r ∈ NicePolynomialSubring E, (∀ ψ : SpecialFibreComponents E, r.map (red ψ).toRingHom = b ψ) ∧ r.eval 0 = r₀ ∧ r.eval 1 = r₁ := by
  obtain ⟨r, h1, h2⟩ := exists_nicePolynomial_lift hT b
  obtain ⟨S, s1, -⟩ := hT.nice E inferInstance
  refine ⟨r + (1 - X) * (C r₀ - C (r.eval 0)) + X * (C r₁ - C (r.eval 1)), add_mem (add_mem h1
    (mul_mem (sub_mem (one_mem _) X_mem_nicePolynomialSubring) (sub_mem (C_mem_nicePolynomialSubring n0) (C_mem_nicePolynomialSubring (nice_eval_of_mem_nicePolynomialSubring hT h1 ((s1 _).1 (zero_mem _)))))))
    (mul_mem X_mem_nicePolynomialSubring (sub_mem (C_mem_nicePolynomialSubring n1) (C_mem_nicePolynomialSubring (nice_eval_of_mem_nicePolynomialSubring hT h1 ((s1 _).1 (one_mem _)))))), fun ψ => ?_,
    by simp, by simp⟩
  have a0 := eval_map_apply (p := r) (red ψ).toRingHom 0
  have a1 := eval_map_apply (p := r) (red ψ).toRingHom 1
  rw [h2, map_zero, e0] at a0
  rw [h2, map_one, e1] at a1
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_C, h2, ← a0, ← a1]
  simp

def evX (o : OE E →ₐ[ℤ_[p]] A) (s : A) : (IntegersTensorAinf E)[X] →+* AinfWithCoefficients p A := eval₂RingHom (toR o) (aR p A s)
variable (o : OE E →ₐ[ℤ_[p]] A) (s : A)
theorem evalAtCoeff_C (r) : evX o s (C r) = toR o r := eval₂_C _ _
theorem evalAtCoeff_X : evX o s X = aR p A s := eval₂_X _ _
theorem evalAtCoeff_sub (a b) : evX o s (a - b) = evX o s a - evX o s b := map_sub (evX o s) a b
theorem isNiceWithCoefficients_evalAtCoeff (hT : T.CoeffAinfFacts p) {r} (h : r ∈ NicePolynomialSubring E) : IsNiceWithCoefficients (evX o s r) := by
  obtain ⟨S, s1, -, -, s2⟩ := hT.nice E inferInstance
  obtain ⟨S', t1, t2⟩ := hT.niceR A
  refine (t1 _).1 (show r ∈ S'.comap (evX o s) from (Subring.closure_le.2 ?_) h)
  rintro _ (rfl | ⟨r, h, rfl⟩)
  · simpa [evalAtCoeff_X] using t2 s
  · simpa [evalAtCoeff_C, t1] using s2 r ((s1 _).2 h) A o
theorem evalAtCoeff_frobenius (r) : (mφ p A).R (evX o s r) = evX o s (r.map (coeffTensorMap _ φA).toRingHom) :=
  RingHom.congr_fun (Polynomial.ringHom_ext (f := (mφ p A).R.comp (evX o s))
    (g := (evX o s).comp (mapRingHom (coeffTensorMap _ φA).toRingHom)) (fun a => by simp [evalAtCoeff_C, tensorAinfMap_frobenius])
    (by simp [evalAtCoeff_X, Mor.morphism_map_coeff, mφ])) r
theorem coeffMap_evalAtCoeff (x : A →ₐ[ℤ_[p]] A') (c : IntegersTensorAinf E) (e : toR (x.comp o) c = aR p A' (x s)) (r) :
    (mx x).R (evX o s r) = toR (x.comp o) (r.eval c) :=
  RingHom.congr_fun (Polynomial.ringHom_ext (f := (mx x).R.comp (evX o s))
    (g := (toR (x.comp o)).comp (evalRingHom c)) (fun a => by simp [evalAtCoeff_C, toR, mx_R_mx_R_eq_comp])
    (by simp [evalAtCoeff_X, Mor.morphism_map_coeff, mx, e])) r
theorem uniformizer_dvd_evalAtCoeff (hT : T.CoeffAinfFacts p) {ϖ : OE E} (h : IsUnif E ϖ) {r : (IntegersTensorAinf E)[X]}
    (e : ∀ ψ : SpecialFibreComponents E, r.map (red ψ).toRingHom = 0) : aR p A (o ϖ) ∣ evX o s r := by
  have := _root_.map_dvd (evX o s) ((C_dvd_iff_dvd_coeff (algebraMap _ _ ϖ) r).2 fun k =>
    (hT.ker E inferInstance ϖ _ h).1 fun ψ => by simpa using congrArg (coeff · k) (e ψ))
  rwa [evalAtCoeff_C, show toR o (algebraMap _ _ ϖ) = aR p A (o ϖ) from Mor.morphism_map_coeff _ _] at this

theorem breuilKisinFargues_map_eval (hF : T.TiltProperties p) (hN : T.Nat p) (hT : T.CoeffAinfFacts p) (hZ : T.FrobeniusMatrixLifting p) (hA : Coef p A)
    (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)[X]) (hn : ∀ i j, 𝒜 i j ∈ NicePolynomialSubring E)
    (hd : 𝒜.map (evX o s) ∈ dvM n (iR p A (xi p))) (φ : Cfl p →+* Cfl p) (hφ : ∀ x, φ x = x ^ p)
    (g : SpecialFibreComponents E → GL (Fin n) (Cfl p)[X]) (hg : ∀ ψ : SpecialFibreComponents E, (g (frobeniusInvComponent ψ)).val.map (mapRingHom φ) = (g ψ).val *
      (𝒜.map (mapRingHom (red ψ).toRingHom)).map (mapRingHom (algebraMap _ _))) :
    IsNiceBreuilKisinFargues (𝒜.map (evX o s)) := by
  have := hT.fin E inferInstance
  obtain ⟨-, -, ϖ', hϖ⟩ := hN.fin E inferInstance
  let ϖ : OE E := ⟨ϖ', hϖ.1, hϖ.2.2.1.le⟩
  have inj := Polynomial.map_injective _ (IsFractionRing.injective (Fl p) (Cfl p))
  obtain ⟨h, ℬ, e⟩ := hd
  obtain ⟨G, hG⟩ := polynomial_solution_integral hF frobeniusInvComponent frobeniusInvComponent_surjective φ hφ (fun ψ => (g ψ).val) _ hg
  obtain ⟨N, G', hG'⟩ := exists_clear_denominators_polynomial hF fun x : SpecialFibreComponents E × Fin n × Fin n => (g x.1)⁻¹.val x.2.1 x.2.2
  choose Z _ hZ' using fun i j => exists_nicePolynomial_lift hT fun ψ => G ψ i j
  choose Y _ hY using fun i j => exists_nicePolynomial_lift hT fun ψ => G' (ψ, i, j)
  obtain ⟨u1, k, u2⟩ := unif_dvd (ϖ := ϖ) hϖ
  obtain ⟨Z₁, Y₁, h1, h2, -⟩ := hZ _ hA n h N (o ϖ) _ ℬ ((Matrix.of Z).map (evX o s))
    ((Matrix.of Y).map (evX o s)) (by simpa using _root_.map_dvd o u1) ⟨k, by simpa using _root_.map_dvd o u2⟩ e
    (fun i j => by
      convert uniformizer_dvd_evalAtCoeff o s hT (ϖ := ϖ) hϖ
        (r := (Z i j).map (coeffTensorMap _ φA).toRingHom - (Matrix.of Z * 𝒜) i j) fun ψ => inj ?_ using 1
      · rw [evalAtCoeff_sub]; simp [evalAtCoeff_frobenius, Matrix.mul_apply]
      · have e1 : ((Z i j).map (coeffTensorMap _ φA).toRingHom).map (red ψ).toRingHom =
            (G (frobeniusInvComponent ψ) i j).map (frobenius _ p) := by
          rw [← hZ']; ext k; simp [hT.red_φ, frobenius_def]
        have e2 : ((G (frobeniusInvComponent ψ) i j).map (frobenius _ p)).map (algebraMap _ (Cfl p)) =
            ((g (frobeniusInvComponent ψ)).val i j).map φ := by
          rw [← hG]; ext k; simp [hφ, frobenius_def]
        have e3 := congrFun (congrFun (hg ψ) i) j
        simp only [Matrix.map_apply, coe_mapRingHom, Matrix.mul_apply] at e3
        simp only [Polynomial.map_sub, e1, e2, e3, Matrix.mul_apply, Polynomial.map_sum,
          Polynomial.map_mul, Matrix.of_apply, hZ', hG, sub_self, Polynomial.map_zero])
    (fun i j => by
      convert uniformizer_dvd_evalAtCoeff o s hT (ϖ := ϖ) hϖ (r := (Matrix.of Z * Matrix.of Y) i j -
        C ((1 : OE E) ⊗ₜ tm (pb p)) ^ N * if i = j then 1 else 0) fun ψ => inj ?_ using 1
      · have : toR o ((1 : OE E) ⊗ₜ tm (pb p)) = iR p A (tm (pb p)) := Mor.morphism_map_ainf _ _
        rw [evalAtCoeff_sub]
        by_cases hij : i = j <;> simp [Matrix.mul_apply, hij, evalAtCoeff_C, this]
      · have := congrFun (congrFun (g ψ).mul_inv i) j
        rw [Matrix.mul_apply] at this
        simp only [Matrix.mul_apply, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
          Polynomial.map_pow, Matrix.of_apply, hZ', hY, hG, hG', mul_left_comm ((g ψ).val _ _),
          ← Finset.mul_sum]
        erw [this]
        by_cases hij : i = j <;> simp [hij, red, Matrix.one_apply])
  exact ⟨fun i j => isNiceWithCoefficients_evalAtCoeff o s hT (hn i j), Z₁, Y₁, ℬ, h, h1, h2, e⟩

end
end PadicHodge.Mv
end
section

open scoped TensorProduct Matrix Classical
open Polynomial

namespace PadicHodge.Mv
noncomputable section
theorem glue {T ι : Type} [CommRing T] [Fintype ι] {e : ι → T} (he : CompleteOrthogonalIdempotents e)
    (n : ℕ) : ∃ Φ : (ι → Matrix (Fin n) (Fin n) T) →* Matrix (Fin n) (Fin n) T,
      ∀ M i j, Φ M i j = ∑ σ, e σ * M σ i j :=
  ⟨⟨⟨fun M => Matrix.of fun i j => ∑ σ, e σ * M σ i j, by
      ext i j; simp [← Finset.sum_mul, he.complete]⟩, fun M M' => by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, idem_mul he, Pi.mul_apply, Finset.mul_sum]
      exact Finset.sum_comm⟩, fun _ _ _ => rfl⟩

theorem sumCharTensor_map {T T' : Type} [CommRing T] [CommRing T'] {n N : ℕ} (f : T[X] →+* T')
    (h : Fin (N + 1) → Matrix (Fin n) (Fin n) T[X]) (d : Fin N → T) (a : Fin N → ℕ) {h' : Fin (N + 1) → _} {d' : Fin N → T'}
    (e : ∀ i, (h i).map f = h' i) (e' : ∀ i, f (C (d i)) = d' i) :
    (tup h fun i => Dm n (C (d i)) (a i)).map f = tup h' fun i => Dm n (d' i) (a i) := by
  rw [tupleProduct_map]; simp only [partialDiagonal_map, e, e']
theorem det_aux {T T' : Type} [CommRing T] [CommRing T'] {n : ℕ} (f : T[X] →+* T')
    (h : Matrix (Fin n) (Fin n) T[X]) (u : T[X]) : f (h.det * u - 1) = (h.map f).det * f u - 1 := by
  rw [map_sub, map_mul, map_one, RingHom.map_det]; rfl

theorem smithT (hS : T.SmithF) {T V : Type} [CommRing T] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra ℚ V] (pr : T →+* V) {ξ : V} (irr : Irreducible ξ) {n N : ℕ}
    (d : Fin N → T) (a : Fin N → ℕ) (act : Fin N → Prop) (h : Fin (N + 1) → Matrix (Fin n) (Fin n) T[X])
    (lam : Fin n → ℕ) (𝒜) (e : 𝒜 = tup h fun i => Dm n (C (d i)) (a i))
    (h1 : ∀ i, (act i → Associated (pr (d i)) ξ) ∧ (¬ act i → IsUnit (pr (d i))))
    (h2 : ∀ l, lam l = (Finset.univ.filter fun i => act i ∧ l.val < a i).card)
    (e0 : ∃ H H' : GL (Fin n) V, (𝒜.map (evalRingHom 0)).map pr =
      H.val * (Matrix.diagonal fun l => ξ ^ lam l) * H'.val)
    (e1 : ∃ H H' : GL (Fin n) V, (𝒜.map (evalRingHom 1)).map pr =
      H.val * (Matrix.diagonal fun l => ξ ^ lam l) * H'.val) :
    ∃ F : V[X], IsUnit (F.eval 0) ∧ IsUnit (F.eval 1) ∧ ∀ (D : Type) [CommRing D] (j : V →+* D) (s : D),
      IsUnit (F.eval₂ j s) → ∃ H H' : GL (Fin n) D, 𝒜.map (eval₂RingHom (j.comp pr) s) =
        H.val * (Matrix.diagonal fun l => j ξ ^ lam l) * H'.val := by
  have et : (tup (fun i => (h i).map (mapRingHom pr)) fun i => Dm n (C (pr (d i))) (a i)) =
      𝒜.map (mapRingHom pr) := by
    rw [e]; exact (sumCharTensor_map _ _ _ _ (fun _ => rfl) fun _ => map_C _).symm
  have ev : ∀ c, (𝒜.map (mapRingHom pr)).map (eval (pr c)) = (𝒜.map (evalRingHom c)).map pr :=
    fun c => Matrix.ext fun i j => eval_map_apply _ _
  obtain ⟨F, F0, F1, F2⟩ := hS V ξ n N (fun i => pr (d i)) a act (fun i => (h i).map (mapRingHom pr))
    lam 0 1 irr h1 h2 (by
      rw [et]
      rintro _ (rfl | rfl)
      · rwa [← map_zero pr, ev]
      · rwa [← map_one pr, ev])
  refine ⟨F, F0, F1, fun D _ j s hu => ?_⟩
  obtain ⟨H, H', k⟩ := F2 D (eval₂RingHom j s) hu
  rw [et, coe_eval₂RingHom, eval₂_C] at k
  exact ⟨H, H', Eq.trans (Matrix.ext fun i j => (eval₂_map _ _ _).symm) k⟩
theorem prod_units {ι V D : Type} [Fintype ι] [CommRing V] [CommRing D] (F : ι → V[X])
    (F0 : ∀ σ, IsUnit ((F σ).eval 0)) (F1 : ∀ σ, IsUnit ((F σ).eval 1)) (j : V →+* D) :
    IsUnit ((∏ σ, (F σ).map j).eval 0) ∧ IsUnit ((∏ σ, (F σ).map j).eval 1) ∧
    ∀ (D' : Type) [CommRing D'] (x : D →+* D') (j' : V →+* D') s, (∀ b, x (j b) = j' b) →
      IsUnit ((∏ σ, (F σ).map j).eval₂ x s) → ∀ σ, IsUnit ((F σ).eval₂ j' s) := by
  simp only [eval_prod, eval₂_finsetProd, IsUnit.prod_univ_iff, eval₂_map]
  refine ⟨fun σ => ?_, fun σ => ?_, fun D' _ x j' s e h σ => ?_⟩
  · rw [← map_zero j, eval_map_apply]; exact (F0 σ).map j
  · rw [← map_one j, eval_map_apply]; exact (F1 σ).map j
  · rw [← show x.comp j = j' from RingHom.ext e]; exact h σ
theorem exists_eval_eq_mul_diagonal_sum_mul {T D ι : Type} [CommRing T] [CommRing D] [Fintype ι] {e : ι → D}
    (he : CompleteOrthogonalIdempotents e) (f : T →+* D) (g : ι → T →+* D)
    (hf : ∀ t, f t = ∑ σ, e σ * g σ t) (s : D) {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) T[X])
    (v : ι → Fin n → D) (h : ∀ σ, ∃ H H' : GL (Fin n) D, 𝒜.map (eval₂RingHom (g σ) s) =
      H.val * Matrix.diagonal (v σ) * H'.val) : ∃ H H' : GL (Fin n) D, 𝒜.map (eval₂RingHom f s) =
      H.val * (Matrix.diagonal fun l => ∑ σ, e σ * v σ l) * H'.val := by
  choose H H' hH using h
  obtain ⟨Φ, hΦ⟩ := glue he n
  have u := (Pi.isUnit_iff.2 fun σ => (H σ).isUnit).map Φ
  have u' := (Pi.isUnit_iff.2 fun σ => (H' σ).isUnit).map Φ
  refine ⟨u.unit, u'.unit, ?_⟩
  have d : (Matrix.diagonal fun l => ∑ σ, e σ * v σ l) = Φ fun σ => Matrix.diagonal (v σ) := by
    ext i j
    by_cases e : i = j <;> simp [hΦ, e]
  rw [u.unit_spec, u'.unit_spec, d, ← map_mul, ← map_mul]
  ext i j
  simp only [hΦ, Pi.mul_apply, ← hH, Matrix.map_apply]
  induction 𝒜 i j using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb, mul_add, Finset.sum_add_distrib]
  | monomial k t => simp only [coe_eval₂RingHom, eval₂_monomial, hf, Finset.sum_mul, mul_assoc]

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n N : ℕ}
theorem φF_eq (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ) (x : Cfl p) : (X.sf n st).φF x = x ^ p :=
  RingHom.congr_fun (IsFractionRing.ringHom_ext (A := Fl p) (f1 := (X.sf n st).φF)
    (f2 := frobenius (Cfl p) p) fun a => by simp [SpecialFibreDatum.φF, XiGeneratorFamily.sf, IsFractionRing.map, frobenius_def]) x
def dS (hC : T.Cmp p) (σ : Sg E) : BdRPlusWithCoefficients p (OE E) →+* BdRPlus p :=
  (Pi.evalRingHom _ σ).comp (cmp E hC).symm.toRingHom
theorem dS_cmp_eq_apply (hC : T.Cmp p) (σ : Sg E) (b) : dS hC σ (cmp E hC b) = b σ := by simp [dS]
theorem glue_component_eq (hC : T.Cmp p) (d) : cmp E hC (fun σ => dS hC σ d) = d := (cmp E hC).apply_symm_apply d
def prT (hC : T.Cmp p) (σ : Sg E) : IntegersTensorAinf E →+* BdRPlus p :=
  (dS hC σ).comp ((coeffAinfToBdRPlus p _).comp (algebraMap _ _))

theorem exactX (B : Bas p) (hB : T.BdRPlusProperties p) (hS : T.SmithF) (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ)
    (h : Fin (N + 1) → Matrix (Fin n) (Fin n) (IntegersTensorAinf E)[X]) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)[X])
    (e : 𝒜 = tup h fun i => Dm n (C (X.ξ (st i).1)) (st i).2)
    (e0 : Exact (lamOf n st) (AlgHom.id ℤ_[p] (OE E)) ((𝒜.map (evalRingHom 0)).map (algebraMap _ _)))
    (e1 : Exact (lamOf n st) (AlgHom.id ℤ_[p] (OE E)) ((𝒜.map (evalRingHom 1)).map (algebraMap _ _))) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A) (S : Dom E A),
      Exact (lamOf n st) S.o (𝒜.map (evX S.o S.s)) := by
  have hC := B.C
  obtain ⟨_, _, irr⟩ := hB.dom
  obtain ⟨f, -⟩ := hB.alg
  let _ : Algebra ℚ (BdRPlus p) := (f.comp (algebraMap ℚ (Qp p))).toAlgebra
  have en : ∀ σ (M : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)), Exact (lamOf n st) (AlgHom.id ℤ_[p] (OE E))
      (M.map (algebraMap _ _)) → ∃ H H' : GL (Fin n) (BdRPlus p), M.map (prT hC σ) =
        H.val * (Matrix.diagonal fun l => aD p (xi p) ^ lamOf n st σ l) * H'.val := by
    rintro σ M ⟨H, H', a⟩
    refine ⟨Matrix.GeneralLinearGroup.map (dS hC σ) H, Matrix.GeneralLinearGroup.map (dS hC σ) H', ?_⟩
    have := congrArg (·.map (dS hC σ)) a
    simp only [Matrix.map_mul, Del_cmp hC, Matrix.diagonal_map (map_zero _), dS_cmp_eq_apply] at this
    exact this
  have ac : ∀ σ τ, (τ = σ → Associated (prT hC σ (X.ξ τ)) (aD p (xi p))) ∧
      (¬ τ = σ → IsUnit (prT hC σ (X.ξ τ))) := fun σ τ => by
    have := (X.dR τ).map (dS hC σ)
    rw [← cmp_single hC, xiD, ← jD_aD_eq_rD_iR, ← cmp_const hC] at this
    simp only [map_add, map_sub, map_mul, map_one, dS_cmp_eq_apply] at this
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; rw [Pi.single_eq_same, sub_self, zero_add, one_mul] at this; exact this
    · rw [Pi.single_eq_of_ne' h, sub_zero, zero_mul, add_zero] at this
      exact associated_one_iff_isUnit.1 this
  choose F F0 F1 F2 using fun σ : Sg E => smithT (T := IntegersTensorAinf E) hS (prT hC σ) irr (fun i => X.ξ (st i).1)
    (fun i => (st i).2) (fun i => (st i).1 = σ) h (lamOf n st σ) 𝒜 e (fun i => ac σ _)
    (fun l => by unfold lamOf; congr) (en σ _ e0) (en σ _ e1)
  obtain ⟨u0, u1, u2⟩ := prod_units F F0 F1 (jD p (OE E))
  obtain ⟨A, _, _, S, hU⟩ := B.U E _ inferInstance u0 u1
  obtain ⟨H, H', k⟩ := exists_eval_eq_mul_diagonal_sum_mul (T := IntegersTensorAinf E) ((hC.idem E).1.map (xD S.o)) ((coeffAinfToBdRPlus p A).comp (toR S.o))
    (fun σ => (jD p A).comp (prT hC σ)) (fun t => by
      rw [toR, RingHom.comp_apply, RingHom.comp_apply, ← xD_rD_eq_rD_mx, ← glue_component_eq hC (coeffAinfToBdRPlus p _ _), cmp_apply]
      simp only [map_sum, map_mul, xD_jD_eq_jD]; rfl) _ 𝒜 _
    fun σ => F2 σ _ (jD p A) _ (u2 _ _ _ _ (xD_jD_eq_jD S.o) hU σ)
  refine ⟨A, inferInstance, inferInstance, S, H, H', ?_⟩
  simp only [jD_aD_eq_rD_iR] at k
  exact Eq.trans (Matrix.ext fun i j => hom_eval₂ (𝒜 i j) (toR S.o) (coeffAinfToBdRPlus p A) (aR p A S.s)) k

end
end PadicHodge.Mv
end
section

open scoped TensorProduct Matrix Classical
open Polynomial

namespace PadicHodge.Mv
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n N : ℕ}
theorem xi_dvd (X : XiGeneratorFamily E) (σ) : X.ξ σ ∣ (1 : OE E) ⊗ₜ[ℤ_[p]] xi p :=
  (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)).trans X.prod.dvd
theorem Dm_mem_entM_of_mem {T : Type} [CommRing T] (S : Subring T) {d} (h : d ∈ S) (a) : Dm n d a ∈ entM n S :=
  fun i j => by
    rw [Dm, Matrix.diagonal_apply]; split_ifs; exacts [h, one_mem _, zero_mem _]

theorem ex (hF : T.TiltProperties p) (hN : T.Nat p) (hT : T.CoeffAinfFacts p) (hZ : T.FrobeniusMatrixLifting p) (X : XiGeneratorFamily E)
    (st : Fin N → Sg E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (p1 : X.Pt st h)
    (s : (X.sf n st).Sol (tupleReduction X st h)) : IsNiceBreuilKisinFargues ((X.mat st h).map (algebraMap _ (AinfWithCoefficients p (OE E)))) := by
  obtain ⟨S, s1, -, -, s2⟩ := hT.nice E inferInstance
  obtain ⟨g, hg⟩ := s
  obtain ⟨k, ℬ, e⟩ : X.mat st h ∈ dvM n ((1 : OE E) ⊗ₜ[ℤ_[p]] xi p) :=
    tup_mem_submonoid _ (fun i => mem_divisibility_set_of_isUnit _ _ (h i).isUnit) fun i => Dm_mem_dvM_of_dvd _ (xi_dvd X _) _
  rw [Algebra.TensorProduct.tmul_pow, one_pow] at e
  obtain ⟨Z, Y, z1, z2⟩ := exists_frobenius_trivialization_matrix hF hN hT hZ _ _ e g fun ψ i j => by
    have := congrFun (congrFun (hg ψ) i) j
    erw [mat_red] at this
    rw [Matrix.map_apply, φF_eq] at this
    exact this
  have m : X.mat st h ∈ entM n S.toSubring := tup_mem_submonoid _ (fun i a b => (s1 _).2 (p1.1 i a b))
    fun i => Dm_mem_entM_of_mem _ ((s1 _).2 (X.nice _)) _
  refine ⟨fun i j => (congrArg IsNiceWithCoefficients (tensorAinfMap_id _)).mp (s2 _ (m i j) _ (AlgHom.id _ _)), Z, Y,
    ℬ.map (algebraMap _ _), k, z1, z2, ?_⟩
  rw [← Matrix.map_mul, e, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), ← map_pow]; rfl

theorem isUnit_map_evalAtCoeff (B : Bas p) (hT : T.CoeffAinfFacts p) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A)
    (o : OE E →ₐ[ℤ_[p]] A) (s : A) (h : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)[X])
    (H : SpecialFibreComponents E → GL (Fin n) (Fl p)[X]) (e : ∀ ψ : SpecialFibreComponents E, h.map (mapRingHom (red ψ).toRingHom) = (H ψ).val) :
    IsUnit (h.map (evX o s)) := by
  obtain ⟨-, -, ϖ', hϖ⟩ := B.N.fin E inferInstance
  let ϖ : OE E := ⟨ϖ', hϖ.1, hϖ.2.2.1.le⟩
  obtain ⟨u, -, hu⟩ := exists_nicePolynomial_lift hT fun ψ => (H ψ)⁻¹.val.det
  obtain ⟨t, ht⟩ := uniformizer_dvd_evalAtCoeff o s hT (ϖ := ϖ) hϖ (r := h.det * u - 1) fun ψ => by
    refine (det_aux (T := IntegersTensorAinf E) (mapRingHom (red ψ).toRingHom) h u).trans ?_
    erw [e]
    rw [coe_mapRingHom, hu, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, sub_self]
  have := (B.c A hA).complete
  obtain ⟨-, k, c, hc⟩ := unif_dvd (ϖ := ϖ) hϖ
  have j : aR p A (o ϖ) ∈ Ideal.jacobson ⊥ := Ideal.isRadical_jacobson _ ⟨k,
    IsAdicComplete.le_jacobson_bot ((J0 p).map (iR p A)) (by
      rw [← map_pow, ← map_pow, hc, map_mul, map_mul, map_natCast, map_natCast, ← map_natCast (iR p A)]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
        (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))))⟩
  have := Ideal.mem_jacobson_bot.1 j t
  rw [← ht, show evX o s (h.det * u - 1) = _ from det_aux (T := IntegersTensorAinf E) (evX o s) h u,
    sub_add_cancel] at this
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left this)

set_option maxHeartbeats 1000000 in
theorem fam (B : Bas p) (hF : T.TiltProperties p) (hA : T.Ai p) (hB : T.BdRPlusProperties p) (hS : T.SmithF) (hT : T.CoeffAinfFacts p)
    (hZ : T.FrobeniusMatrixLifting p) (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ) (h h' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (p0 : X.Pt st h) (p1 : X.Pt st h') (s : (X.sf n st).IsFamilyEndpoints (tupleReduction X st h) (tupleReduction X st h')) (ρ) :
    IsAttachedToMatrix (lamOf n st) (X.mat st h) ρ ↔ IsAttachedToMatrix (lamOf n st) (X.mat st h') ρ := by
  obtain ⟨H, ⟨g, hg⟩, s⟩ := s
  choose t t1 t2 t3 t4 using fun i a b => liftX2 hT (fun ψ => (H ψ i).val a b) (p0.1 i a b) (p1.1 i a b)
    (fun ψ => congrFun (congrFun (s ψ i).1 a) b) fun ψ => congrFun (congrFun (s ψ i).2 a) b
  obtain ⟨𝒜, e⟩ : ∃ 𝒜, 𝒜 = tup (fun i => Matrix.of (t i)) fun i => Dm n (C (X.ξ (st i).1)) (st i).2 :=
    ⟨_, rfl⟩
  have r : ∀ i ψ, (Matrix.of (t i)).map (mapRingHom (red ψ).toRingHom) = (H ψ i).val :=
    fun i ψ => Matrix.ext fun a b => t2 i a b ψ
  have e0 : 𝒜.map (evalRingHom 0) = X.mat st h := by
    rw [e]; exact sumCharTensor_map (T := IntegersTensorAinf E) _ _ _ _ (fun i => Matrix.ext (t3 i)) fun _ => eval_C
  have e1 : 𝒜.map (evalRingHom 1) = X.mat st h' := by
    rw [e]; exact sumCharTensor_map (T := IntegersTensorAinf E) _ _ _ _ (fun i => Matrix.ext (t4 i)) fun _ => eval_C
  have bk : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (s : A), Coef p A →
      IsNiceBreuilKisinFargues (𝒜.map (evX o s)) := fun A _ _ o s c =>
    breuilKisinFargues_map_eval o s hF B.N hT hZ c 𝒜 (e ▸ tup_mem_submonoid (entM n (NicePolynomialSubring E)) t1 fun i => Dm_mem_entM_of_mem _ (C_mem_nicePolynomialSubring (X.nice _)) _)
      (by
        rw [e, show Matrix.map _ (evX o s) = _ from
          sumCharTensor_map (T := IntegersTensorAinf E) (evX o s) _ _ _ (fun _ => rfl) fun _ => evalAtCoeff_C o s _]
        refine tup_mem_submonoid _ (fun i => mem_divisibility_set_of_isUnit _ _ (isUnit_map_evalAtCoeff B hT c o s _ (fun ψ => H ψ i) (r i))) fun i => ?_
        refine Dm_mem_dvM_of_dvd _ ?_ _
        rw [← mx_R_iR_eq_iR o]
        exact _root_.map_dvd (toR o) (xi_dvd X _)) _ (φF_eq X st) g fun ψ => by
        have : 𝒜.map (mapRingHom (red ψ).toRingHom) = (X.sf n st).familyFrobeniusMatrix H ψ := by
          rw [e]; exact sumCharTensor_map (T := IntegersTensorAinf E) _ _ _ _ (r · ψ) fun _ => map_C _
        rw [this]; exact hg ψ
  obtain ⟨A, _, _, S, ex⟩ := exactX B hB hS X st _ 𝒜 e (e0 ▸ p0.2) (e1 ▸ p1.2)
  obtain ⟨δ, d⟩ := mkDat hF hA B.M B.D A E n _ _ _ S.coef (bk A _ _ S.coef) ex
  have key : ∀ (x : S.X) (c : ℕ), S.pt x S.s = c → Exact (lamOf n st) (AlgHom.id ℤ_[p] (OE E))
      ((𝒜.map (evalRingHom (c : IntegersTensorAinf E))).map (algebraMap _ _)) → ∃ δ' : Dat (lamOf n st) (inc (S.le x)),
      Over (S.pt x) δ δ' ∧ (IsAttachedToMatrix (lamOf n st) (𝒜.map (evalRingHom (c : IntegersTensorAinf E))) ρ ↔ IsAttachedToDatum δ' ρ) := fun x c hx ex => by
    have cx := (B.N.fin _ (S.fin x)).1
    obtain ⟨δ', o1, -⟩ := (B.L _ E n _ _ δ S.coef).map _ (S.pt x) _ cx (S.pt_o x)
    refine ⟨δ', o1, attB_iff_att_of_isDatOf B hF hA (S.fin x) _ ?_ ex ?_ ρ⟩
    · convert bk _ (AlgHom.id _ _) c (B.N.fin E inferInstance).1 using 1
      ext i j
      have := coeffMap_evalAtCoeff (AlgHom.id ℤ_[p] (OE E)) c (AlgHom.id _ _) c (by simp) (𝒜 i j)
      rw [mx_id_R_apply] at this
      exact (tensorAinfMap_id _).symm.trans this.symm
    · convert datOf_map hA B.N S.coef cx _ (S.pt_o x) d o1 using 1
      ext i j
      have := coeffMap_evalAtCoeff S.o S.s (S.pt x) c (by simp [hx]) (𝒜 i j)
      rw [S.pt_o] at this
      exact this.symm
  obtain ⟨δ0, a0, b0⟩ := key S.x0 0 (by simp [S.s0]) (by rw [Nat.cast_zero, e0]; exact p0.2)
  obtain ⟨δ1, a1, b1⟩ := key S.x1 1 (by simp [S.s1]) (by rw [Nat.cast_one, e1]; exact p1.2)
  rw [Nat.cast_zero, e0] at b0
  rw [Nat.cast_one, e1] at b1
  rw [b0, b1]
  exact ⟨isAttachedToDatum_of_family B S δ _ _ _ _ a0 a1 ρ, isAttachedToDatum_of_family B S δ _ _ _ _ a1 a0 ρ⟩
end
end PadicHodge.Mv

theorem PadicHodge.moving_statement_of_periodRing_facts {p : ℕ} [Fact p.Prime] (B : PadicHodge.Bas p) (hF : PadicHodge.T.TiltProperties p) (hA : PadicHodge.T.Ai p)
    (hB : PadicHodge.T.BdRPlusProperties p) (hFS : PadicHodge.T.FundamentalExactSequenceAllCoeffs p) (hS : PadicHodge.T.SmithF) (hT : PadicHodge.T.CoeffAinfFacts p) (hZ : PadicHodge.T.FrobeniusMatrixLifting p) :
    PadicHodge.T.Mov p where
  ex _ _ X _ _ st h := PadicHodge.Mv.ex hF B.N hT hZ X st h
  fam _ _ X _ _ st h h' := PadicHodge.Mv.fam B hF hA hB hS hT hZ X st h h'
  conj _ _ _ _ := PadicHodge.Mv.conj B hF hA hFS hT
  ext _ E' _ _ h _ _ := PadicHodge.Mv.ext B hA E' h
end
section

open scoped TensorProduct Matrix Classical

namespace PadicHodge
noncomputable section
theorem subG {T : Type} [CommRing T] {n N : ℕ} (m : ℕ) (G : Fin (N + 1) → Matrix (Fin n) (Fin n) T)
    (d : Fin N → Fin (m + 1) → T) (a : Fin N → ℕ) (t : Fin N → Matrix (Fin n) (Fin n) T)
    (h : ∀ i : Fin N, G i.succ = G i.castSucc * (Dm n (∏ c, d i c) (a i) * t i)) (S : Submonoid T)
    (hd : ∀ i c, d i c ∈ S) : ∃ G' : Fin (N * (m + 1) + 1) → Matrix (Fin n) (Fin n) T, G' 0 = G 0 ∧
      (∀ k : Fin (N * (m + 1)), G' k.succ = G' k.castSucc * (Dm n (d k.divNat k.modNat) (a k.divNat) *
        if k.modNat = Fin.last m then t k.divNat else 1)) ∧
      ∀ K, ∃ i e, (∀ l, e l ∈ S) ∧ G' K = G i * Matrix.diagonal e := by
  let D : ℕ → ℕ → Matrix (Fin n) (Fin n) T := fun q r => if h : q < N then
    Dm n (∏ c ∈ Finset.univ.filter fun c : Fin (m + 1) => c.val < r, d ⟨q, h⟩ c) (a ⟨q, h⟩) else 1
  have D0 : ∀ q, D q 0 = 1 := fun q => by simp [D, partialDiagonal_one]
  have lt : ∀ K : Fin (N * (m + 1) + 1), K.val / (m + 1) < N + 1 := fun K =>
    Nat.lt_succ_of_le (Nat.div_le_of_le_mul ((Nat.lt_succ_iff.1 K.2).trans (mul_comm _ _).le))
  have ins : ∀ r : Fin (m + 1), (Finset.univ.filter fun c : Fin (m + 1) => c.val < r.val + 1) =
      insert r (Finset.univ.filter fun c => c.val < r.val) := fun r => by
    ext c; simp [Fin.ext_iff]; omega
  refine ⟨fun K => G ⟨_, lt K⟩ * D (K.val / (m + 1)) (K.val % (m + 1)), by simp [D0], fun k => ?_,
    fun K => ⟨⟨_, lt K⟩, ?_⟩⟩
  · have hq : k.val / (m + 1) < N := k.divNat.2
    have e0 : D (k.val / (m + 1)) (k.val % (m + 1)) * Dm n (d k.divNat k.modNat) (a k.divNat) =
        D (k.val / (m + 1)) (k.val % (m + 1) + 1) := by
      simp only [D, dif_pos hq]
      erw [ins k.modNat, Finset.prod_insert (a := k.modNat) (s := Finset.univ.filter fun c => c.val < k.modNat.val)
        (fun h => lt_irrefl k.modNat.val (Finset.mem_filter.1 h).2), mul_comm (d _ _), partialDiagonal_mul]
      rfl
    have hk := Nat.div_add_mod k.val (m + 1)
    have hk' := Nat.mod_lt k.val m.succ_pos
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D _ _), e0]
    split_ifs with e
    · have e' : k.val % (m + 1) = m := congrArg Fin.val e
      have e1 : (k.val + 1) % (m + 1) = 0 := by
        rw [Nat.add_mod, e', Nat.add_mod_mod, Nat.mod_self]
      have e2 : (⟨(k.val + 1) / (m + 1), lt k.succ⟩ : Fin (N + 1)) = k.divNat.succ :=
        Fin.ext ((succ_div' _ _).trans (by rw [if_pos e']; rfl))
      rw [e1, D0, Matrix.mul_one, e2, h, e']
      simp only [D, dif_pos hq, Fin.is_lt, Finset.filter_true]
      rfl
    · have e' : k.val % (m + 1) ≠ m := fun h => e (Fin.ext h)
      have e2 : (k.val + 1) / (m + 1) = k.val / (m + 1) := by rw [succ_div', if_neg e']; rfl
      have e1 : (k.val + 1) % (m + 1) = k.val % (m + 1) + 1 := by
        have := Nat.div_add_mod (k.val + 1) (m + 1)
        rw [e2] at this; omega
      simp only [e1, e2, Matrix.mul_one]
  · simp only [D]
    split_ifs
    · refine ⟨_, fun l => ?_, rfl⟩
      split_ifs
      exacts [prod_mem fun c _ => hd _ c, one_mem _]
    · exact ⟨fun _ => 1, fun _ => one_mem _, by simp⟩

variable {p : ℕ} [Fact p.Prime] {n N : ℕ}
theorem exists_tiltNorm_pow_eq_norm_p_pow (hF : T.TiltProperties p) {x : Fl p} (hx : x ≠ 0) : ∃ d a : ℕ, 0 < d ∧ nF x ^ d = ‖(p : ℚ_[p])‖ ^ a := by
  have h0 : 0 < nF x := lt_of_le_of_ne (zero_le_tiltNorm x) (mt (hF.zero x).1 hx ∘ Eq.symm)
  obtain ⟨b, hb⟩ := (UniformSpace.Completion.denseRange_coe (α := Qp p)).exists_dist_lt
    (x.untilt : ℂ_[p]) h0
  have e : ‖b‖ = nF x := by
    rw [← PadicComplex.norm_extends, dist_eq_norm] at *
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (x.untilt : ℂ_[p]))
      (y := -((x.untilt : ℂ_[p]) - b)) (by rw [norm_neg]; exact hb.ne')
    rw [norm_neg, max_eq_left (show _ ≤ ‖(x.untilt : ℂ_[p])‖ from hb.le)] at this
    simpa [nF] using this
  have hd := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) b)
  have e1 : nF x ^ (minpoly ℚ_[p] b).natDegree = ‖(minpoly ℚ_[p] b).coeff 0‖ := by
    rw [← e, ← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
      Real.rpow_inv_natCast_pow (norm_nonneg _) hd.ne']
  have c0 : (minpoly ℚ_[p] b).coeff 0 ≠ 0 := norm_pos_iff.1 (e1 ▸ pow_pos h0 _)
  have c1 : ‖(minpoly ℚ_[p] b).coeff 0‖ ≤ 1 := e1 ▸ pow_le_one₀ h0.le (tiltNorm_apply_le_one hF x)
  refine ⟨_, ((minpoly ℚ_[p] b).coeff 0).valuation.toNat, hd, ?_⟩
  rw [e1, Padic.norm_eq_zpow_neg_valuation c0, Padic.norm_p, inv_pow, ← zpow_natCast,
    Int.toNat_of_nonneg ((Padic.norm_le_one_iff_val_nonneg _).1 c1), zpow_neg]
theorem disc_ex (hF : T.TiltProperties p) {u : Fl p} (u0 : u ≠ 0) (u1 : nF u < 1) (y : Cfl p) :
    ∃ m₀ > 0, ∀ m > 0, m₀ ∣ m → ∀ u', nF u' ^ m = nF u → T.Disc u' y := by
  have key : ∀ x : Fl p, x ≠ 0 → ∃ m₀ > 0, ∀ m > 0, m₀ ∣ m → ∀ u', nF u' ^ m = nF u →
      ∃ a, Associated (u' ^ a) x := fun x hx => by
    obtain ⟨d, a, h1, h2⟩ := exists_tiltNorm_pow_eq_norm_p_pow hF hx
    obtain ⟨d', a', h3, h4⟩ := exists_tiltNorm_pow_eq_norm_p_pow hF u0
    have : 0 < a' := Nat.pos_of_ne_zero fun h => by
      rw [h, pow_zero] at h4
      exact (pow_lt_one₀ (zero_le_tiltNorm u) u1 h3.ne').ne h4
    refine ⟨d * a', by positivity, ?_⟩
    rintro _ - ⟨c, rfl⟩ u' hu
    have e : nF (u' ^ (c * d' * a)) = nF x := by
      refine (pow_left_inj₀ (zero_le_tiltNorm _) (zero_le_tiltNorm _) (n := d * a') (by positivity)).1 ?_
      rw [pow_mul (nF x), h2, ← pow_mul, mul_comm a, pow_mul _ a', ← h4, ← hu, tiltNorm_map_pow]
      ring
    exact ⟨_, associated_of_dvd_dvd ((hF.dvd _ _).2 e.ge) ((hF.dvd _ _).2 e.le)⟩
  obtain ⟨x, z, hz, rfl⟩ := IsFractionRing.div_surjective (A := Fl p) y
  by_cases hx : x = 0
  · exact ⟨1, one_pos, fun _ _ _ _ _ => .inl (by simp [hx])⟩
  obtain ⟨m1, a1, b1⟩ := key x hx
  obtain ⟨m2, a2, b2⟩ := key z (nonZeroDivisors.ne_zero hz)
  refine ⟨m1 * m2, by positivity, fun m hm hd u' hu => .inr ?_⟩
  obtain ⟨a, w, rfl⟩ := b1 m hm ((dvd_mul_right _ _).trans hd) u' hu
  obtain ⟨b, w', rfl⟩ := b2 m hm ((dvd_mul_left _ _).trans hd) u' hu
  refine ⟨b, a, w * w'⁻¹, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
    (nonZeroDivisors.ne_zero hz)), ← map_mul, ← map_mul]
  congr 1
  rw [Units.val_mul]
  linear_combination (-w.val * u' ^ a * u' ^ b) * w'.inv_mul
def unitMulPowSubmonoid (u : Fl p) : Submonoid (Cfl p) where
  carrier := {x | ∃ (j : ℕ) (w : (Fl p)ˣ), x = algebraMap _ _ (w.val * u ^ j)}
  one_mem' := ⟨0, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, w, rfl⟩ ⟨b, w', rfl⟩
    exact ⟨a + b, w * w', by rw [← map_mul, Units.val_mul]; congr 1; ring⟩
theorem disc_mul {u : Fl p} {x y : Cfl p} (h : T.Disc u x) (hy : y ∈ unitMulPowSubmonoid u) : T.Disc u (x * y) := by
  obtain ⟨j, w, rfl⟩ := hy
  rcases h with rfl | ⟨a, b, w', e⟩
  · exact .inl (zero_mul _)
  · exact .inr ⟨a, b + j, w' * w, by
      rw [mul_right_comm, e, ← map_mul, Units.val_mul]; congr 1; ring⟩

theorem toDiag (hF : T.TiltProperties p) (hD : T.DRs p) (hN : T.Nat p) (s1 : T.TorusDegeneration) (hT : T.CoeffAinfFacts p) (hP : T.Pts p)
    (hM : T.Mov p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ)
    (t : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (ρ : LRep p n) (p1 : X.Pt st t)
    (p2 : (X.sf n st).Sol (tupleReduction X st t)) (p3 : IsAttachedToMatrix (lamOf n st) (X.mat st t) ρ) :
    ∃ (E : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E) (X : XiGeneratorFamily E) (N : ℕ) (st : Fin N → Sg E × ℕ)
      (t : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (w : _), X.Pt st t ∧ (X.sf n st).Sol (tupleReduction X st t) ∧
      IsAttachedToMatrix (lamOf n st) (X.mat st t) ρ ∧ (X.sf n st).IsDiagonalChain w (tupleReduction X st t) := by
  have := valRing hF
  have := hT.fin E inferInstance
  obtain ⟨g, hg⟩ := p2
  let f : SpecialFibreComponents E → IntegersTensorAinf E →+* Cfl p := fun ψ => (algebraMap (Fl p) (Cfl p)).comp (red ψ).toRingHom
  let G : SpecialFibreComponents E → Fin (N + 1) → Matrix (Fin n) (Fin n) (Cfl p) := fun ψ =>
    Fin.induction ((g ψ).val * (t 0).val.map (f ψ))
      fun i Y => Y * (Dm n (X.ξ (st i).1) (st i).2 * (t i.succ).val).map (f ψ)
  choose m₀ hm₀ hm using fun x : SpecialFibreComponents E × Fin (N + 1) × Σ k : Fin (n + 1), (Fin k → Fin n) × (Fin k → Fin n) =>
    disc_ex hF X.u0 X.u1 ((G x.1 x.2.1).submatrix x.2.2.2.1 x.2.2.2.2).det
  have := Fintype.ofFinite (SpecialFibreComponents E)
  obtain ⟨m, hm'⟩ : ∃ m, ∏ x, m₀ x = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Finset.prod_pos fun σ _ => hm₀ σ)).symm⟩
  obtain ⟨E', _, hE', X', b, u, b1, b2, hu, pt2, q4, sol2⟩ := exists_subdivision_point_attached hD hN hT hM X st t ρ p1 p3 m
  have hu' : nF X'.u ^ (m + 1) = nF X.u := by
    let σ : Sg E := E.val
    have e := congrArg (red (X'.j (b (σ, 0)))) (hu σ)
    rw [reduction_tensorAinfInclusion, b1, map_mul, map_prod] at e
    have a : Associated (X'.u ^ (m + 1)) X.u := by
      refine Associated.trans ?_ (X.act σ)
      rw [← e]
      refine Associated.trans ?_ (associated_mul_unit_right _ _ ((u σ).isUnit.map _))
      refine (Associated.of_eq (by simp)).trans (Associated.prod Finset.univ (fun _ => X'.u) _ fun c _ => ?_)
      rw [b2 ((b1 σ 0).trans (b1 σ c).symm)]
      exact (X'.act _).symm
    rw [← tiltNorm_map_pow]
    exact le_antisymm ((hF.dvd _ _).1 a.symm.dvd) ((hF.dvd _ _).1 a.dvd)
  let f' : SpecialFibreComponents E' → IntegersTensorAinf E' →+* Cfl p := fun ψ => (algebraMap (Fl p) (Cfl p)).comp (red ψ).toRingHom
  have ff : ∀ ψ (Y : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)), Y.map (f (AlgHom.comp ψ (inc hE'))) =
      (Y.map (tensorAinfInclusion hE').toRingHom).map (f' ψ) := fun ψ Y => by
    ext i j; exact congrArg (algebraMap (Fl p) _) (reduction_tensorAinfInclusion hE' ψ _).symm
  choose G' g0 g1 g2 using fun ψ : SpecialFibreComponents E' => subG m (G (ψ.comp (inc hE')))
    (fun i c => f' ψ (X'.ξ (b ((st i).1, c)))) (fun i => (st i).2)
    (fun i => (unitAbsorbedTuple hE' u st t i.succ).val.map (f' ψ)) (fun i => by
      simp only [G, Fin.induction_succ, ff, unitAbsorbedTuple, Fin.cons_succ, Units.val_mul, partialDiagonalUnit_val, ← map_prod,
        ← partialDiagonal_map, ← Matrix.map_mul, ← Matrix.mul_assoc, ← partialDiagonal_mul, hu]
      rw [Matrix.map_mul (L := Dm _ _ _), partialDiagonal_map]; rfl) (unitMulPowSubmonoid X'.u) fun i c => by
      by_cases e : ψ = X'.j (b ((st i).1, c))
      · obtain ⟨w, hw⟩ := (X'.act (b ((st i).1, c))).symm
        exact ⟨1, w, by simp [f', e, ← hw, mul_comm]⟩
      · obtain ⟨w, hw⟩ := X'.inact _ _ e
        exact ⟨0, w, by simp [f', hw]⟩
  obtain ⟨w, z, z1, z2, z3⟩ := s1 _ n _ (X'.sf n (stS b st)) _ _ (X'.act' hF _)
    (tupleReduction X' _ (tS m hE' u st t)) (fun ψ => g (AlgHom.comp ψ (inc hE'))) G' (sol2 g hg)
    (fun ψ => by
      refine (g0 ψ).trans ?_
      simp only [G, Fin.induction_zero, tupleReduction, tS, unitAbsorbedTuple, Fin.cons_zero, one_mul]
      exact congrArg _ (ff ψ _))
    (fun ψ k => by
      refine (g1 ψ k).trans ?_
      rw [Matrix.map_mul, partialDiagonal_map]
      simp only [tupleReduction, tS, Fin.cons_succ]
      split_ifs
      · rfl
      · simp only [map_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]; rfl)
    fun ψ K k r c => by
      obtain ⟨i, e, he, hK⟩ := g2 ψ K
      have : (G' ψ K).submatrix r c = (G (AlgHom.comp ψ (inc hE')) i).submatrix r c *
          Matrix.diagonal fun j => e (c j) := by
        ext x y; simp [hK]
      rw [this, Matrix.det_mul, Matrix.det_diagonal]
      refine disc_mul ?_ (prod_mem fun j _ => he _)
      by_cases hk : k < n + 1
      · exact hm (_, i, ⟨⟨k, hk⟩, r, c⟩) (m + 1) m.succ_pos
          (hm' ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) _ hu'
      · obtain ⟨x, y, h1, h2⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp; omega)
        exact .inl (Matrix.det_zero_of_row_eq h1 (by funext j; simp [h2]))
  obtain ⟨t₁, q1, rfl, q3⟩ := path hP hM X' _ z3 ρ ⟨_, pt2, rfl, q4⟩
  exact ⟨E', inferInstance, X', _, _, t₁, w, q1, z2, q3, z1⟩

set_option maxHeartbeats 800000 in
theorem localPotDiagonalizableBounded_of_Pts_Mov_Start_End (hF : T.TiltProperties p) (hD : T.DRs p) (hN : T.Nat p) (s1 : T.TorusDegeneration) (s2 : T.SpecialFibreChainLemma) (s3 : T.PermutationConvexHull)
    (hT : T.CoeffAinfFacts p) (hP : T.Pts p) (hM : T.Mov p) (hS : T.Start p) (hE : T.End p) : T.LocalPotDiagonalizableBounded p := by
  intro n h H ρ c1 c2 c3
  have := valRing hF
  obtain ⟨E, _, X, N, st, t, p1, p2, p3⟩ := hS n h H ρ c1 c2 c3
  obtain ⟨E, _, X, N, st, t₁, w, q1, ⟨g, hg⟩, q3, v, z1⟩ := toDiag hF hD hN s1 hT hP hM X st t ρ p1 p2 p3
  choose m₀ hm₀ hW using fun σ : Sg E => s3 n {i // (st i).1 = σ} (fun i => (st i.1).2)
    fun i => w (X.j σ) i.1
  obtain ⟨m, hm⟩ : ∃ m, ∏ σ, m₀ σ = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Finset.prod_pos fun σ _ => hm₀ σ)).symm⟩
  choose W hW using fun σ => hW σ (m + 1) (hm ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ σ))
  obtain ⟨E', _, hE', X', b, u, b1, b2, -, pt2, q4, sol⟩ := exists_subdivision_point_attached hD hN hT hM X st t₁ ρ q1 q3 m
  let st' := stS b st
  let t' := unitAbsorbedTuple hE' u st t₁
  let t₂ := tS m hE' u st t₁
  have sol2 : (X'.sf n st').Sol (tupleReduction X' st' t₂) := ⟨fun ψ => g (AlgHom.comp ψ (inc hE')), sol g hg⟩
  let w' : SpecialFibreComponents E' → Fin (N * (m + 1)) → Equiv.Perm (Fin n) := fun ψ k => w (ψ.comp (inc hE')) k.divNat
  have mt' : ∀ (ψ : SpecialFibreComponents E') i, ∃ v' : Fin n → (Fl p)ˣ,
      Matrix.GeneralLinearGroup.map (red ψ).toRingHom (t' i) = dgU v' * pmU _
        (((Fin.cons 1 (w (ψ.comp (inc hE'))) : Fin (N + 1) → _) i)⁻¹ *
          (Fin.snoc (w (ψ.comp (inc hE'))) 1 : Fin (N + 1) → _) i) := fun ψ i => by
    obtain ⟨v', hv⟩ := exists_eq_diagonalUnit_mul_permUnit _ _ _ _ (z1 (ψ.comp (inc hE')) i)
    have e : Matrix.GeneralLinearGroup.map (red ψ).toRingHom
        (Matrix.GeneralLinearGroup.map (tensorAinfInclusion hE').toRingHom (t₁ i)) = tupleReduction X st t₁ (ψ.comp (inc hE')) i := by
      ext a c; exact reduction_tensorAinfInclusion hE' ψ _
    rw [show t' i = _ * _ from rfl, map_mul, e, hv, ← mul_assoc]
    induction i using Fin.cases with
    | zero => exact ⟨v', by simp⟩
    | succ i =>
      refine ⟨(fun l => Units.map (red ψ).toRingHom.toMonoidHom (if l.val < (st i).2 then u (st i).1 else 1)) * v', ?_⟩
      rw [diagonalUnit_mul, Fin.cons_succ]
      congr 2
      ext a c
      by_cases e : a = c <;> simp [dgU, dU, e]
  obtain ⟨z₂, r1, r2⟩ := (X'.sf n st').mono_eq w' (tupleReduction X' st' t₂) fun ψ k => by
    induction k using Fin.cases with
    | zero =>
      rw [snoc_div m _ _ _ 0 (by simp)]
      exact mt' ψ 0
    | succ k =>
      simp only [tupleReduction, t₂, tS, Fin.cons_succ]
      split_ifs with e
      · have e' : k.val % (m + 1) = m := congrArg Fin.val e
        rw [snoc_div m _ _ _ k.divNat.succ (by
          rw [Fin.val_succ, Fin.val_succ, succ_div', if_pos e']; rfl)]
        exact mt' ψ k.divNat.succ
      · have e' : k.val % (m + 1) ≠ m := fun h => e (Fin.ext h)
        rw [snoc_div m _ _ _ k.divNat.castSucc (by
          rw [Fin.val_succ, succ_div', if_neg e']; rfl), Fin.snoc_castSucc]
        exact ⟨1, by simp [w', diagonalUnit_one, pmU, pm_one, Units.ext_iff]⟩
  have := hT.fin E' inferInstance
  have : Finite (X'.sf n st').J := this
  let W' : Sg E' → Equiv.Perm (Fin n) := fun σ' => W (b.symm σ').1 (b.symm σ').2
  have cnt : ∀ (ψ : SpecialFibreComponents E') (l : Fin n),
      Nat.card {k // ψ = X'.j (st' k).1 ∧ ((w' ψ k)⁻¹ l).val < (st' k).2} =
      Nat.card {k // ψ = X'.j (st' k).1 ∧ ((W' (st' k).1)⁻¹ l).val < (st' k).2} := fun ψ l => by
      have a : ∀ σ c, ψ = X'.j (b (σ, c)) ↔ AlgHom.comp ψ (inc hE') = X.j σ := fun σ c =>
        ⟨fun e => e ▸ b1 σ c, fun e => b2 (e.trans (b1 σ c).symm)⟩
      simp only [st', stS, W', w', Equiv.symm_apply_apply, a]
      refine Eq.trans (card_div' (m + 1) fun i _ => AlgHom.comp ψ (inc hE') = X.j (st i).1 ∧
        ((w (AlgHom.comp ψ (inc hE')) i)⁻¹ l).val < (st i).2) (Eq.symm (Eq.trans
        (card_div' (m + 1) fun i c => AlgHom.comp ψ (inc hE') = X.j (st i).1 ∧
          ((W (st i).1 c)⁻¹ l).val < (st i).2) (Eq.symm ?_)))
      simp only [card_fib' (fun i => (st i).1) X.j]
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) Finset.sum_comm
      split_ifs with e
      · have := hW σ l
        simp only [card_filter_univ_eq_natCard] at this
        rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, this]
        refine Finset.sum_congr rfl fun c _ => Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
        rw [i.2]
      · rfl
  obtain ⟨z₃, y1, y2, y3⟩ := s2 _ n _ (X'.sf n st') _ _ (X'.act' hF st') w' (fun _ k => W' (st' k).1) z₂
    r1 (r2.sol _ sol2) fun ψ l => (card_filter_univ_eq_natCard _).trans ((cnt ψ l).trans (card_filter_univ_eq_natCard _).symm)
  obtain ⟨t₃, v₃, x1, x2, x3⟩ := hP.dg E' X' n _ st' W' z₃ y1
  obtain ⟨t₄, x4, x5, x6⟩ := path hP hM X' st' (.head (.inl r2) y3) ρ ⟨t₂, pt2, rfl, q4⟩
  exact hE E' X' n _ st' W' t₃ v₃ ρ x1 (x2 ▸ y2) x3 ((hM.fam E' X' n _ st' t₄ t₃ x4 x1
    (by rw [x5, x2]; exact SpecialFibreDatum.isFamilyEndpoints_refl _ y2) ρ).1 x6)
end
end PadicHodge
end
