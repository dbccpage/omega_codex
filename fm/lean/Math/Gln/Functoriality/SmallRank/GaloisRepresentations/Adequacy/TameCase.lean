import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.BreuilKisinRatios
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
section

open scoped MatrixGroups Matrix
open Matrix LarsenPink.TameInertiaTriangularForm

namespace TameTaylorWilesSystems.TameAdequacy
variable {m : ℕ}

variable {K E k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField E] [NormedAlgebra K E] [IsUltrametricDist E] [FiniteDimensional K E] [IsGalois K E]
  [Field k] {c : k →+* K} {l : ℕ} [Fact l.Prime] [CharP k l] [CharP E l]

theorem core2M (h : Cst c E) (hk : ∀ a : kˣ, ∃ n : ℕ, n.Coprime l ∧ a ^ n = 1) {u : ℝ} (u0 : 0 < u)
    (u1 : u < 1) (hv : ∀ x : K, x ≠ 0 → ∃ z : ℤ, ‖x‖ = u ^ z) (Y : ℕ → GL (Fin m) E) {N₀ n₀ : ℕ}
    (hN : 0 < N₀) (per : ∀ i, Y (i + N₀) = Y i) (A : ℕ → Matrix (Fin m) (Fin m) K)
    (B : ℕ → Matrix (Fin m) (Fin m) E) (lam : ℕ → E)
    (hφ : ∀ i, (Y i).val.map (frobenius E l) = (A i).map (algebraMap K E) * (Y (i + 1)).val)
    (hA : ∀ i a b, ‖A i a b‖ ≤ 1) (hB : ∀ i a b, ‖B i a b‖ ≤ 1)
    (hBA : ∀ i, B i * (A i).map (algebraMap K E) = lam i • 1) (hlam : ∀ i, ‖lam i‖ = u ^ n₀)
    (R : (E ≃ₐ[K] E) → Matrix (Fin m) (Fin m) k)
    (hR : ∀ γ : E ≃ₐ[K] E, (Y 0).val.map γ = (Y 0).val * (R γ).map ((algebraMap K E).comp c))
    (g : E ≃ₐ[K] E) (hg : ∀ (y : E) (N c₀ : ℕ) (z : ℤ), y ≠ 0 → N.Coprime l → ‖y‖ ^ N = u ^ z →
      (g y / y) ^ c₀ = 1 → (N : ℤ) ∣ z * c₀) {Mb : ℕ} (hb : Mb * n₀ + 1 < l) {μ μ' : k}
    (h1 : (R g).charpoly.IsRoot μ) (h2 : (R g).charpoly.IsRoot μ') {c₀ : ℕ} (c0 : 0 < c₀) (c1 : c₀ ≤ Mb)
    (e : μ ^ c₀ = μ' ^ c₀) : μ = μ' := by
  classical
  set c' := (algebraMap K E).comp c with hc'
  obtain ⟨X, hX⟩ := flag h (Y 0) R hR
  set U := fun γ => X⁻¹.val * R γ * X.val with hU
  let F := fun i => iterateFrobenius k l i
  have Fs : ∀ (i : ℕ) (Z : Matrix (Fin m) (Fin m) k),
      ((Z.map (F i)).map c').map (frobenius E l) = (Z.map (F (i + 1))).map c' := fun i Z => by
    ext; simp [F, iterateFrobenius_def, frobenius_def, pow_succ, pow_mul]
  have l0 : ∀ i, lam i ≠ 0 := fun i => norm_pos_iff.1 (by rw [hlam]; positivity)
  let Z : ℕ → GL (Fin m) E := fun i => Y i * GeneralLinearGroup.map (c'.comp (F i)) X
  have Zv : ∀ i, (Z i).val = (Y i).val * (X.val.map (F i)).map c' := fun _ => rfl
  have Zφ : ∀ i, (Z i).val.map (frobenius E l) = (A i).map (algebraMap K E) * (Z (i + 1)).val :=
    fun i => by rw [Zv, Zv, Matrix.map_mul, hφ, Fs, mul_assoc]
  have Zγ : ∀ (γ : E ≃ₐ[K] E) i, (Z i).val.map γ = (Z i).val * ((U γ).map (F i)).map c' := fun γ i => by
    induction i with
    | zero =>
      have : ∀ W : Matrix (Fin m) (Fin m) k, W.map (F 0) = W := fun W => by ext; simp [F]
      rw [Zv, this, this, Matrix.map_mul, hR, show (X.val.map c').map γ = X.val.map c' by ext; simp [hc'],
        mul_assoc, mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul]
      simp [hU, ← mul_assoc]
    | succ i ih =>
      have a := congrArg (·.map (frobenius E l)) ih
      have b : ((Z i).val.map γ).map (frobenius E l) = ((Z i).val.map (frobenius E l)).map γ := by
        ext; simp [frobenius_def]
      rw [b, Matrix.map_mul, Zφ, map_fix, Fs, mul_assoc] at a
      have := congrArg (B i * ·) a
      simp only [← mul_assoc, hBA, smul_mul_assoc, one_mul] at this
      exact smul_right_injective _ (l0 i) this
  have iw := fun (W : Matrix (Fin m) (Fin m) E) hW => iwasawa (K := K) (T := W) hW m le_rfl
  choose! M hM1 hM2 using iw
  have hZ : ∀ i (γ : E ≃ₐ[K] E), ∃ V, Up m V ∧ (Z i).val.map γ = (Z i).val * V := fun i γ =>
    ⟨_, fun a b hb hab => by
      rw [map_apply, map_apply, show U γ a b = 0 from hX γ a b hb hab, map_zero, map_zero], Zγ γ i⟩
  let P : ℕ → GL (Fin m) E := fun i => GeneralLinearGroup.map (algebraMap K E) (M (Z i).val)
  have P1 : ∀ i a b, ‖(P i).val a b‖ ≤ 1 := fun i a b =>
    (norm_algebraMap' E _).trans_le ((hM1 _ (hZ i)).1 a b)
  have P2 : ∀ i a b, ‖(P i)⁻¹.val a b‖ ≤ 1 := fun i a b =>
    (norm_algebraMap' E _).trans_le ((hM1 _ (hZ i)).2 a b)
  have fr : ∀ W : Matrix (Fin m) (Fin m) E, (∀ a b, ‖W a b‖ ≤ 1) →
      ∀ a b, ‖W.map (frobenius E l) a b‖ ≤ 1 := fun W hW a b => by
    rw [map_apply, frobenius_def, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hW a b)
  let T : ℕ → GL (Fin m) E := fun i => P i * Z i
  have Tu : ∀ i, Up m (T i).val := fun i => hM2 _ (hZ i)
  have Tφ : ∀ i, Up m ((T i).val.map (frobenius E l)) := fun i a b x y => by simp [Tu i a b x y]
  have T0 : ∀ i a, (T i).val a a ≠ 0 := fun i a => by
    have := (T i).det_ne_zero
    rw [det_of_upperTriangular fun a b hab => Tu i a b b.2 hab] at this
    exact Finset.prod_ne_zero_iff.1 this a (Finset.mem_univ _)
  obtain ⟨⟨N₁, N1, hN1⟩, -⟩ := periodic hk fun ab : Fin m × Fin m => X.val ab.1 ab.2
  have bd : ∀ a, ‖(T 0).val a a‖ ≤ 1 ∧ u ^ n₀ ≤ ‖(T 0).val a a‖ ^ (l - 1) := fun a => by
    refine seq_bound (r := fun i => ‖(T i).val a a‖) (Fact.out : l.Prime).one_lt (mul_pos N1 hN)
      (by positivity) (fun i => norm_pos_iff.2 (T0 i a)) (fun i => ?_) (fun i => ?_) ?_
    · have := tri_diag (Q := (P i).val.map (frobenius E l) * (A i).map (algebraMap K E) * (P (i + 1))⁻¹.val)
        (Tφ i) (Tu (i + 1)) (T _).det_ne_zero (by
          simp only [T, Units.val_mul, Matrix.map_mul, Zφ, mul_assoc, Units.inv_mul_cancel_left]) a
      rw [← norm_pow, ← frobenius_def, ← map_apply (f := frobenius E l), this, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mul_le (mul_le (fr _ (P1 i)) fun a b =>
        (norm_algebraMap' E _).trans_le (hA i a b)) (P2 _) a a)
    · have := tri_diag (P := lam i • (T (i + 1)).val)
        (Q := (P (i + 1)).val * B i * (P i)⁻¹.val.map (frobenius E l))
        (fun a b x y => by simp [Tu (i + 1) a b x y]) (Tφ i)
        (GeneralLinearGroup.map (frobenius E l) (T i)).det_ne_zero (by
          rw [mul_assoc, ← Matrix.map_mul]
          simp only [T, Units.val_mul, Units.inv_mul_cancel_left, Zφ]
          rw [mul_assoc, ← mul_assoc (B i), hBA]; simp) a
      rw [← hlam i, ← norm_pow, ← frobenius_def, ← map_apply (f := frobenius E l), ← norm_mul,
        show lam i * (T (i + 1)).val a a = _ from this, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mul_le (mul_le (P1 _) (hB i)) (fr _ (P2 i)) a a)
    · have y : ∀ j, Y (j * N₀) = Y 0 := fun j => by
        induction j with
        | zero => simp
        | succ j ih => rw [Nat.succ_mul, per, ih]
      have : Z (N₁ * N₀) = Z 0 := Units.ext (by
        rw [Zv, Zv, y]; congr 2; ext a b; simpa [F, iterateFrobenius_def] using hN1 (a, b) N₀)
      simp only [T, P, this]
  have Tγ : ∀ (γ : E ≃ₐ[K] E) a, γ ((T 0).val a a) = (T 0).val a a * c' (U γ a a) := fun γ a => by
    have e1 : (T 0).val.map γ = (T 0).val * ((U γ).map (F 0)).map c' :=
      (map_fix γ _ _).trans (by rw [Zγ, ← mul_assoc]; rfl)
    have := congrFun (congrFun e1 a) a
    rw [map_apply, mul_apply, Finset.sum_eq_single a _ (by simp)] at this
    · simpa [F] using this
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with x | x
      · rw [Tu 0 a b b.2 x, zero_mul]
      · rw [map_apply, map_apply, show U γ b a = 0 from hX γ b a a.2 x, map_zero, map_zero, mul_zero]
  have U0 : ∀ γ a, U γ a a ≠ 0 := fun γ a x => by
    have := Tγ γ a
    rw [x, map_zero, mul_zero, map_eq_zero] at this
    exact T0 0 a this
  obtain ⟨-, N, N1, hN2⟩ := periodic hk fun x : (E ≃ₐ[K] E) × Fin m => U x.1 x.2 x.2
  have rt : ∀ ν, (R g).charpoly.IsRoot ν → ∃ a, ν = U g a a := fun ν x => by
    rw [← charpoly_units_conj' X, ← coe_units_inv, charpoly_of_upperTriangular _ fun a b hab => hX g a b b.2 hab,
      Polynomial.isRoot_prod] at x
    obtain ⟨a, -, x⟩ := x
    exact ⟨a, by simpa [sub_eq_zero, hU] using x⟩
  obtain ⟨a, rfl⟩ := rt _ h1
  obtain ⟨b, rfl⟩ := rt _ h2
  set y := (T 0).val a a / (T 0).val b b with hy
  have y0 : y ≠ 0 := div_ne_zero (T0 0 a) (T0 0 b)
  have yγ : ∀ γ : E ≃ₐ[K] E, γ y / y = c' (U γ a a / U γ b b) := fun γ => by
    have := T0 0 a; have := T0 0 b
    rw [hy, map_div₀, Tγ, Tγ, map_div₀]; field_simp
  obtain ⟨w, hw⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (y ^ N)).2 fun γ => by
    rw [map_pow, ← div_eq_one_iff_eq (pow_ne_zero _ y0), ← div_pow, yγ, ← map_pow, div_pow,
      hN2 (γ, a) (U0 _ _), hN2 (γ, b) (U0 _ _), div_one, map_one]
  obtain ⟨z, hz⟩ := hv w (by rintro rfl; exact pow_ne_zero _ y0 (by rw [← hw, map_zero]))
  rw [← norm_algebraMap' E, hw, norm_pow] at hz
  have dv := hg y N c₀ z y0 N1 hz (by rw [yγ, ← map_pow, div_pow, e, div_self (pow_ne_zero _ (U0 _ _)), map_one])
  have Np : 0 < N := Nat.pos_of_ne_zero fun x => by
    rw [x] at N1; exact (Fact.out : l.Prime).ne_one (by simpa using N1)
  have key : ∀ (a b : Fin m) (z : ℤ), ‖(T 0).val a a / (T 0).val b b‖ ^ N = u ^ z →
      z * (l - 1 : ℕ) ≤ n₀ * N := fun a b z hz => by
    rw [← zpow_le_zpow_iff_right_of_lt_one₀ u0 u1, _root_.zpow_mul u z, ← hz, ← Nat.cast_mul, zpow_natCast,
      zpow_natCast, ← pow_mul, mul_comm N, pow_mul, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ((bd a).2.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)) _
    rw [norm_div]
    exact le_div_self (norm_nonneg _) (norm_pos_iff.2 (T0 0 b)) (bd b).1
  have k1 := key a b z hz
  have k2 := key b a (-z) (by rw [_root_.zpow_neg, ← hz, hy, ← inv_pow, ← norm_inv, inv_div])
  have z0 : z = 0 := by
    have : |z * c₀| < N := by
      have l1 : (Mb : ℤ) * n₀ < (l - 1 : ℕ) := by exact_mod_cast (by omega : Mb * n₀ < l - 1)
      have a1 : |z| * (l - 1 : ℕ) ≤ n₀ * N := by rcases abs_cases z with x | x <;> rw [x.1] <;> assumption
      have c2 : (c₀ : ℤ) ≤ Mb := by exact_mod_cast c1
      have : (0 : ℤ) < N := by exact_mod_cast Np
      rw [abs_mul, Nat.abs_cast]
      by_contra x
      have x := (not_lt.1 x).trans (mul_le_mul_of_nonneg_left c2 (abs_nonneg z))
      nlinarith [abs_nonneg z, mul_le_mul_of_nonneg_right x (Nat.cast_nonneg (α := ℤ) (l - 1)),
        mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℤ) Mb)]
    simpa [c0.ne'] using Int.eq_zero_of_abs_lt_dvd dv this
  rw [z0, zpow_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) Np.ne'] at hz
  have := h.sub g hz.le
  rw [show g y - y = (g y / y - 1) * y by field_simp, norm_mul, hz, mul_one, yγ, ← map_one c', ← map_sub] at this
  by_contra ne
  rw [hc', RingHom.comp_apply, norm_algebraMap', h.one _ (sub_ne_zero.2 fun x =>
    ne ((div_eq_one_iff_eq (U0 _ _)).1 x))] at this
  exact lt_irrefl _ this


end TameTaylorWilesSystems.TameAdequacy
end
section

open scoped MatrixGroups Matrix
open Matrix Polynomial LarsenPink.TameInertiaTriangularForm

namespace TameTaylorWilesSystems.TameAdequacy
variable {m l : ℕ} [Fact l.Prime] {k : Type} [Field k]

variable {K L : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField L] [NormedAlgebra K L] [IsUltrametricDist L] [IsAlgClosed k] [CharP k l] [CharP L l]
  {c : k →+* K}

theorem core15M (h : Cst c L) (hk : ∀ a : kˣ, ∃ n : ℕ, n.Coprime l ∧ a ^ n = 1) {u : K} (u0 : u ≠ 0)
    (u1 : ‖u‖ < 1) (hv : ∀ x : K, x ≠ 0 → ∃ z : ℤ, ‖x‖ = ‖u‖ ^ z) (Y : ℕ → GL (Fin m) L) {N₀ n₀ : ℕ}
    (hN : 0 < N₀) (per : ∀ i, Y (i + N₀) = Y i) (A : ℕ → Matrix (Fin m) (Fin m) K)
    (B : ℕ → Matrix (Fin m) (Fin m) L) (lam : ℕ → L)
    (hφ : ∀ i, (Y i).val.map (frobenius L l) = (A i).map (algebraMap K L) * (Y (i + 1)).val)
    (hA : ∀ i a b, ‖A i a b‖ ≤ 1) (hB : ∀ i a b, ‖B i a b‖ ≤ 1)
    (hBA : ∀ i, B i * (A i).map (algebraMap K L) = lam i • 1) (hlam : ∀ i, ‖lam i‖ = ‖u‖ ^ n₀)
    (g : L →ₐ[K] L) (R : Matrix (Fin m) (Fin m) k)
    (hR : (Y 0).val.map g = (Y 0).val * R.map ((algebraMap K L).comp c))
    (hg : ∀ (y : L) (N c₀ : ℕ) (z : ℤ), y ≠ 0 → N.Coprime l → ‖y‖ ^ N = ‖u‖ ^ z →
      (g y / y) ^ c₀ = 1 → (N : ℤ) ∣ z * c₀) {Mb : ℕ} (hb : Mb * n₀ + 1 < l) {μ μ' : k}
    (h1 : R.charpoly.IsRoot μ) (h2 : R.charpoly.IsRoot μ') {c₀ : ℕ} (c0 : 0 < c₀) (c1 : c₀ ≤ Mb)
    (e : μ ^ c₀ = μ' ^ c₀) : μ = μ' := by
  classical
  have : CharP K l := (algebraMap K L).charP (algebraMap K L).injective l
  have y : ∀ j i, Y (i + N₀ * j) = Y i := fun j i => by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, ← add_assoc, per, ih]
  let S : Set L := {x | ∃ i a b, (Y i).val a b = x}
  have Sf : S.Finite := (Set.finite_range fun x : Fin N₀ × Fin m × Fin m =>
      (Y x.1).val x.2.1 x.2.2).subset (by
    rintro _ ⟨i, a, b, rfl⟩
    exact ⟨(⟨i % N₀, Nat.mod_lt _ hN⟩, a, b), by simp only [← y (i / N₀) (i % N₀), Nat.mod_add_div]⟩)
  have dA : ∀ i, IsUnit (A i).det := fun i => Ne.isUnit fun x => by
    have := congrArg det (hφ i)
    rw [det_mul, show ((A i).map (algebraMap K L)).det = _ from ((algebraMap K L).map_det _).symm, x,
      map_zero, zero_mul] at this
    exact (GeneralLinearGroup.map (frobenius L l) (Y i)).det_ne_zero this
  have W1 : ∀ x ∈ Submodule.span K S, x ^ l ∈ Submodule.span K S := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, a, b, rfl⟩ := hx
      rw [show (Y i).val a b ^ l = _ from congrFun (congrFun (hφ i) a) b, mul_apply]
      exact Submodule.sum_mem _ fun j _ => by
        rw [map_apply, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, _, rfl⟩)
    | zero => simp [(Fact.out : l.Prime).ne_zero]
    | add x y _ _ a b => rw [add_pow_char]; exact add_mem a b
    | smul a x _ b => rw [_root_.smul_pow]; exact Submodule.smul_mem _ _ b
  have alg : ∀ x ∈ S, IsIntegral K x := fun x hx => IsAlgebraic.isIntegral (by
    by_contra t
    have W2 : ∀ n, x ^ l ^ n ∈ Submodule.span K S := fun n => by
      induction n with
      | zero => simpa using Submodule.subset_span hx
      | succ n ih => rw [pow_succ, pow_mul]; exact W1 _ ih
    have li := (linearIndependent_powers_iff_aeval (R := K) (LinearMap.mulLeft K x) (1 : L)).2 fun p hp => by
      by_contra p0
      refine t ⟨p, p0, ?_⟩
      rwa [show LinearMap.mulLeft K x = Algebra.lmul K L x from rfl, aeval_algHom_apply,
        Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one] at hp
    have := FiniteDimensional.span_of_finite K Sf
    refine Module.Finite.not_linearIndependent_of_infinite (R := K)
      (fun n : ℕ => (⟨_, W2 n⟩ : Submodule.span K S)) (LinearIndependent.of_comp (Submodule.subtype _) ?_)
    have := li.comp (l ^ ·) (Nat.pow_right_injective (Fact.out : l.Prime).two_le)
    simp only [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one] at this
    exact this)
  have sep : ∀ x ∈ S, IsSeparable K x := by
    have : ∀ x ∈ S, ∃ n, x ^ l ^ n ∈ separableClosure K L := fun x hx => by
      obtain ⟨p, hp, n, e⟩ := (minpoly.irreducible (alg x hx)).hasSeparableContraction l
      refine ⟨n, hp.of_dvd (minpoly.dvd K _ ?_)⟩
      rw [← expand_aeval, e, minpoly.aeval]
    choose! n hn using this
    obtain ⟨M, hM⟩ := (Sf.image n).bddAbove
    have q : ∀ j i, (∀ a b, (Y i).val a b ^ l ^ j ∈ separableClosure K L) →
        ∀ a b, (Y (i + j)).val a b ∈ separableClosure K L := fun j => by
      induction j with
      | zero => intro i h; simpa using h
      | succ j ih =>
        intro i h
        rw [add_comm j, ← add_assoc]
        refine ih (i + 1) fun a b => ?_
        have : (Y (i + 1)).val = (A i)⁻¹.map (algebraMap K L) * (Y i).val.map (frobenius L l) := by
          rw [hφ, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (dA i)]; simp
        rw [this, mul_apply, sum_pow_char_pow]
        refine sum_mem fun x _ => ?_
        rw [mul_pow, map_apply, map_apply, ← map_pow, frobenius_def, ← pow_mul, ← pow_succ']
        exact mul_mem (IntermediateField.algebraMap_mem _ _) (h x b)
    rintro _ ⟨i, a, b, rfl⟩
    rw [← y M i]
    refine q (N₀ * M) i (fun a b => ?_) a b
    have hx : (Y i).val a b ∈ S := ⟨_, _, _, rfl⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((hM ⟨_, hx, rfl⟩).trans (Nat.le_mul_of_pos_left M hN))
    rw [hd, pow_add, pow_mul]; exact pow_mem (hn _ hx) _
  let E := IntermediateField.adjoin K S
  have : Finite S := Sf
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin alg
  have : Algebra.IsSeparable K E := (IntermediateField.isSeparable_adjoin_iff_isSeparable K L).2 sep
  let Y0 : ℕ → Matrix (Fin m) (Fin m) E := fun i => of fun a b =>
    ⟨(Y i).val a b, IntermediateField.subset_adjoin _ _ ⟨_, _, _, rfl⟩⟩
  let YE : ℕ → GL (Fin m) E := fun i => GeneralLinearGroup.mkOfDetNeZero (Y0 i) fun x =>
    (Y i).det_ne_zero ((E.val.toRingHom.map_det (Y0 i)).symm.trans (by rw [x, map_zero]))
  have inj : ∀ {P Q : Matrix (Fin m) (Fin m) E}, P.map E.val = Q.map E.val → P = Q := fun e =>
    Matrix.map_injective Subtype.val_injective e
  have perE : ∀ i, YE (i + N₀) = YE i := fun i => Units.ext (inj (congrArg Units.val (per i)))
  have φE : ∀ i, (YE i).val.map (frobenius E l) = (A i).map (algebraMap K E) * (YE (i + 1)).val :=
    fun i => inj (by rw [Matrix.map_mul]; exact hφ i)
  have aut : ∀ {Ω : Type} [Field Ω] [Algebra K Ω] [CharP Ω l] (ι σ : E →ₐ[K] Ω),
      ∃ γ : E ≃ₐ[K] E, ∀ x, ι (γ x) = σ x := fun {Ω} _ _ _ ι σ => by
    have r : ∀ x, σ x ∈ ι.fieldRange := fun ⟨x, hx⟩ => by
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, a, b, rfl⟩ := hx
        obtain ⟨R, hR⟩ := sol c YE hN perE A φE ι σ i
        refine (congrArg (· ∈ ι.fieldRange) (congrFun (congrFun hR a) b)).mpr ?_
        rw [mul_apply]
        exact sum_mem fun j _ => mul_mem ⟨_, rfl⟩ (IntermediateField.algebraMap_mem _ _)
      | algebraMap r => exact (σ.commutes r).symm ▸ IntermediateField.algebraMap_mem _ _
      | add x y a b p q => exact (map_add σ ⟨x, a⟩ ⟨y, b⟩).symm ▸ add_mem p q
      | mul x y a b p q => exact (map_mul σ ⟨x, a⟩ ⟨y, b⟩).symm ▸ mul_mem p q
      | inv x a p => exact (map_inv₀ σ ⟨x, a⟩).symm ▸ inv_mem p
    let f : E →ₐ[K] E := (AlgEquiv.ofInjectiveField ι).symm.toAlgHom.comp (σ.codRestrict ι.range r)
    exact ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun x =>
      congrArg Subtype.val ((AlgEquiv.ofInjectiveField ι).apply_symm_apply ⟨σ x, r x⟩)⟩
  have : IsGalois K E := IsGalois.of_card_aut_eq_finrank K E (by
    rw [← AlgHom.card K E (AlgebraicClosure E), ← Nat.card_eq_fintype_card]
    let ι := IsScalarTower.toAlgHom K E (AlgebraicClosure E)
    refine Nat.card_eq_of_bijective (fun γ => ι.comp γ) ⟨fun a b e => AlgEquiv.ext fun x =>
      ι.injective (DFunLike.congr_fun e x), fun σ => ?_⟩
    obtain ⟨γ, h⟩ := aut ι σ
    exact ⟨γ, AlgHom.ext h⟩)
  obtain ⟨γ, hγ⟩ := aut E.val (g.comp E.val)
  choose R' hR' using fun γ : E ≃ₐ[K] E => sol c YE hN perE A φE (AlgHom.id K E) γ 0
  have eR : R' γ = R := by
    have := congrArg (·.map E.val) (hR' γ)
    simp only [Matrix.map_mul] at this
    have := (Y 0).isUnit.mul_left_cancel (hR.symm.trans ((Matrix.ext fun a b => (hγ _).symm).trans this))
    exact (Matrix.map_injective ((algebraMap K L).comp c).injective this).symm
  refine core2M (E := E) (c := c) ⟨h.one, fun x hx => h.res x hx⟩ hk (norm_pos_iff.2 u0) u1 hv YE hN perE A
    (fun i => (u ^ n₀ • (A i)⁻¹).map (algebraMap K E)) (fun _ => algebraMap K E (u ^ n₀)) φE hA
    (fun i a b => ?_) (fun i => ?_) (fun _ => by rw [norm_algebraMap', norm_pow]) R' hR' γ
    (fun y N c₀ z y0 a b d => hg y N c₀ z (by simpa using y0) a b ?_) hb (eR ▸ h1) (eR ▸ h2) c0 c1 e
  · have : B i = lam i • (A i)⁻¹.map (algebraMap K L) := by
      have := congrArg (· * (A i)⁻¹.map (algebraMap K L)) (hBA i)
      simp only [mul_assoc, ← Matrix.map_mul, mul_nonsing_inv _ (dA i)] at this
      simpa using this
    have := this ▸ hB i a b
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hlam, map_apply, norm_algebraMap'] at this
    rwa [map_apply, norm_algebraMap', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  · rw [← Matrix.map_mul, smul_mul_assoc, nonsing_inv_mul _ (dA i)]
    ext a b; simp [one_apply]; split_ifs <;> simp
  · have := congrArg E.val d
    rwa [map_pow, map_div₀, hγ, map_one] at this


end TameTaylorWilesSystems.TameAdequacy
end
section

open scoped MatrixGroups Matrix
open Matrix Polynomial UniformSpace LarsenPink.TameInertiaTriangularForm

namespace TameTaylorWilesSystems.TameAdequacy
variable {m l : ℕ} [Fact l.Prime] {k L : Type} [Field k] [NormedField L] [IsUltrametricDist L]
  [IsAlgClosed k] [CharP k l] [CharP L l]

theorem core1M (c : k →+* L) (hc : ∀ a, a ≠ 0 → ‖c a‖ = 1) (res : ∀ x : L, ‖x‖ ≤ 1 → ∃ a, ‖x - c a‖ < 1)
    (hk : ∀ a : kˣ, ∃ n : ℕ, n.Coprime l ∧ a ^ n = 1) {u : L} (u0 : u ≠ 0)
    (u1 : ‖u‖ < 1) (Y : ℕ → GL (Fin m) L) {N₀ n₀ : ℕ}
    (hN : 0 < N₀) (per : ∀ i, Y (i + N₀) = Y i) (A B : ℕ → Matrix (Fin m) (Fin m) L) (lam : ℕ → L)
    (hφ : ∀ i, (Y i).val.map (frobenius L l) = A i * (Y (i + 1)).val)
    (hA : ∀ i a b, ∀ ε > 0, ∃ P : k[X], ‖A i a b - P.eval₂ c u‖ < ε) (hB : ∀ i a b, ‖B i a b‖ ≤ 1)
    (hBA : ∀ i, B i * A i = lam i • 1) (hlam : ∀ i, ‖lam i‖ = ‖u‖ ^ n₀)
    (g : L →+* L) (g0 : ∀ x, ‖g x‖ = ‖x‖) (g1 : ∀ a, g (c a) = c a) (g2 : g u = u)
    (R : Matrix (Fin m) (Fin m) k) (hR : (Y 0).val.map g = (Y 0).val * R.map c)
    (hg : ∀ (y : L) (N c₀ : ℕ) (z : ℤ), y ≠ 0 → N.Coprime l → ‖y‖ ^ N = ‖u‖ ^ z →
      ‖(g y / y) ^ c₀ - 1‖ < 1 → (N : ℤ) ∣ z * c₀) {Mb : ℕ} (hb : Mb * n₀ + 1 < l) {μ μ' : k}
    (h1 : R.charpoly.IsRoot μ) (h2 : R.charpoly.IsRoot μ') {c₀ : ℕ} (c0 : 0 < c₀) (c1 : c₀ ≤ Mb)
    (e : μ ^ c₀ = μ' ^ c₀) : μ = μ' := by
  let ι : L →+* Completion L := Completion.coeRingHom
  have nι : ∀ x, ‖ι x‖ = ‖x‖ := Completion.norm_coe
  have : IsUltrametricDist (Completion L) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
      induction x, y using Completion.induction_on₂ with
      | hp => exact isClosed_le (by fun_prop) (by fun_prop)
      | ih x y =>
        rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
        exact IsUltrametricDist.norm_add_le_max _ _
  have : CharP (Completion L) l := charP_of_injective_ringHom ι.injective l
  have dense : ∀ (y : Completion L), ∀ ε > 0, ∃ x, ‖ι x - y‖ < ε := fun y ε h => by
    obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_dist_lt y h
    exact ⟨x, by rwa [dist_comm, dist_eq_norm] at hx⟩
  have gi : Isometry g := AddMonoidHomClass.isometry_of_norm g g0
  let G := Completion.mapRingHom g gi.continuous
  have Gι : ∀ x, G (ι x) = ι (g x) := Completion.mapRingHom_coe gi.continuous
  have Gc : Continuous G := Completion.continuous_map
  have G0 : ∀ x, ‖G x‖ = ‖x‖ := fun x => by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq Gc.norm continuous_norm
    | ih x => exact (congrArg norm (Gι x)).trans ((nι _).trans ((g0 x).trans (nι x).symm))
  let c' := ι.comp c
  let K₀ := Subfield.closure (Set.range c' ∪ {ι u})
  let K := K₀.topologicalClosure
  have pK : ∀ P : k[X], P.eval₂ c' (ι u) ∈ K₀ := fun P => by
    rw [eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (Subfield.subset_closure (.inl ⟨_, rfl⟩))
      (pow_mem (Subfield.subset_closure (.inr rfl)) _)
  have hc' : ∀ a, a ≠ 0 → ‖c' a‖ = 1 := fun a h => (nι _).trans (hc a h)
  have v0 : ∀ x ∈ K₀, x ≠ 0 → ∃ z : ℤ, ‖x‖ = ‖u‖ ^ z := fun x hx x0 => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hx
    have le : Subring.closure (Set.range c' ∪ {ι u}) ≤ (eval₂RingHom c' (ι u)).range :=
      Subring.closure_le.2 (by
        rintro _ (⟨a, rfl⟩ | rfl)
        exacts [⟨C a, by simp⟩, ⟨X, by simp⟩])
    obtain ⟨P, rfl⟩ := le ha
    obtain ⟨Q, rfl⟩ := le hb
    obtain ⟨n, hn⟩ := (poly_norm c' hc' ((nι u).trans_lt u1) P).2 (by rintro rfl; simp at x0)
    obtain ⟨n', hn'⟩ := (poly_norm c' hc' ((nι u).trans_lt u1) Q).2 (by rintro rfl; simp at x0)
    exact ⟨n - n', by
      rw [norm_div, coe_eval₂RingHom, hn, hn', nι, zpow_sub₀ (norm_ne_zero_iff.2 u0), zpow_natCast,
        zpow_natCast]⟩
  let uK : K := ⟨ι u, K₀.le_topologicalClosure (Subfield.subset_closure (.inr rfl))⟩
  have nu : ‖uK‖ = ‖u‖ := nι u
  let _ : NontriviallyNormedField K := ⟨uK⁻¹, by
    rw [norm_inv, nu]; exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 u0, u1⟩⟩
  have : CompleteSpace K := K₀.isClosed_topologicalClosure.completeSpace_coe
  let _ : NormedAlgebra K (Completion L) := ⟨fun a x => (norm_mul (a : Completion L) x).le⟩
  let cK : k →+* K := c'.codRestrict K fun a =>
    K₀.le_topologicalClosure (Subfield.subset_closure (.inl ⟨_, rfl⟩))
  have AK : ∀ i a b, ι (A i a b) ∈ K := fun i a b => Metric.mem_closure_iff.2 fun ε h => by
    obtain ⟨P, hP⟩ := hA i a b ε h
    exact ⟨_, pK P, by rwa [dist_eq_norm, ← hom_eval₂, ← map_sub, nι]⟩
  have fx : ∀ x ∈ K, G x = x := fun x hx => by
    have : K₀ ≤ G.eqLocusField (RingHom.id _) := Subfield.closure_le.2 (by
      rintro _ (⟨a, rfl⟩ | rfl)
      exacts [(Gι _).trans (congrArg ι (g1 a)), (Gι _).trans (congrArg ι g2)])
    exact closure_minimal this (isClosed_eq Gc continuous_id) hx
  refine core15M (K := K) (L := Completion L) (c := cK) (u := uK) (n₀ := n₀) ⟨hc', fun x hx => ?_⟩ hk
    (norm_pos_iff.1 (nu ▸ norm_pos_iff.2 u0)) (nu ▸ u1) (fun x x0 => ?_)
    (fun i => GeneralLinearGroup.map ι (Y i)) hN (fun i => by rw [per])
    (fun i => of fun a b => ⟨_, AK i a b⟩) (fun i => (B i).map ι) (fun i => ι (lam i)) (fun i => ?_)
    (fun i a b => ?_) (fun i a b => (nι _).trans_le (hB i a b)) (fun i => ?_)
    (fun i => by rw [nι, hlam, nu]) ⟨G, fun a => fx a a.2⟩ R ?_ (fun y N c₀ z y0 a b d => ?_)
    hb h1 h2 c0 c1 e
  · obtain ⟨y, hy⟩ := dense x 1 one_pos
    have : ‖y‖ ≤ 1 := by
      rw [← nι, ← sub_add_cancel (ι y) x]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy.le hx)
    obtain ⟨a, ha⟩ := res y this
    refine ⟨a, ?_⟩
    rw [show x - algebraMap K _ (cK a) = ι (y - c a) + -(ι y - x) by
      rw [map_sub]; change x - ι (c a) = _; ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [nι]) (by rwa [norm_neg]))
  · have x0 : (x : Completion L) ≠ 0 := fun e => x0 (Subtype.ext e)
    obtain ⟨y, hy, h⟩ := Metric.mem_closure_iff.1 x.2 _ (norm_pos_iff.2 x0)
    rw [dist_comm, dist_eq_norm] at h
    have := norm_near h
    obtain ⟨z, hz⟩ := v0 y hy (norm_pos_iff.1 (this ▸ norm_pos_iff.2 x0))
    exact ⟨z, this.symm.trans (nu ▸ hz)⟩
  · have := congrArg (·.map ι) (hφ i)
    simp only [Matrix.map_mul] at this
    refine Eq.trans ?_ this
    ext a b; simp [frobenius_def]
  · obtain ⟨P, hP⟩ := hA i a b 1 one_pos
    change ‖ι _‖ ≤ 1
    rw [nι, ← sub_add_cancel (A i a b) (P.eval₂ c u)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.le (poly_norm c hc u1 P).1)
  · have := congrArg (·.map ι) (hBA i)
    simp only [Matrix.map_mul] at this
    refine this.trans ?_
    ext a b; simp [one_apply]; split_ifs <;> simp
  · have := congrArg (·.map ι) hR
    simp only [Matrix.map_mul] at this
    exact (Matrix.ext fun a b => Gι _).trans this
  · obtain ⟨x, hx⟩ := dense y _ (norm_pos_iff.2 y0)
    have n1 := norm_near hx
    have x0 : ι x ≠ 0 := norm_pos_iff.1 (n1 ▸ norm_pos_iff.2 y0)
    have w : ‖ι x / y - 1‖ < 1 := by
      rwa [div_sub_one y0, norm_div, div_lt_one (norm_pos_iff.2 y0)]
    have w' : ‖G (ι x / y) - 1‖ < 1 := by rwa [← map_one G, ← map_sub, G0]
    refine hg x N c₀ z (by simpa using x0) a (by rw [← nι, n1, b, nu]) ?_
    have d : (G y / y) ^ c₀ = 1 := d
    have : G y ≠ 0 := (_root_.map_ne_zero G).2 y0
    rw [← nι, map_sub, map_pow, map_one, map_div₀, ← Gι, show G (ι x) / ι x =
      (G y / y) * (G (ι x / y) * (ι x / y)⁻¹) by rw [map_div₀]; field_simp, mul_pow, d, one_mul]
    exact near_pow (near_mul w' (near_inv w)) _


end TameTaylorWilesSystems.TameAdequacy
end
section

open scoped Matrix TensorProduct NNReal
open PadicHodge PadicHodge.T AutomorphyLiftingStatement Matrix Topology LarsenPink LarsenPink.TameInertiaTriangularForm

namespace TameTaylorWilesSystems.TameAdequacy
variable {p : ℕ} [Fact p.Prime]

def LocRatioM (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n h e Mb : ℕ) (K E : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (OE E)) (π : Qp p) (g : Γ p),
    FiniteDimensional ℚ_[p] K → FiniteDimensional ℚ_[p] E → (∀ γ : Γ p, ∀ a ∈ K, γ a ∈ E) →
    Crys K.fixingSubgroup (fun g => Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ g)) →
    (∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace K.fixingSubgroup
      (fun g => Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ g)) γ i) ≠ 0 → 0 ≤ i ∧ i ≤ h) →
    IsUnif K π → ‖π‖ ^ e = ‖(p : Qp p)‖ → Mb * (e * h) + 1 < p → g ∈ K.fixingSubgroup →
    (∀ x : Qp p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1) →
    (∀ N : ℕ, N.Coprime p → ∀ z : Qp p, z ^ N = π → IsPrimitiveRoot (g z / z) N) →
    ∀ μ μ' : kl p, ((ρ g).val.map (integersToResidueClosure E)).charpoly.IsRoot μ →
      ((ρ g).val.map (integersToResidueClosure E)).charpoly.IsRoot μ' → ∀ c : ℕ, 0 < c → c ≤ Mb → μ ^ c = μ' ^ c → μ = μ'

theorem loc1M (hE : EmertonGeeBreuilKisinModules p) (F : TiltProperties p) {n h e : ℕ} {K E : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (OE E)} {π : Qp p}
    {g : Γ p} (hK : FiniteDimensional ℚ_[p] K) (hE' : FiniteDimensional ℚ_[p] E)
    (hKE : ∀ γ : Γ p, ∀ a ∈ K, γ a ∈ E)
    (cr : Crys K.fixingSubgroup fun g => GeneralLinearGroup.map (OE E).val.toRingHom (ρ g))
    (ht : ∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace K.fixingSubgroup
      (fun g => GeneralLinearGroup.map (OE E).val.toRingHom (ρ g)) γ i) ≠ 0 → 0 ≤ i ∧ i ≤ h)
    (hπ : IsUnif K π) (he : ‖π‖ ^ e = ‖(p : Qp p)‖) {Mb : ℕ} (hb : Mb * (e * h) + 1 < p)
    (hg : g ∈ K.fixingSubgroup) (a : Inert g)
    (gen : ∀ N : ℕ, N.Coprime p → ∀ z : Qp p, z ^ N = π → IsPrimitiveRoot (g z / z) N)
    {u : Fl p} (u1 : (u.untilt : ℂ_[p]) = π) (u2 : σF g u = u) {μ μ' : kl p}
    (h1 : (((ρ g)⁻¹.val.map (integersToResidueClosure E))ᵀ).charpoly.IsRoot μ)
    (h2 : (((ρ g)⁻¹.val.map (integersToResidueClosure E))ᵀ).charpoly.IsRoot μ') {c₀ : ℕ} (c0 : 0 < c₀) (c1 : c₀ ≤ Mb)
    (e' : μ ^ c₀ = μ' ^ c₀) : μ = μ' := by
  obtain ⟨Y, 𝒜, ℬ, y1, y2, y3, y4⟩ := hE n h K E ρ π u (ep p) hK hE' hKE cr ht hπ u1 F.ep.1 F.ep.2
  obtain ⟨U, y4, y5⟩ := y4 g hg
  have z : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (M : Matrix (Fin n) (Fin n) S),
      M * (1 + x • (0 : Matrix (Fin n) (Fin n) R)).map f = M := fun f x M => by simp
  rw [y5 u2] at y4
  replace y4 := y4.trans (z (coeffTensorMap _ ainfToWittTilt).toRingHom _ _)
  obtain ⟨c⟩ := exists_c F
  let ι := algebraMap (Fl p) (Cfl p)
  choose T hT using fun i : ℕ => exists_T (c.comp ((iterateFrobenius (kl p) p i).comp (integersToResidueClosure E)))
  simp only [RingHom.comp_apply, iterateFrobenius_def] at hT
  choose N N1 N2 using T5 hT
  have nu : aC F (ι u) = ‖π‖ := by rw [aC_alg, nF, u1, PadicComplex.norm_extends]
  let _ : NormedField (Cfl p) := (aC F).toNormedField
  have : IsUltrametricDist (Cfl p) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (aC_add F)
  let S : ℕ → OE E ⊗[ℤ_[p]] Ainf p →+* Cfl p := fun i => (T (i + 1)).comp (coeffTensorMap _ ainfToWittTilt).toRingHom
  let Z : ℕ → GL (Fin n) (Cfl p) := fun i => GeneralLinearGroup.mkOfDetNeZero (Y.val.map (T i))ᵀ (by
    rw [det_transpose]; exact (GeneralLinearGroup.map (T i) Y).det_ne_zero)
  have Zv : ∀ i, (Z i).val = (Y.val.map (T i))ᵀ := fun _ => rfl
  refine core1M (l := p) (u := ι u) (n₀ := e * h) c (c_one F c) (fun x hx => ?_) GaloisComparison.fin_order_kl
    ((aC F).pos_iff.1 (nu ▸ norm_pos_iff.2 hπ.2.1)) (nu.trans_lt hπ.2.2.1) Z
    (N₀ := ∏ ab : Fin n × Fin n, N (Y.val ab.1 ab.2)) (Finset.prod_pos fun _ _ => N1 _)
    (fun i => Units.ext ?_) (fun i => (𝒜.map (S i))ᵀ) (fun i => (ℬ.map (S i))ᵀ)
    (fun i => S i (1 ⊗ₜ (xi p ^ h))) (fun i => ?_) (fun i a b => T6 F (hT _) (by simp)
      ((aC_alg F u).symm.trans_lt (nu.trans_lt hπ.2.2.1)) _ (y1 b a))
    (fun i a b => T4 F (hT _) _) (fun i => ?_) (fun i => ?_) (σL g) (aC_σ F g) (c_fix F c a) (by rw [σL_alg, u2]) _ ?_
    (fun y N c z y0 x b d => gen_L F a hπ.2.1 gen y0 x (nu ▸ b) d) hb h1 h2 c0 c1 e'
  · obtain ⟨y, rfl⟩ := aC_int F hx
    obtain ⟨a, f, b, d⟩ := F.pi0 y
    obtain ⟨β, hβ⟩ := c_mem c _ f b d
    exact ⟨β, by rw [hβ, ← map_sub]; exact (aC_alg F _).trans_lt a⟩
  · ext a b
    obtain ⟨j, hj⟩ := Finset.dvd_prod_of_mem (fun ab : Fin n × Fin n => N (Y.val ab.1 ab.2))
      (Finset.mem_univ (b, a))
    rw [Zv, Zv, hj]; exact N2 _ _ _
  · exact M2 (T i) (T (i + 1)) _ (coeffTensorMap _ φW).toRingHom (coeffTensorMap _ ainfToWittTilt).toRingHom
      (T1 (hT i) (hT (i + 1)) fun a => by rw [pow_succ, pow_mul]) y2
  · exact M1 (S i) y3
  · change aC F (T _ (coeffTensorMap _ ainfToWittTilt _)) = aC F _ ^ _
    have : (xi p ^ h).coeff 0 = (-pb p) ^ h := by
      rw [← WittVector.constantCoeff_apply, map_pow, xi, map_sub, map_natCast]; simp
    rw [T3 (hT _), this, nu, pow_mul, he]
    simp only [map_one, one_pow, one_mul, map_pow]
    rw [aC_alg, F.neg, nF, F.pb, ← PadicComplex.norm_extends]; simp
  · exact M3 (T 0) _ (coeffTensorMap _ (σW g)).toRingHom (algebraMap _ _) (integersToResidueClosure E) c (T2 F (hT 0) a)
      (fun x => (hT 0 x 1).trans (by simp)) y4

theorem locRatioM (hE : EmertonGeeBreuilKisinModules p) (F : TiltProperties p) : LocRatioM p := by
  intro n h e Mb K E ρ π g hK hE' hKE cr ht hπ he hb hg a gen μ μ' h1 h2 c c0 c1 e'
  have gπ : g π = π := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg π hπ.1
  obtain ⟨g', u, u1, u2, cl⟩ := limit g gπ hπ.2.2.1.le
  have val : ∀ x, ∃ n, (g ^ p ^ n) x = g' x := fun x => cl _ ((clopen_val x _).mem_nhds rfl)
  have hg' : g' ∈ K.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
    obtain ⟨n, hn⟩ := val x
    rw [← hn]; exact fix_pow ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx) _
  have a' : Inert g' := fun x hx => by
    obtain ⟨n, hn⟩ := val x
    rw [← hn]; exact Inert.pow a _ x hx
  have gen' : ∀ N : ℕ, N.Coprime p → ∀ z : Qp p, z ^ N = π → IsPrimitiveRoot (g' z / z) N := by
    intro N hN z hz
    obtain ⟨j, hj⟩ := val z
    have pr := gen N hN z hz
    have N0 : N ≠ 0 := by rintro rfl; exact (Fact.out : p.Prime).ne_one (by simpa using hN)
    have z0 : z ≠ 0 := by rintro rfl; exact hπ.2.1 (by rw [← hz, zero_pow N0])
    have : ∀ i : ℕ, (g ^ i) z = (g z / z) ^ i * z := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, Inert.fix a hN pr.pow_eq_one,
          pow_succ, mul_assoc, div_mul_cancel₀ _ z0]
    rw [← hj, this, mul_div_cancel_right₀ _ z0]
    exact pr.pow_of_coprime _ (hN.symm.pow_left j)
  let r : Γ p → GL (Fin n) (kl p) := fun δ => GeneralLinearGroup.map (integersToResidueClosure E) (ρ δ)
  have mul : ∀ x ∈ K.fixingSubgroup, ∀ y ∈ K.fixingSubgroup, ρ (x * y) = ρ x * ρ y := fun x a y b =>
    Units.ext (Matrix.map_injective (f := (OE E).val.toRingHom) Subtype.val_injective (by
      have := congrArg Units.val (cr.1.2.1 x a y b)
      rwa [← map_mul] at this))
  have pw : ∀ i : ℕ, r (g ^ (i + 1)) = r g ^ (i + 1) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ g, pow_succ (r g), ← ih]; simp only [r, mul _ (pow_mem hg _) _ hg, map_mul]
  obtain ⟨j, hj⟩ : ∃ j, r (g ^ p ^ j) = r g' := by
    have ct := cr.1.2.2.continuousAt (cr.1.1.mem_nhds hg')
    refine (cl {δ | ∀ a b, ‖((ρ δ).val a b : Qp p) - (ρ g').val a b‖ < 1} ?_).imp fun j hj => ?_
    · refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
      have := ((continuous_apply_apply a b).continuousAt.comp ct).eventually (Metric.ball_mem_nhds _ one_pos)
      exact this.mono fun δ x => by rwa [dist_eq_norm] at x
    · ext a b
      refine sub_eq_zero.1 ((map_sub (integersToResidueClosure E) _ _).symm.trans ?_)
      exact res_zero (hj a b)
  have key : ∀ ν : kl p, ((ρ g).val.map (integersToResidueClosure E)).charpoly.IsRoot ν → ν ≠ 0 ∧
      (((ρ g')⁻¹.val.map (integersToResidueClosure E))ᵀ).charpoly.IsRoot (ν ^ p ^ j)⁻¹ := fun ν x => by
    rw [root_iff] at x
    have ν0 : ν ≠ 0 := by rintro rfl; exact (r g).det_ne_zero (by
      rw [zero_smul, sub_zero] at x; exact x)
    refine ⟨ν0, ?_⟩
    have : D.IsMatrixEigenvalue (r g') (Units.mk0 ν ν0 ^ p ^ j) := by
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
      rw [← hj, hi, pw]
      obtain ⟨Q, hQ⟩ := ((Commute.one_right (r g).val).smul_right ν).sub_dvd_pow_sub_pow (i + 1)
      rw [_root_.smul_pow, one_pow] at hQ
      exact (congrArg det hQ).trans (by rw [det_mul]; exact mul_eq_zero_of_left x _)
    rw [charpoly_transpose, root_iff]
    have := this.inv
    rw [← map_inv, D.IsMatrixEigenvalue, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at this
    exact this
  have := loc1M hE F hK hE' hKE cr ht hπ he hb hg' a' gen' u1 u2 (key _ h1).2 (key _ h2).2 c0 c1 (by
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm, pow_mul, pow_mul, e'])
  exact (iterateFrobenius (kl p) p j).injective (inv_injective this)


end TameTaylorWilesSystems.TameAdequacy
end
section

open scoped NumberField Pointwise TensorProduct Matrix IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge LarsenPink

namespace TameTaylorWilesSystems

theorem adTame : T.AdTame := by
  intro m h c₀ l _ k P ρ e s fd hP hl hρ hbox ee h0 hb hs hk μ μ' hμ hμ' c c0 cm hcc
  obtain ⟨hc, MM, he, hB⟩ := hbox
  have hp : l.Prime := Fact.out
  rcases (show c = 1 ∨ 2 ≤ c by omega) with rfl | m2
  · simpa using hcc
  obtain ⟨j, hj⟩ := exists_ind hP hl
  obtain ⟨eH, fK⟩ := open_fix (isOpen_localGaloisSubgroup hj k)
  obtain ⟨e0, π, hπ, nπ⟩ := unif_loc hP hj k
  rw [← ee] at e0 nπ
  set K : PadicCoeffField l := IntermediateField.fixedField (localGaloisComap j k P)
  obtain ⟨E₀, f0, hE₀⟩ := def_fld j (isRepL hj hρ)
  let E : PadicCoeffField l := E₀ ⊔ IntermediateField.normalClosure ℚ_[l] K (Qp l)
  have ex : ∀ γ ∈ localGaloisComap j k P, ∃ v : GL (Fin m) (OE E),
      Matrix.GeneralLinearGroup.map (OE E).val.toRingHom v = localPullbackRep j ρ γ := fun γ hγ => by
    refine lift_GL E _ (fun a b => (le_sup_left : E₀ ≤ E) (hE₀ γ hγ a b)) fun a b => ?_
    have h1 : ρ 1 = 1 := by simpa using hρ.1 1 (one_mem _) 1 (one_mem _)
    have h2 : (ρ (res j γ))⁻¹ = ρ (res j γ⁻¹) := by
      rw [inv_eq_iff_mul_eq_one, ← hρ.1 _ hγ _ (inv_mem hγ : γ⁻¹ ∈ localGaloisComap j k P), ← map_mul,
        mul_inv_cancel, map_one, h1]
    rw [h2]
    exact (le_sup_left : E₀ ≤ E) (hE₀ _ (inv_mem hγ) a b)
  choose! τ hτ using ex
  obtain ⟨g, hg⟩ := res_surj hP hj (Ine_le_Dec P (pow_mem hs.1 e))
  have gH : g ∈ localGaloisComap j k P := (mem_localGaloisSubgroup_iff hj).2 (hg ▸ hk)
  have el : e < l := by
    have := (Nat.le_mul_of_pos_right e h0).trans (Nat.le_mul_of_pos_left (e * h) (by omega : 0 < c₀))
    omega
  have er : (τ g).val.map (integersToResidueClosure E) = (red ρ (s ^ e)).val := by
    ext a b
    refine congrArg (IsLocalRing.residue (Ol l)) (Subtype.ext ?_)
    have := congrArg (fun u : GL _ _ => u.val a b) (hτ g gH)
    rw [localPullbackRep, hg] at this
    exact this
  obtain ⟨r1, a1⟩ := hc.2 j hj
  refine TameAdequacy.locRatioM (BreuilKisin.eg l) PadicHodge.fl1 m h e c₀ K E τ π g fK inferInstance (fun γ a ha => ?_) ?_ (fun γ i hi => ?_) hπ nπ hb
    (eH.symm ▸ gH) (norm_sub_lt_one_of_res_mem_inertia hP hj (hg ▸ pow_mem hs.1 e))
    (tame_gen hP hj hs ((Nat.coprime_of_lt_prime e0.ne' el hp).symm) hg nπ
      ((IntermediateField.mem_fixedField_iff ..).1 hπ.1 g gH)) μ μ' (er ▸ hμ) (er ▸ hμ') c c0 cm hcc
  · exact (le_sup_right : _ ≤ E) (AlgHom.fieldRange_le_normalClosure
      (γ.toAlgHom.comp K.val) ⟨⟨a, ha⟩, rfl⟩)
  · rw [eH]
    refine ⟨⟨r1.1, fun a ha b hb => ?_, r1.2.2.congr fun a ha => ?_⟩,
      adm_conj σB_mul 1 (fun δ a => ?_) a1⟩
    · simp only [hτ _ ha, hτ _ hb, hτ _ (mul_mem ha hb), r1.2.1 a ha b hb]
    · simp only [hτ _ ha]
    · simpa [a] using hτ _ a
  · have hj' := Ind.gal hj γ
    have rc := res_conj (j := j) (j' := (γ : Qp l →+* Qp l).comp j) (γ := γ) (fun _ => rfl)
    have hH : ∀ δ, δ ∈ localGaloisComap ((γ : Qp l →+* Qp l).comp j) k P ↔ γ⁻¹ * δ * γ ∈ localGaloisComap j k P :=
      fun δ => by rw [mem_localGaloisSubgroup_iff hj, mem_localGaloisSubgroup_iff hj', rc]
    rw [eH, finrank_conj γ i hH (ρ' := localPullbackRep ((γ : Qp l →+* Qp l).comp j) ρ) fun δ a => by
      simp only [hτ _ ((hH δ).1 a), localPullbackRep, rc], ← (he.2 _ hj').2 i, Multiset.count_ne_zero] at hi
    exact hB _ hj' _ hi


end TameTaylorWilesSystems
end
section

namespace TameTaylorWilesSystems

theorem adAll : T.AdTens ∧ T.AdBasic ∧ T.AdPrime ∧ T.AdequacyDihedralCase ∧ T.AdequacyElement ∧ T.AdequacyElementPair ∧ T.AdTame ∧
    T.AdNormal :=
  ⟨adTens, adBasic, adPrime, adDih, adElt, adequacyElementPair_holds, adTame, adNormal⟩

end TameTaylorWilesSystems
end
