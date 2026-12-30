import Gln.ZilberPink.ShimuraEffective.GaloisOrbits.MumfordTateSize
import Gln.ZilberPink.Siegel.WeaklySpecial.ComplexStructure

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.Rel
open Matrix ShimuraZilberPink ShimuraZilberPink.MumfordTateSizeEstimates.MumfordTateSize ShimuraZilberPink.GaloisOrbits.RationalSubspaceSize Polynomial
open MumfordTateComplexity (zq)

abbrev zr {ι : Type} (a : Matrix ι ι ℤ) : Matrix ι ι ℝ := a.map Int.cast

theorem ker {n R : ℕ} (g : SiegelEffective.Big R) (l : n ≤ R) : ∃ c ≤ SiegelEffective.E 1 R, CutToSpanSizeExponent n c := by
  obtain ⟨c, lc, H⟩ := MumfordTateComplexity.Z.z1n (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : SquareMatrix₁₁ n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (cz s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ MumfordTateComplexity.perp _ from fun _ => MumfordTateComplexity.Z.span_tr (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (zq z) (cz s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩

def IsSumOfImaginaryRoots (m x : ℕ) (t : ℝ) : Prop := ∃ (q : ℤ[X]) (τ : Fin m → ℂ), (q.Monic ∧ q.natDegree ≤ 1 + m) ∧ (∀ μ : ℂ, aeval μ q = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ)) ∧
  (∀ k, aeval (τ k) q = 0) ∧ ∑ k, τ k = Complex.I / 2 * t

theorem isSumOfImaginaryRoots_trace {m x : ℕ} {J Q : SquareMatrix₁₁ m ℝ} {B : SquareMatrix₁₁ m ℤ} (j : J * J = -1) (c : J * zr B = zr B * J) (p : Q.PosDef) (s : (zr B)ᵀ * Q = -(Q * zr B))
    (b : ∀ i j, |B i j| ≤ x) : IsSumOfImaginaryRoots m x (J * zr B).trace := by
  let f : SquareMatrix₁₁ m ℝ →+* SquareMatrix₁₁ m ℂ := Complex.ofRealHom.mapMatrix
  have e : f (zr B) = B.map (algebraMap ℤ ℂ) := Matrix.ext fun _ _ => by simp [f]
  have tf : ∀ A, (f A).trace = (A.trace : ℝ) := fun A => by simp [f, trace]
  have j' : f J * f J = -1 := by rw [← map_mul, j, map_neg, map_one]
  have c' : Commute (f J) (f (zr B)) := Commute.map c f
  obtain ⟨τ, t1, t2⟩ := trace_idempotent_mul_eq_sum_eigenvalues (e := (1 / 2 : ℂ) • (1 + Complex.I • f J)) (B := f (zr B)) (by
    have : Complex.I • f J * Complex.I • f J = 1 := by rw [smul_mul_smul_comm, j', Complex.I_mul_I, neg_smul_neg, one_smul]
    generalize Complex.I • f J = K at this
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, this]
    module) (((Commute.one_left _).add_left (c'.smul_left _)).smul_left _)
  have r : ∀ μ : ℂ, aeval μ (X * B.charpoly) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ) := fun μ z => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← ev_z] at z
    rcases z with rfl | z
    exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, ⟨ev_im p s (show IsMatrixEigenvalue₂ (f (zr B)) μ from e ▸ z), ev_le b z⟩]
  have z : ∀ k, aeval (τ k) (X * B.charpoly) = 0 := fun k => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← ev_z, ← e]
    exact t2 k
  refine ⟨_, τ, ⟨monic_X.mul (charpoly_monic _), natDegree_mul_le.trans (add_le_add natDegree_X_le (by simp))⟩, r, z, Complex.ext ?_ ?_⟩
  · simp [fun k => (r _ (z k)).1]
  · rw [← t1, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, ← map_mul, trace_smul, trace_add, trace_smul, tf, tf]
    simp

variable {ι : Type}
theorem one [Fintype ι] [DecidableEq ι] {m x : ℕ} (e : Fin m ≃ ι) {J Q : Matrix ι ι ℝ} {B : Matrix ι ι ℤ} (j : J * J = -1) (c : J * zr B = zr B * J) (p : Q.PosDef)
    (s : (zr B)ᵀ * Q = -(Q * zr B)) (b : ∀ i j, |B i j| ≤ x) : IsSumOfImaginaryRoots m x (J * zr B).trace := by
  have z : zr (B.submatrix e e) = (zr B).submatrix e e := rfl
  have := isSumOfImaginaryRoots_trace (J := J.submatrix e e) (Q := Q.submatrix e e) (B := B.submatrix e e) (by rw [submatrix_mul_equiv, j, ← submatrix_one_equiv e]; rfl)
    (by rw [z, submatrix_mul_equiv, submatrix_mul_equiv, c]) (p.submatrix e.injective)
    (by rw [z, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, s]; rfl) fun i j => b _ _
  rw [z, submatrix_mul_equiv] at this
  rwa [show ((J * zr B).submatrix e e).trace = (J * zr B).trace from e.sum_comp (J * zr B).diag] at this

def mx {n : ℕ} (ε : ι × ι ≃ Fin n) : CoordVector n ℚ →ₗ[ℚ] Matrix ι ι ℚ := ⟨⟨fun v => of fun a b => v (ε (a, b)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem mx_apply_eq {n : ℕ} (ε : ι × ι ≃ Fin n) (v : CoordVector n ℚ) (a b : ι) : mx ε v a b = v (ε (a, b)) := rfl

theorem spn {n x : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : MumfordTateComplexity.Small (V : Set (Matrix ι ι ℚ)) x) : GaloisOrbits.Spn (V.comap (mx ε)) x := fun v hv => by
  obtain ⟨w, hw, e⟩ := (Submodule.span_le (p := (Submodule.span ℚ {v ∈ V.comap (mx ε) | ∃ a, v = cz a ∧ ∀ i, |a i| ≤ x}).map (mx ε))).2 (by
    rintro _ ⟨m, z, rfl, b⟩
    have e : mx ε (cz fun k => z (ε.symm k).1 (ε.symm k).2) = zq z := Matrix.ext fun a b => by simp [mx_apply_eq, cz, zq]
    exact ⟨_, Submodule.subset_span ⟨Submodule.mem_comap.2 (e ▸ m), _, rfl, fun i => by exact_mod_cast b _ _⟩, e⟩) (h hv)
  rwa [show v = w from funext fun k => by obtain ⟨⟨a, b⟩, rfl⟩ := ε.surjective k; exact (congrFun (congrFun e a) b).symm]

theorem sml {n x y : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : GaloisOrbits.Spn (V.comap (mx ε)) x) (l : x ≤ y) : MumfordTateComplexity.Small (V : Set (Matrix ι ι ℚ)) y := fun z hz => by
  obtain ⟨v, rfl⟩ : ∃ v, mx ε v = z := ⟨fun k => z (ε.symm k).1 (ε.symm k).2, Matrix.ext fun a b => by simp [mx_apply_eq]⟩
  refine Submodule.mem_comap.1 (ind h (fun a m b => ?_) hz)
  exact Submodule.subset_span ⟨m, of fun i j => a (ε (i, j)), rfl, fun i j => by exact_mod_cast (b _).trans (Int.ofNat_le.2 l)⟩

theorem num (n m c x : ℕ) : n * (((1 + m) ^ (n * m) * (m * (m * x)) ^ 2 + 2) ^ c * x) ≤ (x + 2) ^ (n + (((1 + m) ^ (n * m) * m ^ 4 + 2) * c + 1)) := by
  have a : ∀ k, k < (x + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
  rw [pow_add (x + 2), pow_succ (x + 2), pow_mul (x + 2)]
  refine Nat.mul_le_mul (a n).le (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ c) (by omega))
  rw [show (1 + m) ^ (n * m) * (m * (m * x)) ^ 2 = (1 + m) ^ (n * m) * m ^ 4 * x ^ 2 by ring, pow_add (x + 2)]
  generalize (1 + m) ^ (n * m) * m ^ 4 = K
  exact le_trans (show _ ≤ (K + 1) * (x + 2) ^ 2 by nlinarith [Nat.zero_le (K * x), Nat.zero_le (x ^ 2)]) (Nat.mul_le_mul_right ((x + 2) ^ 2) (a K))

open SiegelZilberPink SiegelEffective in
theorem main (h R x : ℕ) (τ : Pt h) (U : Submodule ℚ (Mat h ℚ)) (big : SiegelEffective.Big R) (hR : 4 * h ≤ R) (hτ : τ ∈ siegel h)
    (hU : ∀ z ∈ U, IsSymplecticLie z ∧ cx τ * toR z = toR z * cx τ) (hs : MumfordTateComplexity.Small (U : Set (Mat h ℚ)) x) :
    MumfordTateComplexity.Small {z | z ∈ U ∧ (cx τ * toR z).trace = 0} ((x + 2) ^ E 5 R : ℕ) := by
  obtain ⟨j1, j2, j3, -⟩ := (L1_holds h).1 τ hτ
  obtain ⟨m, hm, ⟨e⟩⟩ : ∃ m ≤ R, Nonempty (Fin m ≃ SymplecticIndex h) := ⟨h + h, by omega, ⟨finSumFinEquiv.symm⟩⟩
  let ε : SymplecticIndex h × SymplecticIndex h ≃ Fin (m * m) := (e.prodCongr e).symm.trans finProdFinEquiv
  obtain ⟨c, lc, kc⟩ := ker (n := m * m) (big.E 1) (step0 big (.mul (.atom hm) (.atom hm)))
  rw [E_E] at lc
  obtain ⟨A, a1, a2, a3⟩ := fam (spn ε hs)
  let l : Mat h ℚ →ₗ[ℚ] ℝ := AddMonoidHom.toRatLinearMap (AddMonoidHom.mk' (fun z => (cx τ * toR z).trace) fun a b => by
    rw [← trace_add, ← mul_add]; congr 2; ext; simp [toR])
  have r : ∀ j, IsSumOfImaginaryRoots m x (l (mx ε (cz (A j)))) := fun j => by
    have z : toR (mx ε (cz (A j))) = zr (of fun a b => A j (ε (a, b))) := Matrix.ext fun a b => by simp [toR, mx_apply_eq, cz]
    obtain ⟨u1, u2⟩ := hU _ (a2 j)
    have u3 : IsSymplecticLie (toR (mx ε (cz (A j)))) := by
      have := congrArg (Rat.castHom ℝ).mapMatrix u1
      rw [map_add, map_mul, map_mul, map_zero, show (Rat.castHom ℝ).mapMatrix (J (Fin h) ℚ) = J (Fin h) ℝ by simp [J, fromBlocks_map, Matrix.map_neg]] at this
      exact this
    change IsSumOfImaginaryRoots m x (cx τ * toR _).trace
    rw [z] at u2 u3 ⊢
    refine one e j1 u2 j3 ?_ fun _ _ => a1 _ _
    rw [IsSymplecticLie] at u3
    rw [SiegelZilberPink.qf]
    linear_combination (norm := noncomm_ring) -(u3 * cx τ) - J (Fin h) ℝ * u2
  choose q t q1 q2 q3 q4 using r
  obtain ⟨G, g1, g2⟩ := ShimuraZilberPink.MumfordTateSizeEstimates.MumfordTateSize.rel q q1 q2 (fun p => t p.1 p.2) fun p => q3 p.1 p.2
  rw [Fintype.card_fin] at g1
  have hm' := hm.trans (le_E 2 R)
  refine sml (V := U ⊓ LinearMap.ker l) ε (ShimuraZilberPink.MumfordTateSizeEstimates.MumfordTateSize.sub kc _ A G x _ a1 g1 (fun v hv => (a3 v).1 hv.1) fun s => ?_) ((num _ m c x).trans
    (Nat.pow_le_pow_right (by omega) (up (step (k := 2) big (.add (.mul (.atom hm') (.atom hm')) (.add (.mul (.add (.mul (.pow (.add .num (.atom hm'))
      (.mul (.mul (.atom hm') (.atom hm')) (.atom hm'))) (.pow (.atom hm') .num)) .num) (.atom lc)) .num))))))
  rw [← g2]
  have : ∑ j, s j • ∑ k, t j k = Complex.I / 2 * (l (mx ε (s ᵥ* MumfordTateComplexity.zq A)) : ℝ) := by
    simp only [vm, map_sum, map_smul, q4, Rat.smul_def]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, mul_eq_zero, or_iff_right (by simp), Complex.ofReal_eq_zero]
  exact and_iff_right ((a3 _).2 ⟨s, rfl⟩)

end AbelianUniformBounds.P.Rel
