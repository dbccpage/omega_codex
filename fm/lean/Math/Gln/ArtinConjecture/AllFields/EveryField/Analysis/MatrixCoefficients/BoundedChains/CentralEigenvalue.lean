import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Extension
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.TrivialZeros
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Core
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA
open ArtinSoluble.L.Loc (Curve Model Z2)
open scoped MC
open MC (𝕆)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {A B : Type} [CommRing A] [Ring B]
  [Algebra (NormalClosureIntegers K)[X] B] {F : Model 𝔈 K} {P : Par N} {ρ : GL (Fin N) K → B} [IsCNL A] [PComplete p A] [Algebra (Z2 p) A] [Algebra (NormalClosureIntegers K)[X] A]
  [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] A] [Algebra (NormalClosureIntegers K)[X] (𝕆 A)] [IsScalarTower (NormalClosureIntegers K)[X] A (𝕆 A)] {𝒯 : Torus K}

namespace CentralEigenvalue
open Filter Diag
open ArtinSoluble.C.Rec (Pole)

theorem mat_mul (a b : GL (Fin N) K) (α β) (e : ℕ) : ∀ᶠ s in atTop,
    (p : Z2 p) ^ e ∣ ∑ γ ∈ s, 𝔈.mat (F.mulMat 1 b.1) γ β * 𝔈.mat (F.mulMat 1 a.1) α γ - 𝔈.mat (F.mulMat 1 (b * a).1) α β := by
  have n : Loc.Null (Pi.single α 1 : _ → ℂ_[p]) := tendsto_const_nhds.congr' ((eventually_cofinite_ne α).mono fun _ h => by simp [h])
  have k (A β) : 𝔈.op A (Pi.single α 1 : _ → ℂ_[p]) β = 𝔈.mat A α β • 1 := by simpa using (𝔈.hasSum_op n A β).unique (hasSum_single α fun _ h => by simp [h])
  have := 𝔈.hasSum_op (𝔈.null_op (F.isUnit_mulMat 1 a) n) (F.mulMat (1 : GL (Fin N) K).1 b.1) β
  rw [← 𝔈.op_mul (F.isUnit_mulMat 1 a) (F.isUnit_mulMat 1 b) n, F.mulMat_mul] at this
  filter_upwards [this.eventually (eventually_norm_sub_lt _ (pow_pos (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos p))) e))] with s h
  simp only [k, smul_smul, ← Finset.sum_smul, ← sub_smul, Units.val_one, mul_one] at h
  rw [Subring.smul_def, norm_smul, norm_one, mul_one] at h
  exact Vec.CoefficientExtension₂.pow_dvd.2 h.le

theorem psum_fin {X : Type} (c : IsPadicallyComplete p B) {x : X → B} (h : ∀ e : ℕ, ∀ᶠ i in cofinite, (p : B) ^ e ∣ x i) (e : ℕ) :
    ∀ᶠ s in atTop, ∀ a : X → B, (p : B) ^ e ∣ (psum p fun i => a i * x i) - ∑ i ∈ s, a i * x i := by
  filter_upwards [eventually_ge_atTop (eventually_cofinite.1 (h e)).toFinset] with s l a
  obtain ⟨t, le, d⟩ := ((eventually_ge_atTop s).and (psum_spec c (fun e => (h e).mono fun i h => dvd_left h (a i)) e)).exists
  rw [← Finset.sum_sdiff le, sub_add_eq_sub_sub_swap] at d
  exact (dvd_iff_dvd_of_dvd_sub d).2 (Finset.dvd_sum fun i m => dvd_left (by_contra fun n => (Finset.mem_sdiff.1 m).2 (l ((Set.Finite.mem_toFinset _).2 n))) _)

theorem mv_mv (sub : P.IsSub ρ) {t t'} (T : IsTest F P ρ 𝒯.S t) (T' : IsTest F P ρ 𝒯.S t') {x : B} {a : GL (Fin N) K} (h : ∀ c β, t' c β = x * mv F (integersToAlgebraHom K B) 𝒯.S.π t 1 a c β) (b c β) :
    mv F (integersToAlgebraHom K B) 𝒯.S.π t' 1 b c β = x * mv F (integersToAlgebraHom K B) 𝒯.S.π t 1 (a * b) c β := by
  refine sub_eq_zero.1 (sub.complete.haus' _ fun e => SModEq.zero.2 ((mem_iff_dvd _).2 ?_))
  simp only [mv, one_mul, inv_one, Units.val_one, map_mul, mul_inv_rev, ← mul_assoc c] at h ⊢
  generalize c * 𝒯.S.π b.det⁻¹ = c
  have tr {a b c : B} (h : (p : B) ^ e ∣ a - b) (k : (p : B) ^ e ∣ b - c) := dvd_tr (dvd_sub_comm.1 h) k
  have ml (a) {b c : B} (h : (p : B) ^ e ∣ b - c) : (p : B) ^ e ∣ a * b - a * c := mul_sub a b c ▸ dvd_left h a
  have sm (s) {f g : Pole p (F.Idx N) → B} (h : ∀ i ∈ s, (p : B) ^ e ∣ f i - g i) : (p : B) ^ e ∣ ∑ i ∈ s, f i - ∑ i ∈ s, g i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.dvd_sum h
  obtain ⟨s, u⟩ := (psum_fin (isPadicallyComplete_of_isAdicComplete sub.complete) (T.null (c * 𝒯.S.π a.det⁻¹)) e).exists
  obtain ⟨s', v, w⟩ := ((psum_fin (isPadicallyComplete_of_isAdicComplete sub.complete) (T'.null c) e).and (s.eventually_all.2 fun α _ => mat_mul (F := F) a⁻¹ b⁻¹ α β e)).exists
  refine tr (v _) (tr ?_ (ml x (dvd_sub_comm.1 (u _))))
  simp only [h, show ∀ r y, integersToAlgebraHom K B r * (x * y) = x * (integersToAlgebraHom K B r * y) from fun _ _ => (Algebra.left_comm ..).symm, ← Finset.mul_sum]
  refine ml x (tr (sm s' fun γ _ => ml _ (u _)) ?_)
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  exact sm s fun α m => by simpa only [map_pow, map_natCast, map_sub, map_sum, map_mul, sub_mul, Finset.sum_mul, mul_assoc] using
    (map_dvd (integersToAlgebraHom K B) (w α m)).mul_right (t (c * 𝒯.S.π a.det⁻¹) α)

theorem comm (z : Kˣ) (x) : Commute (dg N 0 z) x := Units.ext (Algebra.commutes z.1 x.1)
theorem diagonalElement_zero_inv₂ (z : Kˣ) : dg N 0 z⁻¹ = (dg N 0 z)⁻¹ := Units.ext rfl

variable (F P ρ 𝒯) in
theorem conv_smul_ctr_eq_smul_hk_mul_mv (z : Kˣ) : ∃ j ∈ P.J K, ∀ (Q : (NormalClosureIntegers K)[X]) t c β,
    conv F (integersToAlgebraHom K B) 𝒯.S.π (P.J K) (Q • P.ctr ρ z) t c β = Q • P.hk ρ 1 j * mv F (integersToAlgebraHom K B) 𝒯.S.π t 1 (dg N 0 z * j) c β := by
  have k (q : GL (Fin N) K ⧸ P.J K) : (dg N 0 z)⁻¹ * q.out⁻¹ ∈ P.J K ↔ q = ↑(dg N 0 z)⁻¹ := by rw [(comm z _).inv_left.eq, ← QuotientGroup.eq, QuotientGroup.out_eq']
  refine ⟨_, (k _).2 rfl, fun Q t c β => ?_⟩
  rw [mul_inv_cancel_left, conv, finsum_eq_single _ (↑(dg N 0 z)⁻¹ : _ ⧸ P.J K) fun q n => ?_]; rfl
  rw [Pi.smul_apply, Par.ctr, heckeFunction_one_eq_ite, if_neg (c := idOrInverseTranspose _ _ ∈ _) (mt (k q).1 n), smul_zero, zero_mul]

variable (K) in
theorem exists_cyc : ∃ χ : Kˣ →* (Z2 p)ˣ, ∀ k (z : Kˣ), cycPow k z.val = (χ z ^ k).1 := by
  have p0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have (z : Kˣ) : ∃ (u : ℤ_[p]ˣ) (d : ℤ), Algebra.norm ℚ_[p] z.1 = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ d :=
    ⟨PadicInt.mkUnits (u := Algebra.norm ℚ_[p] z.1 / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] z.1).valuation) (by
      rw [norm_div, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation (z.isUnit.map (Algebra.norm ℚ_[p])).ne_zero, div_self (zpow_ne_zero _ (NeZero.ne _))]),
      _, (div_mul_cancel₀ _ (zpow_ne_zero (Algebra.norm ℚ_[p] z.1).valuation p0)).symm⟩
  choose u d h using this
  let χ : Kˣ →* ℤ_[p]ˣ := .mk' u fun a b => Units.ext <| (Find.cyc_eq (h _)).symm.trans <| Find.cyc_eq (d := d a + d b) <| by
    rw [Units.val_mul, map_mul, h, h, zpow_add₀ p0, mul_mul_mul_comm]; rfl
  exact ⟨(Units.map Vec.toUnramifiedQuadraticIntegers.toMonoidHom).comp χ, fun k z => by rw [← map_zpow, cycPow, ← Units.val_zpow_eq_zpow_val, Find.cyc_eq (h _)]; rfl⟩
end CentralEigenvalue

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem eigenvalue_central_translation (sub : P.IsSub ρ) {Z : (𝒯.G → ArtinSoluble.C.Rec.Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] 𝕆 A} {z : Kˣ} (le : ‖z.val‖ ≤ 1) {Q : (NormalClosureIntegers K)[X]}
    (hQ : ρ (dg N 0 z) = algebraMap _ B Q) {n : ℕ} {c : A} {ω : Aˣ} (hc : algebraMap _ (𝕆 A) Q = algebraMap A _ c) (reg : IsRegular (n * c))
    (h : dg N 0 z ∈ mon K N → Eig F P ρ 𝒯.S Z (P.hk ρ (dg N 0 z)) n (algebraMap A _ (n * c * ω))) :
    Eig F P ρ 𝒯.S Z (P.ctr ρ z) 1 (algebraMap A _ (algebraMap _ A (cycPow (-(N * P.k)) z.val) * (cond P.o ω ω⁻¹).val)) := by
  obtain ⟨χ, hχ⟩ := CentralEigenvalue.exists_cyc K
  have key (y : Kˣ) (o : idOrInverseTranspose P.o (dg N 0 y) = dg N 0 z) (t) (T : IsTest F P ρ 𝒯.S t) :
      algebraMap A _ (algebraMap _ A (χ y ^ (N * P.k)).1) * Z (conv F (integersToAlgebraHom K B) 𝒯.S.π (P.J K) (P.ctr ρ y) t) = algebraMap A _ ω * Z t := by
    have e : P.hk ρ (dg N 0 z) = (Q * algebraMap (Z2 p) _ (χ y ^ (N * P.k)).1) • P.ctr ρ y := funext <| (mul_left_surjective (dg N 0 y)).forall.2 fun x => by
      rw [Pi.smul_apply, Par.ctr, inv_mul_cancel_left, Diag.heckeFunction_one_eq_ite, Par.hk, smul_ite, smul_zero, map_mul, o]
      refine ite_congr ?_ (fun m => ?_) fun _ => rfl
      · simp only [fun g => (CentralEigenvalue.comm (N := N) z g).eq.symm, mul_assoc, mul_right_inj]
        exact propext ⟨fun ⟨_, a, _, b, e⟩ => e ▸ mul_mem a b, fun m => ⟨_, m, 1, one_mem _, (mul_one _).symm⟩⟩
      have d : (dg N 0 y).det = y ^ N := Units.ext (Matrix.det_diagonal.trans (Fin.prod_const N y.1))
      rw [sub.mul _ (stepDiagonal_mem_monoid le) _ (iwahori_le_monoid m), hQ, ← Algebra.commutes]
      simp only [← Matrix.GeneralLinearGroup.val_det_apply, hχ, show ∀ a b, integersToAlgebraHom K B a * b = algebraMap _ (NormalClosureIntegers K)[X] a • b from fun _ _ => (Algebra.smul_def ..).symm, ← Algebra.smul_def Q]
      simp only [map_mul, d, map_pow, mul_zpow, zpow_mul, zpow_natCast, Units.val_mul, smul_smul, mul_rotate Q]
    have sm (Q : (NormalClosureIntegers K)[X]) : conv F (integersToAlgebraHom K B) 𝒯.S.π (P.J K) (Q • P.ctr ρ y) t = Q • conv F (integersToAlgebraHom K B) 𝒯.S.π (P.J K) ((1 : (NormalClosureIntegers K)[X]) • P.ctr ρ y) t := funext₂ fun c β => by
      obtain ⟨j, -, k⟩ := CentralEigenvalue.conv_smul_ctr_eq_smul_hk_mul_mv F P ρ 𝒯 y
      rw [Pi.smul_apply, Pi.smul_apply, k, k, one_smul, smul_mul_assoc]
    replace h := h (stepDiagonal_mem_monoid le) t T
    rw [e, sm, one_smul, Z.map_smul, Algebra.smul_def, map_mul, hc, IsScalarTower.algebraMap_apply (NormalClosureIntegers K)[X] A (𝕆 A), ← IsScalarTower.algebraMap_apply (Z2 p) _ A] at h
    exact Module.Flat.isSMulRegular_of_isRegular reg (by simpa only [Algebra.smul_def, map_mul, map_natCast, mul_assoc] using h)
  intro t T
  rw [Nat.cast_one, one_mul, hχ]
  cases o : P.o
  swap; · rw [cond_true, map_mul, mul_assoc, ← key z (by rw [o]; rfl) t T, ← mul_assoc, ← map_mul, ← map_mul, zpow_neg, Units.inv_mul, map_one, map_one, one_mul]
  have T' := sub.test_conv F 𝒯.S (sub.isHecke_central₂ z) T
  replace key := key z⁻¹ (by rw [o]; exact Units.ext (Matrix.diagonal_transpose _)) _ T'
  rw [map_inv, inv_zpow', show conv F (integersToAlgebraHom K B) 𝒯.S.π (P.J K) (P.ctr ρ z⁻¹) (conv F (integersToAlgebraHom K B) 𝒯.S.π (P.J K) (P.ctr ρ z) t) = t from funext₂ fun c β => ?_] at key
  · rw [cond_false, mul_comm _ ω⁻¹.1, map_mul, mul_assoc, key, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  choose j m k using CentralEigenvalue.conv_smul_ctr_eq_smul_hk_mul_mv F P ρ 𝒯
  replace k := (k · 1)
  simp only [one_smul] at k
  have one : P.hk ρ 1 1 = 1 := by simp [Diag.heckeFunction_one_eq_ite, sub.one, show cycPow P.k (1 : K) = _ from hχ _ 1]
  have mul := (sub.isHecke_heckeFunction₂ (one_mem _)).act _ (m z) _ (m z⁻¹) 1
  rw [one, mul_one, mul_one] at mul
  rw [k, CentralEigenvalue.mv_mv sub T T' (k z t), ← mul_assoc, ← mul, (CentralEigenvalue.comm z _).eq, mul_assoc, CentralEigenvalue.diagonalElement_zero_inv₂, mul_inv_cancel_left, ← T.act 1 (one_mem _) _ (mul_mem (m z) (m z⁻¹)) c β, one, mul_one]

end ArtinAllFields.EF.An.Core
