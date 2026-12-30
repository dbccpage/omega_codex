import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NaturalOperators

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.P ProPGrothendieck.SurfaceGroupOuterActions.A Filter Topology
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
open Polynomial in
theorem exists_one_add_smul_pow_prime_pow {A : Type} [Ring A] [Algebra ℤ_[p] A] (N : A) (j : ℕ) : ∃ E : A, (1 + (p : ℤ_[p]) • N) ^ p ^ j = 1 + (p : ℤ_[p]) ^ (j + 1) • E := by
  obtain ⟨g, hg⟩ := dvd_sub_pow_of_dvd_sub (R := ℤ_[p][X]) (p := p) (a := 1 + C (p : ℤ_[p]) * X) (b := 1) ⟨X, by simp⟩ j
  refine ⟨aeval N g, ?_⟩
  have := congrArg (aeval N) hg
  simp only [map_sub, map_pow, map_add, map_one, map_mul, aeval_X, map_natCast, one_pow] at this
  rw [Algebra.smul_def, Algebra.smul_def, map_pow, map_natCast]
  exact sub_eq_iff_eq_add'.1 this
theorem norm_prime_padicComplex₁₀ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← PadicInt.norm_p, ← norm_zC, map_natCast]
theorem gr_z1 (a : ℤ_[p]) : ‖zC p a‖ ≤ 1 := (norm_zC a).trans_le (PadicInt.norm_le_one a)
theorem gr_n1 {O : Subgroup Y.Q} {K : MulAut Y.Q} (cK : Continuous K) (e : IsOpenInvariant K O) (u : ∀ f : Y.Q → ZMod p, IsZeroExtendedHom O f → f ∘ K = f) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) {R : ℝ} (b : ∀ z, ‖l z‖ ≤ R) (j : ℕ) (z : Y.Q) :
    ‖l ((K ^ p ^ j) z) - l z‖ ≤ (p : ℝ)⁻¹ ^ (j + 1) * R := by
  classical
  obtain ⟨_, x, m, -, B⟩ := exists_surface_generators_dual_basis Y e.1
  have R0 : 0 ≤ R := (norm_nonneg _).trans (b 1)
  have p0 : 0 ≤ (p : ℝ)⁻¹ ^ (j + 1) * R := by positivity
  choose N hN using fun a i => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ 1).1 (by simpa using m0_on B u a i))
  obtain ⟨E, hE⟩ := exists_one_add_smul_pow_prime_pow (p := p) (Matrix.of N) j
  rw [show 1 + (p : ℤ_[p]) • Matrix.of N = mx m (Subtype.val ∘ x) K from Matrix.ext fun a i => by simpa [add_comm] using (sub_eq_iff_eq_add.1 (hN a i)).symm, ← B.pow cK e] at hE
  have d (i) : ‖l ((K ^ p ^ j) (x i)) - l (x i)‖ ≤ (p : ℝ)⁻¹ ^ (j + 1) * R := by
    have w : l ((K ^ p ^ j) (x i)) - l (x i) = ∑ a, zC p ((p : ℤ_[p]) ^ (j + 1) * E a i) * l (x a) := by
      rw [B.2 l h ((K ^ p ^ j) (x i)), sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i (fun a _ n => ?_) (by simp)]
      · have := congrFun (congrFun hE i) i
        simp only [mx, Matrix.of_apply, Function.comp, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul] at this
        rw [this]; simp; ring
      · have := congrFun (congrFun hE a) i
        simp only [mx, Matrix.of_apply, Function.comp, Matrix.add_apply, Matrix.one_apply_ne n, Matrix.smul_apply, smul_eq_mul, zero_add] at this
        rw [this]; simp
    rw [w]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p0 fun a _ => ?_
    rw [norm_mul, map_mul, norm_mul, map_pow, map_natCast, norm_pow, norm_prime_padicComplex₁₀, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul (gr_z1 _) (b _) (norm_nonneg _) zero_le_one).trans (one_mul R).le) (by positivity)
  rw [show l ((K ^ p ^ j) z) = (l ∘ ⇑(K ^ p ^ j)) z from rfl, B.2 _ (isForm_comp_of_isOpenInvariant h (continuous_coe_pow cK _) (e.pow _)) z, B.2 l h z, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p0 fun i _ => ?_
  rw [← mul_sub, norm_mul]
  exact (mul_le_mul (gr_z1 _) (d i) (norm_nonneg _) zero_le_one).trans (one_mul _).le
variable {G : Subgroup (MulAut Y.Q)} (H : AdK p G)
include H
theorem gr_n2 {O : Subgroup Y.Q} {K : MulAut Y.Q} (mK : K ∈ G) (cK : Continuous K) (e : IsOpenInvariant K O) (u : ∀ f : Y.Q → ZMod p, IsZeroExtendedHom O f → f ∘ K = f) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) {R : ℝ} (b : ∀ z, ‖l z‖ ≤ R) (z : Y.Q) : ‖lg K l z‖ ≤ R := by
  have R0 : 0 ≤ R := (norm_nonneg _).trans (b 1)
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.1.pos
  refine le_of_tendsto (ad_tend H mK (growth_property_of_homomorphism H e.1 h) z).norm (.of_forall fun j => ?_)
  rw [norm_mul, norm_inv, norm_pow, norm_prime_padicComplex₁₀]
  calc _ ≤ ((p : ℝ)⁻¹ ^ j)⁻¹ * ((p : ℝ)⁻¹ ^ (j + 1) * R) := mul_le_mul_of_nonneg_left (gr_n1 cK e u h b j z) (by positivity)
    _ = (p : ℝ)⁻¹ * R := by rw [pow_succ]; field_simp
    _ ≤ R := mul_le_of_le_one_left R0 (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hp.1.one_le))
theorem norm_log_le_prime_pow_mul (pw : ∀ k ∈ G, ∀ (φ : Y.Q → ℂ_[p]) (m : ℕ), IsPolynomialAlongLayer φ → lg (k ^ m) φ = (m : ℂ_[p]) • lg k φ) {O : Subgroup Y.Q} {k : MulAut Y.Q} (mk : k ∈ G) (ck : Continuous k) {a : ℕ} (e : IsOpenInvariant (k ^ p ^ a) O)
    (u : ∀ f : Y.Q → ZMod p, IsZeroExtendedHom O f → f ∘ ⇑(k ^ p ^ a) = f) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) {R : ℝ} (b : ∀ z, ‖l z‖ ≤ R) (z : Y.Q) : ‖lg k l z‖ ≤ (p : ℝ) ^ a * R := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.1.pos
  have := gr_n2 H (pow_mem mk _) (continuous_coe_pow ck _) e u h b z
  rw [pw k mk l _ (growth_property_of_homomorphism H e.1 h), Pi.smul_apply, smul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, norm_prime_padicComplex₁₀, inv_pow] at this
  rwa [inv_mul_le_iff₀ (by positivity)] at this
omit H in
theorem hom_and_norm_log_word_le {O : Subgroup Y.Q} {D : ℝ} (t : ∀ k ∈ G, grT (lg k)) (o : IsOpen (O : Set Y.Q)) (hD : ∀ k ∈ G, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → ∀ R, (∀ z, ‖l z‖ ≤ R) → ∀ z, ‖lg k l z‖ ≤ D * R) {w : List (MulAut Y.Q)} (m : ∀ k ∈ w, k ∈ G) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) {R : ℝ} (b : ∀ z, ‖l z‖ ≤ R) :
    IsZeroExtendedHom O (w.foldr lg l) ∧ ∀ z, ‖w.foldr lg l z‖ ≤ D ^ w.length * R := by
  induction w with
  | nil => exact ⟨h, by simpa using b⟩
  | cons k w i =>
    obtain ⟨i1, i2⟩ := i fun k o => m k (by simp [o])
    exact ⟨(t k (m k (by simp))).ho o i1, fun z => (hD k (m k (by simp)) _ i1 _ i2 z).trans_eq (by rw [List.length_cons, pow_succ']; ring)⟩
omit H in
theorem norm_sum_log_words_le {O : Subgroup Y.Q} {D : ℝ} (D1 : 1 ≤ D) (t : ∀ k ∈ G, grT (lg k)) (o : IsOpen (O : Set Y.Q)) (hD : ∀ k ∈ G, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → ∀ R, (∀ z, ‖l z‖ ≤ R) → ∀ z, ‖lg k l z‖ ≤ D * R) (A : List (MulAut Y.Q) →₀ ℂ_[p]) (m : ∀ w ∈ A.support, ∀ k ∈ w, k ∈ G)
    {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) {R : ℝ} (b : ∀ z, ‖l z‖ ≤ R) (z : Y.Q) : ‖(A.sum fun w a => a • w.foldr lg l) z‖ ≤ (∑ w ∈ A.support, ‖A w‖) * D ^ A.support.sup List.length * R := by
  have R0 : 0 ≤ R := (norm_nonneg _).trans (b 1)
  rw [Finsupp.sum, Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun w s => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (((hom_and_norm_log_word_le t o hD (m w s) h b).2 z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ D1 (Finset.le_sup (f := List.length) s)) R0)) (norm_nonneg _)
end ProPGrothendieck.SO.A
