import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.SmoothFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.FarTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {I R : Type} [Fintype I] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R]

namespace Smooth
variable {δ ε c : ℝ} {f : (I →₀ ℕ) → R} {z : I → R}

theorem mahler_zero : mahlerCoefficient z f 0 = f 0 := by
  simpa [mahlerCoefficient, pair] using (MvPolynomial.basisMonomials I R).constr_basis R f 0

open MvPolynomial in
theorem mahler_add_single (m i) : mahlerCoefficient z f (m + .single i 1) = mahlerCoefficient z (fun k => f (k + .single i 1) - z i * f k) m := by
  classical
  have e : ∀ (f : (I →₀ ℕ) → R) k a, pair f (monomial k a) = a * f k := fun f k a => by
    rw [← (basisMonomials I R).constr_basis R f k, ← smul_eq_mul, ← map_smul, coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]; rfl
  simp only [mahlerCoefficient, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, Finsupp.single_apply, pow_ite, pow_one, pow_zero, Fintype.prod_ite_eq]
  induction (∏ j, (X j - MvPolynomial.C (z j)) ^ m j) using MvPolynomial.induction_on' with
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | monomial k a => simp only [mul_sub, X, C_apply, monomial_mul, map_sub, e, add_zero]; ring

theorem bd_of_norm_mahler_le (h : ∀ m, ‖mahlerCoefficient 1 f m‖ ≤ c * δ ^ m.degree) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (n) : Bd δ n c f := by
  have D : ∀ {c} {f : _ → R}, (∀ m, ‖mahlerCoefficient 1 f m‖ ≤ c * δ ^ m.degree) → ∀ (i : I) m,
      ‖mahlerCoefficient 1 (fun k => f (k + .single i 1) - f k) m‖ ≤ c * δ * δ ^ m.degree := fun h i m => by
    simpa [mahler_add_single, pow_succ', mul_assoc] using h (m + .single i 1)
  induction n generalizing c f with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun k => ?_, fun i => ih (D h i)⟩
    induction k using ind generalizing f with
    | zero => simpa [mahler_zero] using h 0
    | succ k i ih =>
      refine ih (f := fun k => f (k + .single i 1)) fun m => ?_
      rw [← sub_add_cancel (fun k => f (k + .single i 1)) f, mahlerCoefficient, map_add]
      exact add_le ((D h i m).trans (by rw [mul_right_comm]; exact mul_le_of_le_one_right ((norm_nonneg _).trans (h m)) d1)) (h m)

theorem norm_mahler_mul_le_of_bounded {F : (I →₀ ℕ) → R} (hF : ∀ i, ∃ q : _ → R, (∀ k, F (k + .single i 1) = F k * q k) ∧ ∀ n, Bd δ n 1 q ∧ Bd δ n δ (q · - z i))
    (F0 : ‖F 0‖ ≤ 1) (h : ∀ n, Bd δ n c f) (m) : ‖mahlerCoefficient z (fun k => f k * F k) m‖ ≤ c * δ ^ m.degree := by
  induction m using ind generalizing c f with
  | zero => simpa [mahler_zero] using norm_mul_le_of_le ((h 1).1 0) F0
  | succ m i ih =>
    obtain ⟨q, e, hq⟩ := hF i
    convert ih fun n => ((h n).mul (hq n).2).add ((((h (n + 1)).2 i).mul (hq n).1).congr (mul_one _) fun _ => rfl) using 1
    · rw [mahler_add_single]; congr 2; ext k; rw [e]; ring
    · simp [pow_succ', mul_assoc]

variable {b : I → Mat K N}

theorem latPt_succ (k : I →₀ ℕ) (i) : latPt b ⇑(k + Finsupp.single i 1 : I →₀ ℕ) = latPt b k + b i := by
  classical
  simp only [latPt, Finsupp.add_apply, add_smul, Finset.sum_add_distrib, Finsupp.single_apply, ite_smul, one_smul, zero_smul,
    Fintype.sum_ite_eq, add_assoc]

theorem latPt_zero : latPt b ⇑(0 : I →₀ ℕ) = 1 := by simp [latPt]

theorem bd_entry (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (σ : K →+* R) (hb : ∀ i r c, ‖σ (b i r c)‖ ≤ ε) (n r c) :
    Bd ε n 1 fun k : I →₀ ℕ => σ (latPt b k r c) := by
  refine Bd.pred ⟨fun k => ?_, fun i => (Bd.const e0 (hb i r c)).congr (one_mul _).symm fun k => by simp only [latPt_succ]; simp⟩
  dsimp only
  induction k using ind with
  | zero => rw [latPt_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ k i ih => rw [latPt_succ, Matrix.add_apply, map_add]; exact add_le ih ((hb ..).trans e1)

end Smooth

open Smooth in
theorem norm_mahler_mul_det_le {b : I → Mat K N} {ε δ : ℝ} (h0 : 0 < ε) (hε : ε ≤ (p : ℝ)⁻¹ ^ 2) (hb : ∀ i r c, ‖b i r c‖ ≤ ε) (hδ : δ < 1)
    (hp : ‖(p : R)‖ ≤ δ) (ψ : K → R) (hmul : ∀ u v : K, ‖u - 1‖ < 1 → ‖v - 1‖ < 1 → ψ (u * v) = ψ u * ψ v)
    (hψ : ∀ u : K, ‖u - 1‖ < 1 → ‖ψ u‖ ≤ 1) (hψ2 : ∀ u : K, ‖u - 1‖ ≤ ε ^ 2 → ‖ψ u - 1‖ ≤ δ ^ 2)
    {z : I → R} (hz : ∀ i, ‖ψ (1 + b i).det - z i‖ ≤ δ) {g : (I →₀ ℕ) → R} (hg : ∀ m, ‖mahlerCoefficient 1 g m‖ ≤ δ ^ m.degree)
    (m : I →₀ ℕ) : ‖mahlerCoefficient z (fun k => g k * ψ (latPt b k).det) m‖ ≤ δ ^ m.degree := by
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have np : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
    change ‖(p : PadicAlgCl p)‖ = _
    rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
  have p1 : (p : ℝ)⁻¹ < 1 := Padic.norm_p (p := p) ▸ Padic.norm_p_lt_one
  have ep := hε.trans_lt (pow_lt_self_of_lt_one₀ (by simp [NeZero.pos]) p1 one_lt_two)
  have e1 := ep.trans p1
  rw [← np] at ep
  have d0 := (norm_nonneg _).trans hp
  have lt : ∀ j, ε ^ (j + 2) < 1 := fun j => pow_lt_one₀ h0.le e1 (by simp)
  have one : ψ 1 = 1 := by
    have := isUnit_one_sub_of_norm_lt_one (x := 1 - ψ 1) (by
      rw [norm_sub_rev]; exact (hψ2 1 (by rw [sub_self, norm_zero]; positivity)).trans_lt (pow_lt_one₀ d0 hδ two_ne_zero))
    rw [sub_sub_cancel] at this
    exact this.mul_left_cancel (by rw [← hmul] <;> simp)
  have deep : ∀ (j : ℕ) (u : K), ‖u - 1‖ ≤ ε ^ (j + 2) → ‖ψ u - 1‖ ≤ δ ^ (j + 2) := Nat.rec hψ2 fun j ih u hu => by
    obtain ⟨v, hv, rfl⟩ := Smooth.exists_root (c := ε ^ (j + 2)) (by positivity) ((pow_le_of_le_one h0.le e1.le (by simp)).trans_lt ep)
      (hu.trans ((pow_succ ε (j + 2)).trans_le (by gcongr)))
    have v1 := hv.trans_lt (lt j)
    have pw : ∀ n : ℕ, ‖v ^ n - 1‖ ≤ ‖v - 1‖ ∧ ψ (v ^ n) = ψ v ^ n := Nat.rec (by simp [one]) fun n ih =>
      ⟨by rw [show v ^ (n + 1) - 1 = (v ^ n - 1) * v + (v - 1) by ring]; exact add_le (by rw [norm_mul, Smooth.norm_unit v1, mul_one]; exact ih.1) le_rfl,
        by rw [pow_succ, hmul _ _ (ih.1.trans_lt v1) v1, ih.2, pow_succ]⟩
    obtain ⟨r, hr, e⟩ := exists_pow_sub (b := 1) ((ih v hv).trans (pow_le_of_le_one d0 hδ.le (by simp))) (by simpa) hδ.le p
    rw [one_pow] at e
    rw [(pw p).2, e, pow_succ']; exact norm_mul_le_of_le (add_le hp hr) (ih v hv)
  obtain ⟨d, ed⟩ : ∃ d : (I →₀ ℕ) → K, ∀ k : I →₀ ℕ, (latPt b k).det = d k := ⟨_, fun _ => rfl⟩
  have bd : ∀ n, Bd ε n 1 d := fun n => (Bd.det h0.le (A := fun k => latPt b k) (bd_entry h0.le e1.le (.id K) hb n)).congr rfl ed
  have dz : d 0 = 1 := by rw [← ed, latPt_zero, Matrix.det_one]
  have d1 : ∀ k, ‖d k - 1‖ < 1 := fun k => dz ▸ ((bd 2).osc (by positivity) k).trans_lt (by rwa [one_mul])
  have ne : ∀ {u : K}, ‖u - 1‖ < 1 → u ≠ 0 := by rintro _ h rfl; simp at h
  simp only [ed]
  refine (norm_mahler_mul_le_of_bounded (F := fun k => ψ (d k)) (fun i => ?_) (hψ _ (d1 0)) (bd_of_norm_mahler_le (by simpa) d0 hδ.le) m).trans_eq (one_mul _)
  let u := fun k => d (k + .single i 1) / d k
  have bu : ∀ n, Bd ε n ε (u · - 1) := fun n => (((bd (n + 1)).2 i).mul ((bd n).inv fun k => Smooth.norm_unit (d1 k))).congr (by ring)
    fun k => (div_sub_one (ne (d1 k))).symm
  have u1 : ∀ k, ‖u k - 1‖ < 1 := fun k => ((bu 1).1 k).trans_lt e1
  have uz : ‖ψ (u 0) - z i‖ ≤ δ := by simpa only [u, ← ed, latPt_succ, latPt_zero, Matrix.det_one, div_one] using hz i
  have z1 : ‖z i‖ ≤ 1 := by simpa using add_le (((norm_sub_rev _ _).trans_le uz).trans hδ.le) (hψ _ (u1 0))
  refine ⟨fun k => ψ (u k), fun k => by rw [← hmul _ _ (d1 k) (u1 k), mul_div_cancel₀ _ (ne (d1 k))], fun n => ?_⟩
  have := Bd.comp (n := n) (u := u) h0.le e1 d0 hδ.le hmul deep 0 z1 (by rwa [pow_one]) fun k => by
    have : ‖u k / u 0 - 1‖ ≤ ε ^ 2 := by
      rw [div_sub_one (ne (u1 0)), norm_div, Smooth.norm_unit (u1 0), div_one, pow_two, ← sub_sub_sub_cancel_right _ _ 1]
      exact (bu 2).osc (by positivity) k
    have e := hmul _ _ (u1 0) (this.trans_lt (lt 0))
    rw [mul_div_cancel₀ _ (ne (u1 0))] at e
    simpa [mul_sub, e] using add_le ((norm_mul_le_of_le (hψ _ (u1 0)) (hψ2 _ this)).trans (by nlinarith)) uz
  rw [pow_one] at this
  exact ⟨this.of_sub d0 hδ.le z1, this⟩

open Smooth in
theorem norm_mahler_katz_le (𝒱 : Weight N) (C : 𝒱.End K ℂ_[p]) : ∃ ε > 0, ∀ b : I → Mat K N, (∀ i r c, ‖b i r c‖ ≤ ε) →
    ∀ m ≠ 0, ‖mahlerCoefficient 1 (katz 𝒱 b 1 C) m‖ ≤ (p : ℝ)⁻¹ ^ m.degree := by
  obtain ⟨c, c1, hc⟩ : ∃ c : ℝ, 1 ≤ c ∧ ∀ u v, ‖C u v‖ ≤ c :=
    ((eventually_ge_atTop 1).and (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_ge_atTop _)).exists
  have p0 := NeZero.pos p
  refine ⟨(p : ℝ)⁻¹ / c, by positivity, fun b hb m hm => ?_⟩
  have e0 : 0 ≤ (p : ℝ)⁻¹ / c := by positivity
  have e1 : (p : ℝ)⁻¹ / c < 1 := (div_le_self (by positivity) c1).trans_lt (Padic.norm_p (p := p) ▸ Padic.norm_p_lt_one)
  suffices h : ∀ n, Bd ((p : ℝ)⁻¹ / c) n c (katz 𝒱 b 1 C) by
    have := norm_mahler_mul_le_of_bounded (F := 1) (z := 1) (fun _ => ⟨1, by simp, fun _ => ⟨.const e0 norm_one.le, .const e0 (a := 1 - 1) (by simpa)⟩⟩) (by simp) h m
    simp only [Pi.one_apply, mul_one] at this
    rw [div_pow, mul_div_left_comm] at this
    exact this.trans (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (le_self_pow₀ c1 (by rwa [Ne, Finsupp.degree_eq_zero_iff])) (by positivity)))
  generalize (p : ℝ)⁻¹ / c = ε at *
  let A := fun (σ : L.Emb p K) (k : I →₀ ℕ) => (embIn ℂ_[p] σ).mapMatrix (latPt b k)
  have en : ∀ σ n r c, Bd ε n 1 (A σ · r c) := fun σ => bd_entry e0 e1.le (embIn ℂ_[p] σ) fun i r c => (FarTwistSite.norm_embIn σ _).trans_le (hb i r c)
  have un : ∀ σ k, ‖(A σ k).det‖ = 1 := fun σ k => Smooth.norm_unit (lt_of_le_of_lt (by
    simpa only [A, latPt_zero, map_one, Matrix.det_one, one_mul] using (Bd.det e0 (en σ 2)).osc (by positivity) k) e1)
  intro n
  let S := Smooth.ring I ℂ_[p] n e0
  have zp : ∀ σ (j : ℤ), (fun k => (A σ k).det) ^ j ∈ S := fun σ j => by
    obtain ⟨j, rfl | rfl⟩ := j.eq_nat_or_neg
    · rw [zpow_natCast]; exact S.pow_mem (Bd.det e0 (en σ n)) j
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact S.pow_mem ((Bd.det e0 (en σ n)).inv (un σ)) j
  have po : ∀ σ P, (fun k => evalMat (A σ k) P) ∈ S := fun σ P => by
    induction P using MvPolynomial.induction_on with
    | C a => exact Bd.congr (intCast_mem S a) rfl (by simp [evalMat])
    | add _ _ a b => exact Bd.congr (S.add_mem a b) rfl (by simp [evalMat])
    | mul_X _ i a => exact Bd.congr (S.mul_mem a (en σ n i.1 i.2)) rfl (by simp [evalMat])
  refine (Bd.sum e0 (by positivity) fun u => Bd.sum e0 (by positivity) fun v => (Bd.const e0 (hc u v)).mul
    (S.mul_mem (S.prod_mem (t := .univ) fun σ _ => zp σ (-N)) (S.prod_mem (t := .univ) fun σ _ =>
      S.mul_mem (zp σ 𝒱.shift) (po σ (𝒱.poly (v σ) (u σ)))))).congr (mul_one c) fun k => ?_
  obtain ⟨g, e⟩ : ∃ g : GL (Fin N) K, g.1 = latPt b k := (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit fun h => by
    have := un K.val k; rw [← RingHom.map_det, h] at this; simp at this)
  rw [katz, ← e, ext0, Units.val_injective.extend_apply, one_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => congrArg (C u v * ·) ?_
  simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, A, ← e]
  refine congrArg₂ (· * ·) (.trans (by simp only [← RingHom.map_det]; rfl) (algHom_apply (fun _ => -(N : ℤ)) g.det).symm) (Finset.prod_congr rfl fun σ _ => ?_)
  exact congrArg (· * _) (Units.val_zpow_eq_zpow_val (g.map (embIn ℂ_[p] σ)).det _).symm

end ArtinSoluble.L.Vec
