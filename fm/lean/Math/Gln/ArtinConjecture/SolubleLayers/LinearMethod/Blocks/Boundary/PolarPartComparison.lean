import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.FrobeniusEquation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Blk.BlockBoundary
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]
  {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]

namespace SameExp
theorem dvd_smul {l x : Per p R} {s t : ℝ} (w : Weil p) (e : s + deg w = t) (h : Per.res (.pure t) l ∣ Per.res _ x) :
    Per.res (.pure s) (w • l) ∣ Per.res _ (w • x) := by
  have := map_dvd (Ann.mor (J' := .pure s) w (by simpa using e)) h
  rwa [Ann.mor_res, Ann.mor_res] at this

theorem fontaineMap_eq_zero_of_dvd {l x : Per p R} (h : Per.res (.pure 0) l ∣ Per.res _ x) (z : fontaineMap l = 0) : fontaineMap x = 0 := by
  obtain ⟨y, e⟩ := h
  have : ‖fontaineMap x‖ ≤ ‖Per.res _ x - Per.res _ l * y‖ := Ann.dense_res.induction_on y (isClosed_le continuous_const (by fun_prop))
    fun y => by simpa [fontaineMap_mul, z] using norm_fontaineMap_le (x - l * y)
  rwa [e, sub_self, norm_zero, norm_le_zero_iff] at this

variable {T : Set ℤ} {z : ∀ n, Div.Factor p n} {l : Per p R} (h : Div.Splits T z l) {J : Ivl}
include h

theorem regular (k : ℕ) : IsLeftRegular (Per.res J l ^ k) := IsLeftRegular.pow k fun _ _ => h.cancel

theorem interpolate (y : ℤ → Per p R) (k : ℕ) : ∃ u, ∀ d : ℤ, Per.res (.pure d) (l ^ k) ∣ Per.res _ (u - y d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    choose u v e using ih
    obtain ⟨s, -, hs⟩ := h.interpolate
    refine ⟨u - l ^ k * s v, fun d => ?_⟩
    rw [sub_right_comm, map_sub, e, pow_succ, map_mul, map_mul, ← mul_sub]
    exact mul_dvd_mul_left _ (dvd_sub_comm.1 (hs v d))

theorem pow_dvd {k : ℕ} {x : Per p R} (e : ∀ d : ℤ, Per.res (.pure d) (l ^ k) ∣ Per.res _ x) : l ^ k ∣ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, map_mul] at e ⊢
    obtain ⟨y, rfl⟩ := ih fun d => dvd_of_mul_right_dvd (e d)
    exact mul_dvd_mul_left _ (h.dvd fun d _ => (regular h k).dvd_cancel_left.1 (by simpa using e d))

theorem about_dvd {k : ℕ} {x : Per p R} {d : ℤ} (e : Per.res (.pure d) (l ^ k) ∣ Per.res _ x) :
    Per.res (about d) (l ^ k) ∣ Per.res _ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, map_mul] at e ⊢
    obtain ⟨y, hy⟩ := ih (dvd_of_mul_right_dvd e)
    rw [hy]
    refine mul_dvd_mul_left _ (h.ann_dvd fun n _ hn => (regular h k).dvd_cancel_left.1 ?_)
    obtain rfl : n = d := by
      obtain ⟨a, b⟩ : (d - 1 / 2 : ℝ) ≤ n ∧ n ≤ (d + 1 / 2 : ℝ) := hn
      have : n < d + 1 ∧ d < n + 1 := by rify; constructor <;> linarith
      omega
    rw [← Ann.res_res (Ann.pure_le hn) x, hy] at e
    simpa using e
end SameExp

open SameExp in
theorem same_exp (hp : p ≠ 2) (F : Frame K) {Φ : weil K} (hΦ : IsFrob Φ) {χ δ : Kˣ →ₜ* Rˣ} (e : ∀ u : Kˣ, ‖(u : K)‖ = 1 → χ u = δ u)
    (one : χ (recip Φ) = 1) {σ : Emb p K} (pos : Pos δ σ) (n : ℕ) :
    Same Φ (-n) ((δ (recip Φ) ^ ((deg (F.pt σ) + n) / deg Φ.1) : Rˣ).val • F.exp χ σ) (F.exp δ σ) := by
  obtain ⟨k, k0, wδ⟩ := pos
  have wχ : wt χ σ = k := by
    let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) R
    rw [← wδ, ← sub_eq_zero, ← wt_div]
    exact wt_of_unramified (fun u h => mul_inv_eq_one.2 (e u h)) σ
  have eI (g : inertia K) : χ (recip (ofI g)) = δ (recip (ofI g)) :=
    e _ ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne').1 (by rw [norm_recip]; simp))
  obtain ⟨s, c, hc, s1⟩ := F.exists_isPolar hp wχ
  have sp := F.splits R hp σ
  generalize hi : (deg (F.pt σ) + n) / deg Φ.1 = i
  obtain ⟨u, hu⟩ := interpolate sp (fun d => algebraMap R _ (δ (recip Φ) ^ (i - (d + n) / deg Φ.1) : Rˣ)) k
  have u1 : fontaineMap (F.pt σ • u) = 1 := by
    have := fontaineMap_eq_zero_of_dvd (dvd_smul (F.pt σ) (zero_add _) ((map_dvd _ (dvd_pow_self _ k0.ne')).trans (hu _)))
      (by rw [F.fontaineMap_smul_ell hp, (F.per_eq_zero hp σ σ).2 rfl, map_zero])
    simpa [hi, smul_sub, fontaineMap_one, sub_eq_zero] using this
  have inv (w : weil K) : F.ell R σ ^ k ∣ (δ (recip w) : R) • w.1 • u - (χ (recip w) : R) • u := pow_dvd sp fun d => by
    have a := (map_dvd (Per.res (.pure d)) (show F.ell R σ ^ k ∣ w.1 • F.ell R σ ^ k by
      rw [smul_pow', F.smul_ell, Algebra.smul_def]; exact pow_dvd_pow_of_dvd (dvd_mul_left _ _) _)).trans
      (dvd_smul w.1 (by simp) (hu (d + deg w.1)))
    have b : δ (recip w) * δ (recip Φ) ^ (i - (d + deg w.1 + n) / deg Φ.1) = χ (recip w) * δ (recip Φ) ^ (i - (d + n) / deg Φ.1) := by
      obtain ⟨g, m, rfl⟩ := FrobeniusEquationRadii.exists_eq hΦ w
      rw [show d + deg (ofI g * Φ ^ m).1 + n = d + n + m * deg Φ.1 by simp; ring, Int.add_mul_ediv_right _ _ hΦ.1.ne']
      simp only [map_mul, map_zpow, one, eI, one_zpow]; group
    have b := congrArg (fun x : Rˣ => algebraMap R (Ann p R (.pure d)) x) b
    refine ((a.mul_left (algebraMap R _ (δ (recip w)))).sub ((hu d).mul_left (algebraMap R _ (χ (recip w))))).trans (dvd_of_eq ?_)
    simp only [smul_sub, smul_algebraMap, map_sub, Algebra.smul_def, map_mul, AlgHom.commutes, Units.val_mul] at b ⊢
    linear_combination -b
  choose v hv using inv
  obtain ⟨c', hc'⟩ : ∃ c', F.IsPolar δ σ k (u * s) c' := ⟨fun w _ => v w * algebraMap _ R (σ (recip w) ^ k)⁻¹ • w.1 • s + u * c w (), fun w => by
    rw [mul_add, ← mul_assoc, ← hv, mul_left_comm, hc]
    simp only [Algebra.smul_def, map_mul, smul_mul']; ring⟩
  refine ⟨(δ (recip Φ) ^ i : Rˣ).val • c, Submodule.smul_mem _ _ (F.isPolar_mem hp hc), c', F.isPolar_mem hp hc', ?_, ?_, fun j hj => ?_⟩
  · rw [cls_smul _ (F.isPolar_mem hp hc), F.cls_isPolar hp wχ hc, s1, one_smul]
  · rw [F.cls_isPolar hp wδ hc', smul_mul', fontaineMap_mul, u1, s1, one_mul, one_smul]
  rw [show -(n : ℝ) + j = (j - n : ℤ) by push_cast; ring]
  have a := about_dvd sp (hu (j - n))
  rw [sub_add_cancel, Int.ediv_eq_zero_of_lt hj.1 hj.2, sub_zero] at a
  generalize about _ = J at a ⊢
  generalize (δ (recip Φ) ^ i : Rˣ).val = α at a ⊢
  obtain ⟨x, hx⟩ := a.mul_right (Per.res J s)
  refine ⟨fun _ => -x, funext₂ fun g _ => regular sp k ?_⟩
  have h₁ := congrArg (Per.res J) (hc (ofI g))
  have h₂ := congrArg (Per.res J) (hc' (ofI g))
  have h₃ := congrArg (Ann.mor (J' := J) (ofI g).1 (by simp)) hx
  have h₄ := congrArg (fun a => algebraMap R (Ann p R J) (algebraMap _ R a)) (inv_mul_cancel₀ (a := σ (recip (ofI g)) ^ k) (by simp))
  generalize (σ (recip (ofI g)) ^ k)⁻¹ = b at h₁ h₂ h₄
  simp only [inertiaCoboundary_apply, twI, Pi.sub_apply, Pi.smul_apply, annulusTwist_apply, Fintype.sum_unique, ofChar_apply, inertiaRestrict₂, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [map_mul, map_pow, map_sub, map_neg, map_one, Ann.mor_res, F.smul_ell, Algebra.smul_def, AlgHom.commutes, smul_mul', eI] at h₁ h₂ h₃ h₄ hx ⊢
  linear_combination h₂ - algebraMap R _ α * h₁ - hx + algebraMap R _ (δ (recip (ofI g))) *
    (algebraMap R _ (algebraMap _ R b) * h₃ + Per.res J (F.ell R σ) ^ k * Ann.mor (J' := J) (ofI g).1 (by simp) x * h₄)

end ArtinSoluble.L.Blk.BlockBoundary
