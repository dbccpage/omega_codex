import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Ruzsa
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.IntersectionNumbers

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open Grand.Variety (late)
open Grand.Volume (Exact vol)
open Grand.Chow (of)
open scoped Pointwise

section
variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {d m : ℕ} {P : Val E → ℝ}

theorem tendsto_coeff {s : Finset ℕ} {a g : ℕ → ℝ} {c : ℝ} (z : ∀ i ∈ s, 0 ≤ a i) (mem : d ∈ s) (lim : Tendsto g atTop (𝓝 c))
    (le : ∀ᶠ t : ℕ in atTop, (∑ i ∈ s, a i * t ^ i) / t ^ d ≤ g t) : Tendsto (fun t : ℕ => (∑ i ∈ s, a i * t ^ i) / t ^ d) atTop (𝓝 (a d)) := by
  simp only [Finset.sum_div, mul_div_assoc] at le ⊢
  rw [show a d = ∑ i ∈ s, if i = d then a i else 0 by simp [mem]]
  refine tendsto_finsetSum _ fun i h => ?_
  obtain l | rfl | l := lt_trichotomy i d
  · simpa [l.ne] using ((tendsto_pow_div_pow_atTop_zero l).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (a i)
  · exact tendsto_nhds_of_eventually_eq ((eventually_ne_atTop 0).mono fun t n => by simp [n])
  obtain e | p := (z i h).eq_or_lt
  · simp [← e]
  refine absurd lim (not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ (le.mono fun t l => le_trans ?_ l)
    (((tendsto_pow_div_pow_atTop_atTop l).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop p)) c)
  exact Finset.single_le_sum (f := fun i => a i * ((t : ℝ) ^ i / t ^ d)) (fun i h => mul_nonneg (z i h) (by positivity)) h

theorem exists_nonneg_polytope (p : IsPolytope P) : ∃ Q, IsPolytope Q ∧ 0 ≤ Q ∧ of P = of Q := by
  obtain ⟨s, le, eq⟩ := isPolytope_iff.1 p
  obtain ⟨ψ, m, -⟩ := eq 0
  exact ⟨fun G => P G + G (-ψ), p.add (Toric.isPolytope_lin _), fun G => by simpa using le ψ m G, (Chow.of_add_unit p.toric _).symm⟩

theorem map_prod_eq_of_pow {L L' : Chow E →ₗ[ℝ] ℝ} (h : ∀ P, IsPolytope P → 0 ≤ P → L (of P ^ m) = L' (of P ^ m)) {P : Fin m → Val E → ℝ} (p : ∀ i, IsPolytope (P i)) :
    L (∏ i, of (P i)) = L' (∏ i, of (P i)) := by
  rw [Toric.map_prod_eq L _ p, Toric.map_prod_eq L' _ p]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨Q, q, z, e⟩ := exists_nonneg_polytope (P := ∑ i ∈ t, P i) (Finset.sum_induction _ _ (fun _ _ => .add) .zero fun i _ => p i)
  simp [e, h Q q z]

theorem num_pow_mul_pow_nonneg (Y : Numbers E d) {Q} (p : IsPolytope P) (q : IsPolytope Q) {i j : ℕ} (pos : 0 < i + j) : 0 ≤ Y.num (of P ^ i * of Q ^ j) := by
  simpa using Y.prod_nonneg (s := (.univ : Finset (Fin i ⊕ Fin j))) (F := Sum.elim (fun _ => P) fun _ => Q) (Finset.card_pos.1 (by simpa using pos)) (by simp [p, q])

theorem tendsto_top (Z : Numbers E d) (P Q : Chow E) : Tendsto (fun t : ℕ => Z.num ((P + (t : ℝ) • Q) ^ d) / t ^ d) atTop (𝓝 (Z.num (Q ^ d))) := by
  have : Continuous fun s : ℝ => Z.num ((s • P + Q) ^ d) := by simp only [add_pow, smul_pow, smul_mul_assoc, map_sum, map_smul]; fun_prop
  refine ((this.tendsto' 0 _ (by simp)).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).congr' ((eventually_gt_atTop 0).mono fun t p => ?_)
  dsimp only [Function.comp]
  rw [div_eq_inv_mul, ← inv_pow, ← smul_eq_mul, ← map_smul, ← smul_pow, smul_add, inv_smul_smul₀ (by positivity)]

theorem of_nsmul_real {P : Val E → ℝ} (p : IsPolytope P) (t : ℕ) : of (t • P) = (t : ℝ) • of P := by rw [Chow.of_nsmul p.toric, Nat.cast_smul_eq_nsmul]

def IsRuzsa (Y : Numbers E' m) (Z : Numbers E d) (f : E →+ E') : Prop := ∀ P Q R, IsPolytope P → IsPolytope Q → IsPolytope R → 0 ≤ P → 0 ≤ Q → 0 ≤ R →
  0 < Z.num (of P ^ d) → Y.num ((Chow.map f (of Q) + of R) ^ m) ≤ Y.num ((Chow.map f (of P) + of R) ^ m) / Z.num (of P ^ d) * Z.num ((of P + of Q) ^ d)

theorem IsRuzsa.tendsto {Y : Numbers E' (d + m)} {Z : Numbers E d} {f : E →+ E'} (h : IsRuzsa Y Z f) (pos : 0 < d) {A} (a : IsPolytope A) (a0 : 0 ≤ A)
    (big : 0 < Z.num (of A ^ d)) {Q R} (q : IsPolytope Q) (r : IsPolytope R) (q0 : 0 ≤ Q) (r0 : 0 ≤ R) :
    Tendsto (fun t : ℕ => Y.num ((Chow.map f (of (t • Q)) + of R) ^ (d + m)) / t ^ d) atTop (𝓝 ((d + m).choose d * Y.num (Chow.map f (of Q ^ d) * of R ^ m))) := by
  have e (t : ℕ) : Y.num ((Chow.map f (of (t • Q)) + of R) ^ (d + m)) =
      ∑ i ∈ .range (d + m + 1), (d + m).choose i * Y.num (Chow.map f (of Q ^ i) * of R ^ (d + m - i)) * t ^ i := by
    simp only [of_nsmul_real q, add_pow, ← nsmul_eq_mul', smul_pow, smul_mul_assoc, map_sum, map_smul, map_nsmul, map_pow]
    exact Finset.sum_congr rfl fun i _ => by simp only [nsmul_eq_mul, smul_eq_mul]; ring
  simp only [e]
  convert tendsto_coeff (d := d) (s := .range (d + m + 1)) (a := fun i => (d + m).choose i * Y.num (Chow.map f (of Q ^ i) * of R ^ (d + m - i)))
    (fun i _ => ?_) (by simp) ((tendsto_top Z (of A) (of Q)).const_mul (Y.num ((Chow.map f (of A) + of R) ^ (d + m)) / Z.num (of A ^ d)))
    (.of_forall fun t => ?_) using 2
  · simp
  · rw [map_pow, Chow.map_of f q.toric]; exact mul_nonneg (by simp) (num_pow_mul_pow_nonneg Y (q.comp f) r (by omega))
  · rw [← e, ← of_nsmul_real q, ← mul_div_assoc]; gcongr; exact h A _ R a (q.nsmul t) r a0 (nsmul_nonneg q0 t) r0 big

theorem exists_projection (Y : Numbers E' (d + m)) (Z : Numbers E d) (f : E →+ E') (pos : 0 < d) {A} (a : IsPolytope A) (a0 : 0 ≤ A) (big : 0 < Z.num (of A ^ d))
    (h : ∀ P Q R, IsPolytope P → IsPolytope Q → IsPolytope R → 0 ≤ P → 0 ≤ Q → 0 ≤ R → 0 < Z.num (of P ^ d) →
      Y.num ((Chow.map f (of Q) + of R) ^ (d + m)) ≤ Y.num ((Chow.map f (of P) + of R) ^ (d + m)) / Z.num (of P ^ d) * Z.num ((of P + of Q) ^ d))
    {R : Fin m → Val E' → ℝ} (r : ∀ i, IsPolytope (R i)) : ∃ c, ∀ z, Y.num (Chow.map f z * ∏ i, of (R i)) = c * Z.num z := by
  have top := tendsto_top Z
  have mul := @of_nsmul_real E _
  have lim := @IsRuzsa.tendsto _ _ _ _ _ _ Y Z f h pos A a a0 big
  have le {P Q R} (p : IsPolytope P) (q : IsPolytope Q) (r : IsPolytope R) (p0 : 0 ≤ P) (q0 : 0 ≤ Q) (r0 : 0 ≤ R) (big : 0 < Z.num (of P ^ d)) :
      Y.num (Chow.map f (of Q ^ d) * of R ^ m) * Z.num (of P ^ d) ≤ Y.num (Chow.map f (of P ^ d) * of R ^ m) * Z.num (of Q ^ d) := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (d + m).choose d from mod_cast Nat.choose_pos (by simp))
    rw [← mul_assoc, ← mul_assoc]
    refine ge_of_tendsto ((lim p r p0 r0).mul_const _) ((eventually_gt_atTop 0).mono fun s s0 => ?_)
    have e : Z.num (of (s • P) ^ d) = s ^ d * Z.num (of P ^ d) := by rw [mul p, smul_pow, map_smul, smul_eq_mul]
    refine le_of_tendsto_of_tendsto' ((lim q r q0 r0).mul_const _) ((top (of (s • P)) (of Q)).const_mul _) fun t => ?_
    grw [h _ _ R (p.nsmul s) (q.nsmul t) r (nsmul_nonneg p0 s) (nsmul_nonneg q0 t) r0 (by rw [e]; positivity), e, mul q]
    exact le_of_eq (by field_simp)
  refine ⟨Y.num (Chow.map f (of A ^ d) * ∏ i, of (R i)) / Z.num (of A ^ d), LinearMap.congr_fun
    (f := Y.num ∘ₗ .mulRight ℝ (∏ i, of (R i)) ∘ₗ (Chow.map f).toLinearMap) (g := (_ : ℝ) • Z.num) (Chow.linearMap_ext fun n P p => ?_)⟩
  obtain rfl | ne := eq_or_ne n d
  · refine map_prod_eq_of_pow (fun Q q q0 => ?_) p
    refine (map_prod_eq_of_pow (L := Y.num ∘ₗ .mulLeft ℝ (Chow.map f (of Q ^ n)))
      (L' := (Z.num (of Q ^ n) / Z.num (of A ^ n)) • Y.num ∘ₗ .mulLeft ℝ (Chow.map f (of A ^ n))) (fun R r r0 => ?_) r).trans (by simp; ring)
    change Y.num (_ * _) = _ * Y.num (_ * _)
    rw [div_mul_eq_mul_div, eq_div_iff big.ne', mul_comm (Z.num _)]
    refine (le a q r a0 q0 r0 big).antisymm ?_
    obtain e | l := (show 0 ≤ Z.num (of Q ^ n) by simpa using num_pow_mul_pow_nonneg Z q q (j := 0) pos).eq_or_lt
    · rw [← e, mul_zero, map_pow, Chow.map_of f q.toric]; exact mul_nonneg (num_pow_mul_pow_nonneg Y (q.comp f) r (by omega)) big.le
    · exact le q a r q0 a0 r0 l
  · simpa [Z.graded P ne, Chow.map_of f (p _).toric] using
      Y.prod_eq_zero (s := (.univ : Finset (Fin n ⊕ Fin m))) (Sum.elim (fun i G => P i (G.comp f)) R) (by simpa)

end

namespace Compositum
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Laurent.Products Ω] {k : SubField Ω} [Exact k] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor} {φ : Flow k}
  (𝓚 : Compositum 𝓕 φ) {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) {d m : ℕ} (e : 𝓢.D = d) (j : J)

theorem vol_le_ratio {P Q : Val (𝓕 j).E → ℝ} {T} (p : IsPolytope P) (q : IsPolytope Q) (t : IsPolytope T) (p0 : 0 ≤ P) (q0 : 0 ≤ Q) (t0 : 0 ≤ T)
    (big : 0 < vol (𝓕 j).numbers P) :
    vol (𝓚.numbers 𝓢 e) (lift j Q + T) ≤ vol (𝓚.numbers 𝓢 e) (lift j P + T) / vol (𝓕 j).numbers P * vol (𝓕 j).numbers (P + Q) := by
  obtain ⟨X, x, -, x'⟩ := 𝓚.exists_box 𝓢 j p p0
  obtain ⟨V, y, -, y'⟩ := 𝓚.exists_box 𝓢 j q q0
  obtain ⟨M, f⟩ := (𝓚.sized 𝓢 (𝓚.isRow R)).exists_fills t t0
  replace f : Vol.Holds (𝓚.monos 𝓢) M (Toric.points T) := by simpa only [φ.along_one, one_smul] using f 1 one_pos
  have eq {X P Λ} (p : IsPolytope P) (x : Vol.Fills (𝓚.monos 𝓢) (𝓚.image j X) (Toric.points (lift j P))) (l : 0 < Λ) :
      𝓢.hull (𝓚.image j X * M) Λ = min (vol (𝓚.numbers 𝓢 e) (lift j P + T)) Λ := by
    refine 𝓚.hull_holds 𝓢 e ((isPolytope_lift p).add t) l ?_
    rw [Toric.points_add (isPolytope_lift p) t]
    exact .mul (by simpa only [φ.along_one, one_smul] using x 1 one_pos) f
  have o : Systems k late M := have ⟨_, r, o, _⟩ := f; .of_forall fun n => (r n).over (Finset.one_subset.1 (o n))
  obtain ⟨L, L0, l⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (vol (𝓚.numbers 𝓢 e) (lift j Q + T)))).exists
  rw [← min_eq_left l, ← eq q y' L0]
  refine hull_le_ratio 𝓢 p q x y big o (fun Λ (z : 0 ≤ Λ) => ?_) L0.le
  obtain ⟨S, κ, b, -⟩ := 𝓢.exists_base₂ ((𝓚.systems_image x.systems).mul o) o
  grw [← b.eq z, hullIn_mono (b.negligible.systems.mul b.over) b.pos z (le_add_of_nonneg_right zero_le_one), b.eq (by positivity), eq p x' (by positivity), min_le_left]

theorem exists_num_eq (pos : 0 < (𝓕 j).d) (sum : (𝓕 j).d + m = d) {T : Fin m → Val (∀ j, (𝓕 j).E) → ℝ} (t : ∀ i, IsPolytope (T i)) :
    ∃ c, ∀ z, (𝓚.numbers 𝓢 e).num (Chow.map (AddMonoidHom.single (fun j => (𝓕 j).E) j) z * ∏ i, of (T i)) = c * (𝓕 j).numbers.num z := by
  subst sum
  refine exists_projection _ _ _ pos (R j).polytope (R j).nonneg ((div_pos_iff_of_pos_right (by positivity)).1 (R j).big) (fun P Q T p q t p0 q0 t0 big => ?_) t
  have := 𝓚.vol_le_ratio 𝓢 e j p q t p0 q0 t0 (div_pos big (by positivity))
  simp only [Volume.vol, Chow.of_add (isPolytope_lift p).toric t.toric, Chow.of_add (isPolytope_lift q).toric t.toric, Chow.of_add p.toric q.toric] at this
  rw [Chow.map_of _ p.toric, Chow.map_of _ q.toric]
  exact ((div_le_iff₀ (by positivity)).1 this).trans_eq (by unfold lift; field_simp)

end Compositum
end FormsAsCovers.Powers
