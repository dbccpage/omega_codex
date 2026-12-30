import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Construction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Biextension

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
open Filter Topology Matrix MvPowerSeries

theorem symmetry_of_parallelogram {H : Type} [AddCommGroup H] (q : ℕ × ℕ → H)
    (h : ∀ v w, q (v + w + w) + q v = 2 • q (v + w) + 2 • q w) (N : ℕ) :
    q (N, 1) + q (1, 0) + q (0, N) = q (1, N) + q (0, 1) + q (N, 0) := by
  induction N using Nat.twoStepInduction with
  | zero => abel
  | one => abel
  | more n k₀ k₁ =>
    have h₁ := h (n, 1) (1, 0)
    have h₂ := h (n, 0) (1, 0)
    have h₃ := h (1, n) (0, 1)
    have h₄ := h (0, n) (0, 1)
    simp only [Prod.mk_add_mk, add_zero, add_assoc, Nat.reduceAdd] at h₁ h₂ h₃ h₄
    linear_combination (norm := module) h₁ - h₂ - h₃ + h₄ + 2 • k₁ - k₀

theorem dotProduct_riemannForm {R : Type} [CommRing R] {g : ℕ} (u v : Fin (g + g) → R) :
    u ⬝ᵥ Family.riemannForm R g *ᵥ v = ∑ i, u (Fin.castAdd g i) * v (Fin.natAdd g i) -
      ∑ i, v (Fin.castAdd g i) * u (Fin.natAdd g i) := by
  simp [dotProduct, mulVec, Family.riemannForm, Fin.sum_univ_add, one_apply, sub_eq_add_neg, mul_comm,
    -Fin.natAdd_eq_addNat]

variable {p g : ℕ} [hp : Fact p.Prime]

theorem norm_sub_one_lt {x : ℂ_[p]} {n : ℕ} (hx : x ^ p ^ n = 1) : ‖x‖ ≤ 1 ∧ ‖x - 1‖ < 1 := by
  have hn := pow_ne_zero n hp.out.ne_zero
  have h1 : ‖x‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1 (by simp [← norm_pow, hx])
  let u : unitBall ℂ_[p] := ⟨x, h1⟩ - 1
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out u 1 n
  have : (x - 1) ^ p ^ n = p * (-(u * r)).1 := by
    have := congrArg Subtype.val hr
    simp only [u] at this ⊢
    push_cast at this ⊢
    rw [sub_add_cancel, hx, one_pow] at this
    linear_combination -this
  refine ⟨h1, (pow_lt_one_iff_of_nonneg (norm_nonneg _) hn).1 ?_⟩
  rw [← norm_pow, this, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (-(u * r)).2).trans_lt (norm_prime_lt_one _)

variable {K : IntermediateField ℚ_[p] ℂ_[p]} {ε : ℕ → ℂ_[p]} (P : PeriodRing K ε)

def principalUnits : Submonoid P.B where
  carrier := {x | x ∈ P.A ∧ ‖x - 1‖ < 1}
  one_mem' := ⟨P.A.one_mem, by simp⟩
  mul_mem' {x y} hx hy := ⟨P.A.mul_mem hx.1 hy.1, by
    rw [show x * y - 1 = (x - 1) * (y - 1) + ((x - 1) + (y - 1)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      ((norm_mul_le_of_le hx.2.le le_rfl).trans_lt (by simpa using hy.2))
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx.2 hy.2)))⟩

def logGraph : AddSubgroup (P.B × Additive ℂ_[p]ˣ) where
  carrier := {z | ∃ x ∈ principalUnits P, ∃ y ∈ principalUnits P,
    z.1 = logAt K x - logAt K y ∧ P.θ x = P.θ y * (z.2.toMul : ℂ_[p]ˣ)}
  zero_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
  add_mem' := by
    rintro z z' ⟨x, hx, y, hy, h, k⟩ ⟨x', hx', y', hy', h', k'⟩
    refine ⟨_, mul_mem hx hx', _, mul_mem hy hy', ?_, ?_⟩
    · rw [logAt_mul p hx.2 hx'.2, logAt_mul p hy.2 hy'.2, Prod.fst_add, h, h', sub_add_sub_comm]
    · simp [k, k', mul_mul_mul_comm]
  neg_mem' := by
    rintro z ⟨x, hx, y, hy, h, k⟩
    exact ⟨y, hy, x, hx, by simp [h, k]⟩

theorem mem_logGraph {x : P.B} (hx : x ∈ principalUnits P) {z : P.B × Additive ℂ_[p]ˣ}
    (h : z.1 = logAt K x) (k : P.θ x = (z.2.toMul : ℂ_[p]ˣ)) : z ∈ logGraph P := by
  have : logAt K (1 : P.B) = 0 := by
    simpa using logAt_mul (K := K) (x := (1 : P.B)) (y := 1) p (by simp) (by simp)
  exact ⟨x, hx, 1, one_mem _, by simp [h, k, this]⟩

theorem exists_norm_sub_le_of_mem_logGraph :
    ∃ M, ∀ z ∈ logGraph P, ∀ w ∈ logGraph P, z.2 = w.2 → ‖z.1 - w.1‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_logAt_sub_le (K := K) (B := P.B) p P.radius_mem.2
  refine ⟨M, fun z hz w hw e => ?_⟩
  obtain ⟨x, hx, y, hy, h, k⟩ := sub_mem hz hw
  rw [← Prod.fst_sub, h]
  refine hM x y hx.2 ((P.norm_le _ (P.A.sub_mem hx.1 hy.1)).trans ?_)
  simpa [k, e] using P.radius_mem.1.le

theorem point_pow_nsmul {F : ThetaLaw ℂ_[p] g} (D : Torsion ε F) (n : ℕ) (t : D.T) :
    D.point n (p ^ n • t) = 0 := by
  induction n with
  | zero => exact D.point_zero _
  | succ n ih => rw [pow_succ', mul_smul, D.point_succ, ih]

variable {P} {G : ThetaLaw K g} {D : Torsion ε (mapLaw (algebraMap K ℂ_[p]) G)}

variable (G) in
def biextension (y : ℤ × ℤ → Fin g → P.B) (v w : ℤ × ℤ) : P.B :=
  evalAt (y (v + w)) G.logTheta - evalAt (y v) G.logTheta - evalAt (y w) G.logTheta

variable (hG : IsIntegralLaw G)
include hG

section level
variable {a b : Fin g → P.B} {y : ℤ × ℤ → Fin g → P.B} (hy : AreCombinations G a b y) {n : ℕ}
  {s t : D.T}
include hy

theorem isLift_nsmul {v : ℤ × ℤ} (hv : IsLift P (y v) (D.point n s)) (k : ℕ) :
    IsLift P (y (k • v)) (D.point n (k • s)) := by
  induction k with
  | zero =>
    have : D.point n 0 = 0 := by simpa using point_pow_nsmul D n 0
    simp [IsLift, hy.zero, this]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ← hy.add]
    exact isLift_addAt hG ih hv

theorem exists_mem_logGraph (ha : IsLift P (y (1, 0)) (D.point n s))
    (hb : IsLift P (y (0, 1)) (D.point n t)) : ∃ z ∈ logGraph P,
    z.1 = biextension G y (p ^ n • (1, 0)) (0, 1) - biextension G y (p ^ n • (0, 1)) (1, 0) ∧
    (z.2.toMul : ℂ_[p]ˣ) =
      ε n ^ (PadicInt.toZModPow n (s.1 ⬝ᵥ Family.riemannForm ℤ_[p] g *ᵥ t.1)).val := by
  obtain ⟨ϑ, h0, -, hϑ, hweil⟩ := D.weil n s t
  let c : ℕ × ℕ →+ ℤ × ℤ := (Nat.castAddMonoidHom ℤ).prodMap (Nat.castAddMonoidHom ℤ)
  let L (v : ℤ × ℤ) := IsLift P (y v) (D.point n (v.1 • s + v.2 • t))
  have hl (v) : L (c v) := by
    simpa [L, c, hy.add, Prod.map, -nsmul_eq_mul, nsmul_one] using
      isLift_addAt hG (isLift_nsmul hG hy ha v.1) (isLift_nsmul hG hy hb v.2)
  let q (v : ℤ × ℤ) : P.B × Additive ℂ_[p]ˣ := (evalAt (y v) G.logTheta, .ofMul (.mk0 _ (h0 v)))
  have hq {v w} (hv : L v) (hw : L w) : q (v + w) + q (v - w) - (2 • q v + 2 • q w) ∈ logGraph P := by
    have hD := (hv.sumElim hw).eval (norm_sumElim_lt (D.norm_lt ..) (D.norm_lt ..))
      hG.parallelogram_mem
    refine mem_logGraph P ⟨hD.1, ?_⟩ (sub_eq_of_eq_add' ?_) ?_
    · simpa [hG.constantCoeff_parallelogram] using norm_evalAt_sub_constantCoeff_lt
        hG.parallelogram_mem (norm_sumElim_lt (hy.norm_lt v) (hy.norm_lt w))
    · have := logTheta_addAt hG p (hy.norm_lt v) (hy.norm_lt w)
      rwa [hy.add, hy.sub] at this
    · simp [q, hϑ, h0, hD.2, mapLaw]
  have key := symmetry_of_parallelogram (fun v => (q (c v) : _ ⧸ logGraph P)) (fun v w => by
    have := hq (hl (v + w)) (hl w)
    rw [← c.map_add, show c (v + w) - c w = c v by rw [c.map_add, add_sub_cancel_right]] at this
    exact QuotientAddGroup.eq_iff_sub_mem.2 this) (p ^ n)
  refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 key, ?_, ?_⟩
  · simp [q, c, biextension, -nsmul_eq_mul, nsmul_one]
    abel
  · simp [q, c, hweil, h0]

end level

variable {period : D.T → Fin (g + g) → P.B} (h : IsLimit P D period)
include h

theorem IsLimit.tendsto_biextension {a b : ℕ → Fin g → P.B} {y : ℕ → ℤ × ℤ → Fin g → P.B}
    (hy : ∀ n, AreCombinations G (a n) (b n) (y n)) {v w : ℤ × ℤ} {s t : D.T}
    (hv : ∀ n, IsLift P (y n v) (D.point n s)) (hw : ∀ n, IsLift P (y n w) (D.point n t)) :
    Tendsto (fun n => p ^ n • biextension G (y n) (p ^ n • v) w) atTop
      (𝓝 (∑ i, period s (Fin.castAdd g i) * period t (Fin.natAdd g i))) := by
  obtain ⟨M, hM⟩ := exists_norm_biextension_sub_le (B := P.B) hG p P.radius_mem.1.le P.radius_mem.2
  have hz (n i) : evalAt (y n (p ^ n • v)) (G.log i) = p ^ n • evalAt (y n v) (G.log i) :=
    map_nsmul (AddMonoidHom.mk' (fun v => evalAt (y n v) (G.log i)) fun v w => by
      simpa only [(hy n).add] using formalLog_addAt hG p ((hy n).norm_lt v) ((hy n).norm_lt w) i) _ v
  simp only [biextension, ← (hy _).add]
  refine tendsto_of_norm_sub_le K ?_ fun n => hM _ _
    ((isLift_nsmul hG (hy n) (hv n) _).norm_le_radius (point_pow_nsmul D n s)) ((hy n).norm_lt w)
  refine (tendsto_finsetSum _ fun i _ => (h s _ _ hv).mul (h t _ _ hw)).congr fun n => ?_
  simp only [quasiLog_castAdd, quasiLog_natAdd, hz, Finset.smul_sum, mul_smul_comm]

theorem IsLimit.legendre (hε : IsRootSystem ε) (s t : D.T) :
    period s ⬝ᵥ Family.riemannForm P.B g *ᵥ period t =
      ofInt K (s.1 ⬝ᵥ Family.riemannForm ℤ_[p] g *ᵥ t.1) • P.t := by
  choose a ha using fun t n => exists_isLift P _ (D.norm_lt n t)
  choose y hy using fun n =>
    exists_areCombinations hG ((ha s n).norm_lt (D.norm_lt ..)) ((ha t n).norm_lt (D.norm_lt ..))
  have hs n : IsLift P (y n (1, 0)) (D.point n s) := (hy n).fst ▸ ha s n
  have ht n : IsLift P (y n (0, 1)) (D.point n t) := (hy n).snd ▸ ha t n
  choose z hz hz₁ hz₂ using fun n => exists_mem_logGraph hG (hy n) (hs n) (ht n)
  have h1 n := norm_sub_one_lt (hε n).1.pow_eq_one
  choose e he using fun n => P.exists_lift _ (h1 n).1
  have hu n : (logAt K (e n), .ofMul (.mk0 _ ((hε n).1.ne_zero (NeZero.ne _)))) ∈ logGraph P :=
    mem_logGraph P ⟨(he n).1, (P.norm_le _ (P.A.sub_mem (he n).1 P.A.one_mem)).trans_lt
      (max_lt P.radius_mem.2 (by simpa [(he n).2] using (h1 n).2))⟩ rfl (he n).2
  obtain ⟨M, hM⟩ := exists_norm_sub_le_of_mem_logGraph P
  generalize s.1 ⬝ᵥ Family.riemannForm ℤ_[p] g *ᵥ t.1 = c at *
  refine tendsto_nhds_unique (l := atTop) (f := fun n => p ^ n • (z n).1) ?_ ?_
  · simpa only [dotProduct_riemannForm, hz₁, smul_sub] using
      (h.tendsto_biextension hG hy hs ht).sub (h.tendsto_biextension hG hy ht hs)
  refine tendsto_of_norm_sub_le K ?_ fun n => hM _ (hz n) _
    (nsmul_mem (hu n) (PadicInt.toZModPow n c).val) (Additive.toMul.injective (Units.ext (hz₂ n)))
  refine ((tendsto_val K _ norm_ofInt_le c).smul (P.tendsto_t e he)).congr fun n => ?_
  rw [Nat.cast_smul_eq_nsmul]
  exact smul_comm _ _ (logAt K (e n))

end MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
