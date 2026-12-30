import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Cocycles
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Defs


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

section
variable {G E : Type} [Group G] [NormedRing E] [MulSemiringAction G E] [IsUltrametricDist E]

private def gz (u : G → E) (d : Eˣ) (s : G) : E := d⁻¹.1 * u s * s • d.1

private theorem n1 (o : ‖(1 : E)‖ ≤ 1) {x : E} (h : ‖x - 1‖ ≤ 1) : ‖x‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_add_le_max (x - 1) 1).trans (max_le h o)

private theorem n2 (o : ‖(1 : E)‖ ≤ 1) {x y : E} {δ : ℝ} (l : δ ≤ 1) (h : ‖x - 1‖ ≤ δ) (k : ‖y - 1‖ ≤ δ) : ‖x * y - 1‖ ≤ δ := by
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by noncomm_ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (n1 o (h.trans l))).trans k)) h)

private theorem n3 {d : Eˣ} {δ : ℝ} (l : δ < 1) (h : ‖d.1 - 1‖ ≤ δ) : ‖d⁻¹.1 - 1‖ ≤ δ := by
  have := IsUltrametricDist.norm_add_le_max ((d⁻¹.1 - 1) * (1 - d.1)) (1 - d.1)
  rw [show (d⁻¹.1 - 1) * (1 - d.1) + (1 - d.1) = d⁻¹.1 - 1 by rw [← d.inv_mul]; simp [mul_sub, sub_mul], le_max_iff] at this
  rw [norm_sub_rev] at h
  rcases this with t | t
  · nlinarith [norm_mul_le (d⁻¹.1 - 1) (1 - d.1), norm_nonneg (d⁻¹.1 - 1), norm_nonneg (1 - d.1)]
  · exact t.trans h

omit [IsUltrametricDist E] in
private theorem gi (d : Eˣ) (s : G) : s • d.1 * s • d⁻¹.1 = 1 := by rw [← smul_mul', d.mul_inv, smul_one]

omit [IsUltrametricDist E] in
private theorem gf {d : Eˣ} {s : G} (h : s • d.1 = d.1) : s • d⁻¹.1 = d⁻¹.1 := (Units.inv_eq_of_mul_eq_one_right (h ▸ gi d s)).symm

private def IsSmallCocycle (𝒩 : Set (Subgroup G)) (u : G → E) (δ : ℝ) : Prop := (∀ s t, u (s * t) = u s * s • u t) ∧ IsContinuousAtOne 𝒩 u ∧ ∀ s, ‖u s - 1‖ ≤ δ
variable {p : ℕ} [Fact p.Prime] {κ : G → ℤ_[p]} {χ k e H 𝒩} (h : TateSenConditions p (⊤ : Subring E) κ χ k e H 𝒩)

include h in
private theorem Cy_gz_of_norm_sub_one_le {u : G → E} {δ δ' : ℝ} (c : IsSmallCocycle 𝒩 u δ) (l : δ ≤ δ') (l' : δ' < 1) {d : Eˣ} (hd : ‖d.1 - 1‖ ≤ δ') : IsSmallCocycle 𝒩 (gz u d) δ' := by
  have sd : ∀ s : G, ‖s • d.1 - 1‖ ≤ δ' := fun s => by rw [← smul_one (M := G) s, ← smul_sub, h.iso]; exact hd
  refine ⟨fun s t => ?_, fun ε hε => ?_, fun s => n2 h.one l'.le (n2 h.one l'.le (n3 l' hd) ((c.2.2 s).trans l)) (sd s)⟩
  · simp only [gz, c.1, smul_mul', mul_smul, mul_assoc]
    rw [← mul_assoc (s • d.1), gi, one_mul]
  · obtain ⟨N, hN, a⟩ := c.2.1 ε hε
    obtain ⟨N', hN', b⟩ := h.con d.1 ε hε
    obtain ⟨K, hK, le⟩ := h.bas.2.2 N hN N' hN'
    refine ⟨K, hK, fun s hs => ?_⟩
    rw [show gz u d s - gz u d 1 = d⁻¹.1 * ((u s - u 1) * s • d.1 + u 1 * (s • d.1 - (1 : G) • d.1)) by simp only [gz]; noncomm_ring]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (n1 h.one ((n3 l' hd).trans l'.le))).trans ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)))
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (n1 h.one ((sd s).trans l'.le))).trans (a s (le hs).1))
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (n1 h.one ((c.2.2 1).trans (l.trans l'.le)))).trans (b s (le hs).2))

omit [IsUltrametricDist E] in
private theorem Dm_mul_of_Dm_gz_atEveryPrime [NormedAlgebra ℚ_[p] E] {u : G → E} {d d' : Eˣ} {θ Θ : E} (m : IsDecompletedCocycleAtEveryPrime p (fun (s : G) (x : E) => s • x) κ χ e (gz u d) d' θ Θ) : IsDecompletedCocycleAtEveryPrime p (fun (s : G) (x : E) => s • x) κ χ e u (d * d') θ Θ := by
  refine ⟨m.1, m.2.1, fun b hb => m.2.2.1 b fun s => ?_, fun s l a b => ?_⟩
  · have := congrArg (fun x => d⁻¹.1 * x * s • d.1) (hb s)
    simp only [gz, Units.val_mul, mul_inv_rev, smul_mul', mul_assoc, Units.inv_mul_cancel_left] at this ⊢
    rwa [show s • d⁻¹.1 * s • d.1 = 1 from gi d⁻¹ s, mul_one] at this
  · have := congrArg (d.1 * ·) (m.2.2.2 s l a b)
    simpa only [gz, Units.val_mul, smul_mul', mul_assoc, Units.mul_inv_cancel_left] using this

end

theorem tateSenCocycle_a_atEveryPrime : CocycleDescent₂ → Decompletion₂ → DecompletedCocycleOperatorsAtEveryPrime → TMAtEveryPrime := by
  intro ds dc tb p _ hp G E _ _ _ _ _ o iso _ κ χ k e H 𝒩 δ u h hδ c1 c2 c3
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (c3 1)
  have lt : ∀ j : ℕ, j < 12 → (p : ℝ) ^ j * δ < 1 := fun j hj => by
    have := pow_lt_pow_right₀ p1 hj
    have : (0 : ℝ) < p ^ j := by positivity
    by_contra n; nlinarith
  have q1 : (1 : ℝ) ≤ p ^ 2 := one_le_pow₀ p1.le
  have un : ∀ (x : E) (r : ℝ), ‖x - 1‖ ≤ r → r < 1 → ∃ d : Eˣ, d.1 = x := fun x r a b => ⟨Units.oneSub (1 - x) (by rw [norm_sub_rev]; exact a.trans_lt b), sub_sub_cancel _ _⟩
  obtain ⟨hn, ⟨t, t1, t2⟩, ⟨g, g1, g2⟩, dn⟩ := dn_holds₂ p G E ⊤ κ χ k e H 𝒩 h
  have fH : ∀ w : G → E, (∀ s t, w (s * t) = w s * s • w t) → (∀ s ∈ H, w s = 1) → ∀ s, w s ∈ fixedSubringOfSubgroup E H := fun w a b s => ⟨trivial, fun n m => by
    have := a s (s⁻¹ * n * s)
    rwa [b (s⁻¹ * n * s) (by simpa using hn.conj_mem n m s⁻¹), smul_one, mul_one, show s * (s⁻¹ * n * s) = n * s by group, a, b n m, one_mul] at this⟩
  have tH : ∀ (w : G → E) (d : Eˣ), (∀ s ∈ H, w s = 1) → (∀ s ∈ H, s • d.1 = d.1) → ∀ s ∈ H, gz w d s = 1 := fun w d a b s m => by rw [gz, a s m, b s m, mul_one, d.inv_mul]
  have fK : ∀ x ∈ fixedSubringOfSubgroup E H, t • x = x → x ∈ fixedSubringOfSubgroup E χ.ker := fun x hx tx => ⟨trivial, fun s m => eq_of_forall_dist_le fun ε hε => by
    obtain ⟨N, hN, b⟩ := h.con x ε hε
    obtain ⟨i, j, a, ha, n, m', rfl, j0, -⟩ := dn t g s t1 t2 g1 g2 N hN 1 one_pos
    have : (t ^ i * g ^ j * a) • x = x := by rw [j0 m, pow_zero, mul_one, mul_smul, hx.2 a ha]; exact (MulAction.stabilizer G x).pow_mem tx i
    rw [dist_eq_norm, mul_smul]; nth_rewrite 2 [← this]; rw [← smul_sub, iso]; simpa using b n m'⟩
  obtain ⟨x1, a1, b1⟩ := ds G E o iso H 𝒩 _ δ u h.bas h.con (fun N hN => (h.tr N hN).imp fun _ a => a.2) q1 (lt 2 (by omega)) c1 c2 c3
  obtain ⟨d1, rfl⟩ := un x1 _ a1 (lt 2 (by omega))
  have y1 := Cy_gz_of_norm_sub_one_le h ⟨c1, c2, c3⟩ (le_mul_of_one_le_left d0 q1) (lt 2 (by omega)) a1
  have z1 : ∀ s ∈ H, gz u d1 s = 1 := fun s m => by rw [gz, mul_assoc, b1 s m, d1.inv_mul]
  have e4 : (p : ℝ) ^ 2 * (p ^ 2 * δ) = p ^ 4 * δ := by ring
  have e6 : (p : ℝ) ^ 2 * (p ^ 4 * δ) = p ^ 6 * δ := by ring
  have l24 : (p : ℝ) ^ 2 * δ ≤ p ^ 4 * δ := e4 ▸ le_mul_of_one_le_left (by positivity) q1
  have l46 : (p : ℝ) ^ 4 * δ ≤ p ^ 6 * δ := e6 ▸ le_mul_of_one_le_left (by positivity) q1
  have D := fun r hr => dc G E o iso (fixedSubringOfSubgroup E H) t _ r (isClosed_fixedRing_of_isometry iso H) (smul_mem_fxr_of_normal H t) (h.s1 t t1 t2) q1 hr
  obtain ⟨x2, m2, v, -, a2, v1, b2⟩ := (D _ (by convert lt 6 (by omega) using 1; ring)).1 _ (fH _ y1.1 z1 t) (y1.2.2 t)
  rw [e4] at a2
  obtain ⟨d2, rfl⟩ := un x2 _ a2 (lt 4 (by omega))
  have y2 := Cy_gz_of_norm_sub_one_le h y1 l24 (lt 4 (by omega)) a2
  have z2 := tH _ d2 z1 m2.2
  generalize hw : gz (gz u d1) d2 = w at y2 z2
  have wt : t • w t = w t := by rw [← hw, gz, mul_assoc, b2, Units.inv_mul_cancel_left, v1]
  have wi : ∀ i : ℕ, w (t ^ i) ∈ fixedSubringOfSubgroup E χ.ker := fun i => by
    induction i with
    | zero => rw [pow_zero, z2 1 (one_mem _)]; exact one_mem _
    | succ i ih => rw [pow_succ', y2.1]; exact mul_mem (fK _ (fH _ y2.1 z2 t) wt) (smul_mem_fxr_of_normal _ t _ ih)
  have wk : ∀ s ∈ χ.ker, w s ∈ fixedSubringOfSubgroup E χ.ker := fun s m => (isClosed_fixedRing_of_isometry iso χ.ker).closure_subset (Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨N, hN, b⟩ := y2.2.1 (ε / 2) (by positivity)
    obtain ⟨i, j, a, ha, n, m', rfl, j0, -⟩ := dn t g s t1 t2 g1 g2 N hN 1 one_pos
    refine ⟨_, wi i, ?_⟩
    rw [dist_eq_norm, j0 m, pow_zero, mul_one, y2.1, y2.1, z2 a ha, smul_one, mul_one, ← mul_sub_one, ← smul_one (M := G) (t ^ i * a), ← smul_sub]
    refine ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (n1 o ((y2.2.2 _).trans (lt 4 (by omega)).le)))).trans_lt ?_
    rw [iso, ← z2 1 (one_mem _)]; exact (b n m').trans_lt (half_lt_self hε))
  have wa : ∀ s, w s ∈ fixedSubringOfSubgroup E χ.ker := fun s => fK _ (fH _ y2.1 z2 s) ((D _ (by convert lt 8 (by omega) using 1; ring)).2 _ (fH _ y2.1 z2 t) _ (smul_mem_fxr_of_normal H s _ (fH _ y2.1 z2 (s⁻¹ * t * s))) _
    (fH _ y2.1 z2 s) (y2.2.2 t) (by rw [← smul_one (M := G) s, ← smul_sub, iso]; exact y2.2.2 _) wt ((smul_mem_fxr_of_normal _ s _ (wk _ (by simp [t2]))).2 t t2)
    (by rw [← y2.1, ← y2.1]; congr 1; group))
  obtain ⟨x3, m3, v', -, a3, v2, b3⟩ := (dc G E o iso (fixedSubringOfSubgroup E χ.ker) g _ _ (isClosed_fixedRing_of_isometry iso _) (smul_mem_fxr_of_normal _ g) (h.s2 g g1 g2) q1 (by convert lt 8 (by omega) using 1; ring)).1 _ (wa g) (y2.2.2 g)
  rw [e6] at a3
  obtain ⟨d3, rfl⟩ := un x3 _ a3 (lt 6 (by omega))
  have y3 := Cy_gz_of_norm_sub_one_le h y2 l46 (lt 6 (by omega)) a3
  obtain ⟨θ, Θ, r1, r2, r3⟩ := tb p hp G E o iso κ χ k e H 𝒩 _ _ g h (by convert hδ using 1; ring) y3.1 y3.2.1 y3.2.2 (tH _ d3 z2 fun s m => m3.2 s ((h.ker s).1 m).2)
    (fun s => (mul_mem (mul_mem (⟨trivial, fun n m => gf (m3.2 n m)⟩ : d3⁻¹.1 ∈ fixedSubringOfSubgroup E χ.ker) (wa s)) (smul_mem_fxr_of_normal _ s _ m3)).2) g1 g2 (by rw [gz, mul_assoc, b3, Units.inv_mul_cancel_left, v2])
  subst hw
  refine ⟨_, θ, Θ, Dm_mul_of_Dm_gz_atEveryPrime (Dm_mul_of_Dm_gz_atEveryPrime (Dm_mul_of_Dm_gz_atEveryPrime r1)), ?_, by rwa [pow_add, mul_assoc], by rwa [pow_add, mul_assoc]⟩
  rw [mul_one]
  exact n2 o (lt 6 (by omega)).le (a1.trans (l24.trans l46)) (n2 o (lt 6 (by omega)).le (a2.trans l46) a3)

end ProPGrothendieck.SenTheoryCharts
