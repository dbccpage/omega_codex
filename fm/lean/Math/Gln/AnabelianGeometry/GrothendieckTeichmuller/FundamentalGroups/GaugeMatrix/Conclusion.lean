import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part16
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part07

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem lat_small {n : ℤ} (hn : 1 ≤ n) {v : V} (h : Lat n v) (hv : ‖v‖ < 1) : v = 0 := by
  funext k
  obtain ⟨m, e⟩ := h k
  have h1 : |v k| < 1 := lt_of_le_of_lt (norm_le_pi_norm v k) hv
  rw [e] at h1
  have h2 : |n * m| < 1 := by exact_mod_cast h1
  rw [e, Int.abs_lt_one_iff.1 h2]; simp

private theorem lat_zero (n : ℤ) : Lat n 0 := fun _ => ⟨0, by simp⟩

private theorem admissible_smul_of_norm_le {K : Type} {A : K → V} (h : IsAdmissibleTuple A) {r : ℝ} (hr : r ≠ 0)
    (hn : ∀ i, ‖(r • A) i‖ ≤ 1 / 4) : IsAdmissibleTuple (r • A) := by
  refine ⟨fun i c => h.1 i ?_, fun i j n => ⟨fun c => (h.2 i j n).1 ?_, fun c => (h.2 i j n).2 ?_⟩⟩
  · have := lat_small le_rfl c (by linarith [hn i])
    rw [Pi.smul_apply, smul_eq_zero_iff_right hr] at this
    rw [this]; exact lat_zero _
  · have := lat_small (by norm_num) c (by linarith [hn i, hn j, norm_sub_le ((r • A) i) ((r • A) j)])
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_eq_zero_iff_right hr] at this
    rw [this]; exact lat_zero _
  · have := lat_small (by norm_num) c (by linarith [hn i, hn j, norm_add_le ((r • A) i) ((r • A) j)])
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_add, smul_eq_zero_iff_right hr] at this
    rw [this]; exact lat_zero _

private theorem admissible_add_even {K : Type} {A C : K → V} (h : IsAdmissibleTuple A) (a : K → ℤ)
    (hC : ∀ i k, C i k = A i k + 2 * a i) : IsAdmissibleTuple C := by
  refine ⟨fun i c => h.1 i fun k => ?_, fun i j n => ⟨fun c => (h.2 i j n).1 fun k => ?_,
    fun c => (h.2 i j n).2 fun k => ?_⟩⟩
  · obtain ⟨m, e⟩ := c k
    refine ⟨m - 2 * a i, ?_⟩
    rw [hC] at e; push_cast at e ⊢; linarith
  · obtain ⟨m, e⟩ := c k
    refine ⟨m - a i + a j, ?_⟩
    simp only [Pi.sub_apply, hC] at e ⊢; push_cast at e ⊢; linarith
  · obtain ⟨m, e⟩ := c k
    refine ⟨m - a i - a j, ?_⟩
    simp only [Pi.add_apply, hC] at e ⊢; push_cast at e ⊢; linarith

private theorem norm_zz_lt_one_of_norm_le_quarter {v : V} (h : ‖v‖ ≤ 1 / 4) : ‖zz Complex.I v‖ < 1 := by
  have h0 := norm_le_pi_norm v 0
  have h1 := norm_le_pi_norm v 1
  have := norm_add_le (Complex.I * (v 0 : ℂ)) (v 1 : ℂ)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real] at this
  unfold zz; linarith

private theorem geo (K : Type) [Finite K] (L : ℕ) (x : X K) (hL : Odd L) (hI : x.1.1 = I) (a : K → ℤ)
    (ha : ∀ i, x.1.2 i = dg (2 * a i / L)) :
    ∃ (z x1 x' : X K) (σ : Path x' x), z.1.1 = I ∧ (∀ i, ‖z.1.2 i‖ ≤ 1 / 4) ∧ HasFreeRayToOrigin z ∧
      IsDeckRelated z x1 1 1 (fun i _ => a i) ∧ Sc L x1 x' ∧
      (∀ i, (L : ℝ) • x.1.2 i = (2 : ℝ) • rv (fun _ => a i)) ∧
      ∀ r, (σ r).1.1 = z.1.1 ∧ (σ r).1.2 = x.1.2 + ((1 - (r : ℝ)) / L) • z.1.2 := by
  have h0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  have := Fintype.ofFinite K
  have hN : 0 ≤ ‖x.1.2‖ := norm_nonneg _
  set ε : ℝ := 1 / (4 * (‖x.1.2‖ + 1)) with hε
  have hp : 0 < ε := by positivity
  have hn : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ i, ‖((r * ε) • x.1.2) i‖ ≤ 1 / 4 := fun r hr i => by
    have h1 : ε * (‖x.1.2‖ + 1) = 1 / 4 := by rw [hε]; field_simp
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (mul_pos hr.1 hp).le, mul_assoc]
    have h2 : ε * ‖x.1.2 i‖ ≤ ε * (‖x.1.2‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_le_pi_norm x.1.2 i]) hp.le
    have h3 : 0 ≤ ε * ‖x.1.2 i‖ := by positivity
    nlinarith [hr.1, hr.2]
  have hS : ∀ r ∈ Set.Ioc (0 : ℝ) 1, IsAdmissibleTuple (r • ε • x.1.2) := fun r hr => by
    rw [smul_smul]; exact admissible_smul_of_norm_le x.2 (mul_pos hr.1 hp).ne' (hn r hr)
  have hx : ∀ i k, (L : ℝ) * x.1.2 i k = 2 * a i := fun i k => by
    rw [ha]; fin_cases k <;> simp [dg] <;> field_simp
  have hO : ∀ r ∈ Set.Ioc (0 : ℝ) 1, IsAdmissibleTuple ((L : ℝ) • (x.1.2 + (r / L) • ε • x.1.2)) := fun r hr =>
    admissible_add_even (hS r hr) a fun i k => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← hx i k]; field_simp; ring
  have hσ : ∀ r : unitInterval, IsAdmissibleTuple (x.1.2 + ((1 - (r : ℝ)) / L) • ε • x.1.2) := fun r => by
    rcases r.2.2.eq_or_lt with h | h
    · rw [h]; simpa using x.2
    · exact Ok_of_natCast_smul L (hO _ ⟨by linarith, by linarith [r.2.1]⟩)
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  refine ⟨⟨(I, ε • x.1.2), by simpa using hS 1 h1⟩, ⟨(I, _), hO 1 h1⟩, ⟨(I, _), Ok_of_natCast_smul L (hO 1 h1)⟩,
    ⟨⟨fun r => ⟨(I, _), hσ r⟩, by fun_prop⟩, ?_, ?_⟩, rfl, by simpa using hn 1 h1, hS,
    ⟨fun i j => by simp, by simp, fun i => ?_⟩, ⟨hL, rfl, rfl⟩, fun i => ?_, fun r => ⟨rfl, rfl⟩⟩
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (Prod.ext hI.symm (by simp))
  · funext k
    have : ∀ v, rm v 1 = v := fun v => by simp [rm]
    simp only [this, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast
    rw [← hx i k]; simp; field_simp; ring
  · funext k
    simpa [rv] using hx i k

theorem uniformizationStatementB_of_divisionGraph (l : BaseFacts) (t2 : T2) (t3 : T3) (t4 : T4) (rl1 : DivisionIsGraph) (rl2 : DivisionGraphFact) (rd : UniformizationMainFact) (d0 : D0)
    (d2 : D2) (b0 : B0) : UniformizationStatementB := by
  intro m B f K _ L x hL hI ha
  choose a ha using ha
  obtain ⟨z, x1, x', σ, zI, zn, zS, D, S, hx, hσ⟩ := geo K L x hL hI a ha
  have zn' : ∀ i, ‖z.1.2 i‖ ≤ 1 / 2 := fun i => by linarith [zn i]
  obtain ⟨⟨T, hT⟩, hD⟩ := rd f.toEl K z zI zn'
  obtain ⟨iT, hD⟩ := hD T hT
  obtain ⟨TD, -, Tj, -⟩ := (d2 f.toEl K z zI fun i => norm_zz_lt_one_of_norm_le_quarter (zn i)).2 T hT
  rw [hD] at TD
  obtain ⟨c0, E0, e0⟩ := t3 m B f K z T zI zn' hT
  obtain ⟨c1, E1, k1⟩ := rl2 m B f K L x1 x' c0 hL S.2.1 S.2.2 ((t2 m B f K z c0 E0).2.2 x1 a D)
  have E := (t2 m B f K x' c1 E1).1 x hI _ (cls_mem σ)
  refine ⟨_, E, fun K' _ j y c' hy hc o => ?_⟩
  obtain rfl : y = sx j x := Subtype.ext (Prod.ext hy.1 hy.2)
  refine ⟨(t2 m B f K x _ E).2.1 K' j c' hc o, ?_⟩
  have kc := (K0_of_Lib l f.toEl K).2.2.2.1 K' j
  have hs : f.toEl.w (cls (σ.map (sx j).continuous)) = profinitePathMap (fg (sb j)) (f.toEl.w (cls σ)) := by
    rw [← gmap_cls_eq_cls_map, El.w, El.w, ← profinitePathMap_comp, ← profinitePathMap_comp, kc]
  have J := t4 f.toEl K' L (sx j z) (sx j x) (sx j x1) (sx j x') (fun i _ => a (j i))
    (σ.map (sx j).continuous)
    (fun r hr => ⟨fun _ => (zS r hr).1 _, fun _ _ n => (zS r hr).2 _ _ (j.injective.ne n)⟩)
    ⟨D.1, D.2.1, fun i => D.2.2 (j i)⟩ ⟨hL, S.2.1, funext fun i => congrFun S.2.2 (j i)⟩
    (fun i => hx (j i)) (fun r => ⟨(hσ r).1, funext fun i => congrFun (hσ r).2 (j i)⟩)
  obtain ⟨-, r2, r3, r4⟩ := rl1 f.toEl K L x1 x' hL S.2.1 S.2.2
  have r4 := r4 K' j (sx j x1) (sx j x') ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have hD' := ((rd f.toEl K' (sx j z) zI fun i => zn' (j i)).2 _ (Tj K' j)).2
  rw [J, hs, ← r4, hD']
  rintro _ ⟨a', ⟨-, ha'⟩, b', ⟨⟨u, v⟩, huv, e⟩, rfl⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  simp only [Prod.map] at ha' ⊢
  have hu : u ∈ ProfiniteFundamentalGroup (f.Wm K z) := by
    rw [(f.cov.fib K z x1).2 ⟨_, _, _, D⟩]
    exact (r2.subset ⟨_, huv, rfl⟩).1
  have hv : v ∈ ProfiniteFundamentalGroup (f.Wm K x') := r3.subset ⟨_, huv, rfl⟩
  have hq : f.toEl.w (cls σ) ∈ P (f.Wm K x') (f.Wm K x) := P.map _ (cls_mem σ)
  obtain ⟨-, b2, b3⟩ := b0 m B f.sys _ _ c0 E0.2.1
  refine ⟨profinitePathMap (fg (sb j)) (tr B c0 c0 u), ⟨?_, ?_⟩, profinitePathMap (fg (sb j)) (tr B c1 c1 v),
    ⟨_, k1 _ huv, rfl⟩, ?_⟩
  · have := P.map (fg (sb j)) (mem_Pi.1 (tr_mem f.sys E0.2.1 hu))
    rw [show fg (sb j) (f.Wm K z) = f.Wm K' (sx j z) from DFunLike.congr_fun kc z] at this
    exact mem_Pi.2 this
  · have h1 := (b2 _ (sb j) (u * T * (T * u)⁻¹)
      (mul_mem (mul_mem hu TD.1) (inv_mem (mul_mem TD.1 hu)))).2
      (by rw [map_mul, map_inv, map_mul, map_mul, ha'.eq, mul_inv_cancel])
    have h2 : tr B c0 c0 (u * T * (T * u)⁻¹) =
        tr B c0 c0 u * tr B c0 c0 T * (tr B c0 c0 T * tr B c0 c0 u)⁻¹ := by
      simp only [tr, map_mul, map_inv]; group
    rw [h2, e0, map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one] at h1
    have h3 : T ∈ cl {lp T m} := by
      rw [(b3 _ T iT).2.2.1]
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl)
    refine closure_minimal (t := {g | Commute (profinitePathMap (fg (sb j)) (tr B c0 c0 u)) (profinitePathMap (fg (sb j)) g)})
      (fun g hg => ?_) (isClosed_eq (continuous_const.mul (profinitePathMap _).continuous)
        ((profinitePathMap _).continuous.mul continuous_const)) h3
    induction hg using Subgroup.closure_induction with
    | mem g hg => obtain rfl : g = lp T m := hg; exact h1
    | one => show Commute _ _; rw [map_one]; exact Commute.one_right _
    | mul _ _ _ _ p q => show Commute _ _; rw [map_mul]; exact Commute.mul_right p q
    | inv _ _ p => show Commute _ _; rw [map_inv]; exact Commute.inv_right p
  · have := o _ (mem_Pi.2 (P.mul (P.mul hq (mem_Pi.1 hv)) (P.inv hq)))
    rw [map_mul, map_mul, map_inv] at this
    rw [← this, tr_mv, map_mul, map_mul, map_inv]
    congr 4; group

end PadicSections.GrothendieckTeichmullerTheory.R
