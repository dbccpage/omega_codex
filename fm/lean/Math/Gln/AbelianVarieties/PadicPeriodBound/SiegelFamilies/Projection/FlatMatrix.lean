import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.TaylorShifts.CongruentMaps

open Filter Topology Finset
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.I
open Amb N
variable {q n g r : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] {Y : Amb q n g κ}

section
variable {A : Type} [NormedCommRing A]
def HomogeneousDegreeSum (m : ℕ) (u : (Fin r → ℕ) → A) : A := ∑ a ∈ piAntidiag univ m, u a
theorem degreeSum_zero (u : (Fin r → ℕ) → A) : HomogeneousDegreeSum 0 u = u 0 := by simp [HomogeneousDegreeSum]
theorem homogeneousDegreeSum_succ {u : (Fin r → ℕ) → A} {v : Fin r → (Fin r → ℕ) → A} (h : ∀ s a, u (a + Pi.single s 1) * (a s + 1) = v s a) (m : ℕ) :
    HomogeneousDegreeSum (m + 1) u * (m + 1 : ℕ) = ∑ s, HomogeneousDegreeSum m (v s) := by
  have e : ∀ a ∈ piAntidiag univ (m + 1), u a * (m + 1 : ℕ) = ∑ s, u a * a s := fun a ha => by
    rw [← (mem_piAntidiag.1 ha).1, Nat.cast_sum, mul_sum]
  rw [HomogeneousDegreeSum, sum_mul, sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun s _ => (sum_of_injOn (· + Pi.single s 1) (add_left_injective _).injOn (fun a ha => ?_) (fun a ha n => ?_) fun a _ => ?_).symm
  · simpa [sum_succ, sum_add_distrib] using ha
  · by_cases z : a s = 0
    · simp [z]
    · obtain ⟨a, rfl⟩ := split z
      exact (n ⟨a, by simpa [sum_add_distrib] using ha, rfl⟩).elim
  · simp [← h]
theorem hasSum_homogeneousDegreeSum [CompleteSpace A] {u : (Fin r → ℕ) → A} {y} (h : HasSum u y) : HasSum (fun m => HomogeneousDegreeSum m u) y := by
  convert h.tsum_fiberwise fun a => ∑ s, a s with m
  rw [HomogeneousDegreeSum, ← Finset.tsum_subtype']
  exact tsum_congr_set_coe _ (by ext; simp)
end

omit [Fintype κ] in
theorem dividedPower_term_succ {M : Type} {d : Fin r → M → M} (hd : ∀ s t x, d s (d t x) = d t (d s x)) (t : Fin r → Y.A) (W : M → Y.A) (x s a) :
    Y.dp t (a + Pi.single s 1) * W (mon d (a + Pi.single s 1) x) * (a s + 1) = t s * (Y.dp t a * W (mon d a (d s x))) := by
  rw [mul_right_comm, dp_succ, mon_succ hd, mul_assoc]

variable (h : Y.Ok)
include h
theorem liftedDerivation_mem_extendedChartRing {i x} (hx : x ∈ Y.X.G {i}) (ν) : Y.X.D ν x ∈ Y.X.G {i} := by
  have tw := tw_der _ fun x => (h.bd x).2 ν
  refine tw.cl (Y.X.G {i}).toAddSubgroup (clG h _) (h.gen _).2 (fun x a y b => ⟨(Y.X.G _).mul_mem a b, (Y.X.G _).mul_mem a b⟩) ?_ hx
  rintro x (hx | ⟨i, rfl, j, rfl⟩)
  · refine tw.cl (Y.X.G {i}).toAddSubgroup (clG h _) (h.gen _).1
      (fun x a y b => ⟨(Y.X.G _).mul_mem (chart_subring_le_extended_chart_subring h _ a) b, (Y.X.G _).mul_mem (chart_subring_le_extended_chart_subring h _ a) b⟩) ?_ hx
    rintro x (hx | ⟨i, rfl, j, rfl⟩)
    · exact chart_subring_le_extended_chart_subring h _ (base_subring_le_chart_subring h _ ((h.rules.1.base.2 ν).1 x hx))
    · exact (add_mem_cancel_right (sum_mem fun k _ => sum_mem fun l _ => mul_mem (mul_mem (chart_subring_le_extended_chart_subring h _ (base_subring_le_chart_subring h _ ((h.rules.1.base.2 ν).2.1 _ _))) (pG h (Set.mem_singleton i) l))
        (chart_subring_le_extended_chart_subring h _ (h.rules.1.du i j k).2.2))).1 (chart_subring_le_extended_chart_subring h _ ((h.rules.1.hor ν i).2 j))
  · exact (h.rules.1.hor ν i).1 j
theorem d_L {l} (hl : l ∈ Y.X.L) (s x) : Y.X.d s (l * x) = l * Y.X.d s x := by
  rw [Derivation.leibniz, h.rules.1.base.1 s l hl, smul_zero, add_zero, smul_eq_mul]
theorem mon_L {l} (hl : l ∈ Y.X.L) (a x) : monH Y.X.d a (l * x) = l * monH Y.X.d a x :=
  (mon_map (l * ·) (fun s x => (d_L h hl s x).symm) a x).symm
theorem derivation_liftedDerivation_commutator (ν s x) : Y.X.d s (Y.X.D ν x) = Y.X.D ν (Y.X.d s x) + ∑ t, Y.X.c ν t s * Y.X.d t x := by rw [h.rules.1.com.2.2, sub_add_cancel]
theorem coef (F : Hm Y Y) {c c' : Fin (g + g) → Y.A} (H : ∀ x, ∑ s, F (Y.X.d s x) * c s = ∑ s, F (Y.X.d s x) * c' s) (s) : c s = c' s := by
  obtain ⟨i⟩ := h.rules.1.coc.1
  exact sub_eq_zero.1 (coef_mem h F i (c - c') ⊥ (by simp) (fun x _ => by simp [mul_sub, H]) s)

theorem glob {m : Y.A} (hm : ∀ i, m ∈ Y.X.G {i}) (hd : ∀ s, Y.X.d s m ∈ Y.X.L) (s) : Y.X.d s m = 0 := by
  have b : ∀ i, m + ∑ k, Y.X.d (wi k) m * Y.X.ph i k ∈ Y.X.B {i} := fun i =>
    (h.sat.2 _ (Set.singleton_nonempty i)).2.2 _ (add_mem (hm i) (sum_mem fun k _ => mul_mem (dG h (hm i) _) (pG h (Set.mem_singleton i) k))) fun l => by
      simp only [map_add, map_sum, d_L h (hd _), (h.rules.1.dph i l _).1]; simp
  have z := h.rules.2.2.2.2.1 (fun k => ⟨_, hd (wi k)⟩) m b
  refine h.rules.1.base.1 s m (h.rules.2.2.1 m fun i => ?_)
  simpa only [show ∀ k, Y.X.d (wi k) m = 0 from fun k => congrArg Subtype.val (congrFun z k), zero_mul, sum_const_zero, add_zero] using b i

theorem degreeSum_succ_taylorTerm (F : Hm Y Y) (t m x) : HomogeneousDegreeSum (m + 1) (tm Y.X.d F t x) * (m + 1 : ℕ) = ∑ s, t s * HomogeneousDegreeSum m (tm Y.X.d F t (Y.X.d s x)) := by
  rw [homogeneousDegreeSum_succ (taylorTerm_succ F t h.rules.1.com.1 x)]; simp only [HomogeneousDegreeSum, mul_sum]

theorem sh_D {F F' : Hm Y Y} {t} (a : Sh F F' t) (hF : ∀ x, ‖F x‖ ≤ ‖x‖) (ν x) :
    HasSum (fun b => Y.dp t b * F (Y.X.D ν (mon (fun s => Y.X.d s) b x)))
      (F' (Y.X.D ν x) - ∑ u, F' (Y.X.d u x) * ∑ s, F (Y.X.c ν u s) * t s) := by
  have hd := h.rules.1.com.1
  obtain ⟨y, hy⟩ : Summable fun b => Y.dp t b * F (Y.X.D ν (mon (fun s => Y.X.d s) b x)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun b => nE0 x b ▸ nmul (norm_dividedPower_le h a.1 b) ((hF _).trans ((h.bd _).2 ν)))
      (tendsto_zero_iff_norm_tendsto_zero.1 (E0_sum h x).tendsto_cofinite_zero))
  let e := fun x b => tm Y.X.d F t (Y.X.D ν x) b - Y.dp t b * F (Y.X.D ν (mon (fun s => Y.X.d s) b x))
  let P := fun m x => ∑ u, HomogeneousDegreeSum m (tm Y.X.d F t (Y.X.d u x)) * ∑ s, F (Y.X.c ν u s) * t s
  have rc : ∀ m x, HomogeneousDegreeSum (m + 1) (e x) * (m + 1 : ℕ) = ∑ s, t s * HomogeneousDegreeSum m (e (Y.X.d s x)) + P m x := fun m x => by
    rw [homogeneousDegreeSum_succ (v := fun s b => t s * e (Y.X.d s x) b + (∑ u, tm Y.X.d F t (Y.X.d u x) b * F (Y.X.c ν u s)) * t s)]
    · simp only [HomogeneousDegreeSum, sum_add_distrib, ← mul_sum, P, add_right_inj, ← sum_mul, sum_comm (t := (univ : Finset (Fin (g + g)))) (s := piAntidiag _ _)]
      simp only [mul_sum _ _ (∑ _ ∈ piAntidiag _ _, _), sum_mul _ _ (t _), mul_assoc]
      exact sum_comm
    · intro s b
      have : tm Y.X.d F t (∑ u, Y.X.c ν u s * Y.X.d u x) b = ∑ u, tm Y.X.d F t (Y.X.d u x) b * F (Y.X.c ν u s) := by
        show _ * F (monH _ _ _) = _
        simp only [map_sum, mon_L h ((h.rules.1.base.2 ν).2.1 _ _), map_mul, mul_sum]
        exact sum_congr rfl fun u _ => by rw [mul_comm (F _), ← mul_assoc]; rfl
      rw [sub_mul, taylorTerm_succ F t hd, dividedPower_term_succ hd t fun y => F (Y.X.D ν y), derivation_liftedDerivation_commutator h, taylorTerm_add, this]
      simp only [e]; ring
  have e0 : ∀ x, HomogeneousDegreeSum 0 (e x) = 0 := fun x => by simp only [degreeSum_zero, e, tm, mon_zero, sub_self]
  have k : ∀ m x, HomogeneousDegreeSum (m + 1) (e x) = P m x := fun m => by
    induction m with
    | zero => simpa [e0] using rc 0
    | succ m ih =>
      intro x
      have : ∑ s, t s * P m (Y.X.d s x) = P (m + 1) x * (m + 1 : ℕ) := by
        simp only [P, sum_mul _ _ ((m + 1 : ℕ) : Y.A), mul_right_comm _ _ ((m + 1 : ℕ) : Y.A), degreeSum_succ_taylorTerm h, mul_sum _ _ (t _), sum_mul _ _ (∑ _, _)]
        exact sum_comm.trans (sum_congr rfl fun u _ => sum_congr rfl fun s _ => by rw [hd, mul_assoc])
      refine sub_eq_zero.1 (eq_zero_of_mul_natCast_eq_zero (K := ℚ_[q]) (Nat.succ_ne_zero (m + 1)) ?_)
      rw [sub_mul, rc, sum_congr rfl fun s _ => by rw [ih], this]; push_cast; ring
  have h1 := (hasSum_nat_add_iff' 1).2 (hasSum_homogeneousDegreeSum (u := e x) ((a.2 (Y.X.D ν x)).sub hy))
  simp only [sum_range_one, e0, sub_zero, k] at h1
  rw [← h1.unique (hasSum_sum fun u _ => (hasSum_homogeneousDegreeSum (a.2 (Y.X.d u x))).mul_right _), sub_sub_cancel]
  exact hy

end MumfordTateTateForms.LG.LevelRing.I

namespace MumfordTateTateForms.LG.LevelRing
open Amb N I Matrix
theorem horRow_of : HorRow := by
  intro q n n' g _ κ _ Y Y' h _ F T i ν ⟨hS, w, hT, hW⟩ hy
  have hb := h.rules.1.base
  have hd := h.rules.1.com.1
  have pL : ∀ μ, Y.X.D ν (F i (Y.X.y μ)) ∈ Y.X.L := fun μ => (hb.2 ν).1 _ ((hS i).1.2 _ (hb.2 μ).2.2.1)
  generalize hp : (fun μ => Y.X.D ν (F i (Y.X.y μ))) = p
  simp only [congrFun hp] at hy pL ⊢
  have FL : ∀ a, ∀ x ∈ Y.X.L, F a x = F i x := fun a => ((hS a).2.2 i).1
  let C : Mx g Y.A := ∑ μ, p μ • (Y.X.c μ).map (F i)
  have Ce : ∀ a u s, C u s = ∑ μ, p μ * F a (Y.X.c μ u s) := fun a u s => by simp [C, Matrix.sum_apply, FL a _ ((hb.2 _).2.1 _ _)]
  have CL : ∀ u s, C u s ∈ Y.X.L := fun u s => Ce i u s ▸ sum_mem fun μ _ => mul_mem (pL μ) ((hS i).1.2 _ ((hb.2 _).2.1 _ _))
  have : ∀ a, ∃ k : Fin (g + g) → Y.A, ∀ x, Y.X.D ν (F a x) - ∑ μ, p μ * F a (Y.X.D μ x) = ∑ s, F a (Y.X.d s x) * k s := fun a =>
    der_span h h (hS a).1.1 (η := .mk' (fun x => Y.X.D ν (F a x) - ∑ μ, p μ * F a (Y.X.D μ x)) fun x y => by
        simp only [map_add, mul_add, sum_add_distrib]; ring)
      (fun x => nonarchimedean_norm_sub_le (((h.bd _).2 ν).trans ((hS a).1.1 x)) (nonarchimedean_norm_sum_le₂ (norm_nonneg _) fun μ _ =>
        nml (h.sat.1.2.1 _ (pL μ)) (((hS a).1.1 _).trans ((h.bd _).2 μ))))
      (fun x y => by
        simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, smul_eq_mul, map_add, mul_add, sum_add_distrib, mul_left_comm (p _), ← mul_sum]; ring)
      fun x hx => by
        simp only [AddMonoidHom.mk'_apply, FL a x hx, FL a _ ((hb.2 _).1 x hx), hy x hx, sub_self]
  choose k hk using this
  have LG : ∀ a x, x ∈ Y.X.L → x ∈ Y.X.G {a} := fun a x hx => chart_subring_le_extended_chart_subring h _ (base_subring_le_chart_subring h _ hx)
  let m := fun a s => k a s - Y.X.D ν (w a s) + ∑ u, C s u * w a u
  have mG : ∀ a s, m a s ∈ Y.X.G {a} := fun a s => add_mem (sub_mem (coef_mem h (F a) a (k a) (Y.X.G {a}).toAddSubgroup
    (fun x hx y hy => (Y.X.G {a}).mul_mem ((hS a).2.1 x (chart_subring_le_extended_chart_subring h _ hx)) hy) (fun x hx => hk a x ▸ (Y.X.G {a}).sub_mem (liftedDerivation_mem_extendedChartRing h ((hS a).2.1 x hx) ν)
      (sum_mem fun μ _ => mul_mem (LG a _ (pL μ)) ((hS a).2.1 _ (liftedDerivation_mem_extendedChartRing h hx μ)))) s) (liftedDerivation_mem_extendedChartRing h ((hW a).1 s) ν))
    (sum_mem fun u _ => mul_mem (LG a _ (CL _ _)) ((hW a).1 u))
  have mE : ∀ a s, m a s = m i s := fun a s => by
    have sh := (hW i).2.2 a
    have := coef h (F a) (c := k a) (c' := fun s => k i s + Y.X.D ν ((w a - w i) s) - ∑ u, C s u * (w a - w i) u) (fun x => by
      have h2 := (hasSum_sum fun μ (_ : μ ∈ univ) => (sh_D h sh (hS i).1.1 μ x).mul_left (p μ)).add
        (hasSum_sum fun s (_ : s ∈ univ) => (sh.2 (Y.X.d s x)).mul_right (k i s))
      have h3 := (hs_der hd sh.2 (Y.X.D ν) (fun x => (h.bd x).2 ν) x).unique ((congrArg (HasSum · _) (funext fun c => by
        rw [sub_eq_iff_eq_add'.1 (hk i _), mul_add, mul_sum, mul_sum]
        refine congrArg₂ _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _) (sum_congr rfl fun s _ => ?_)
        rw [mul_assoc, mon_map (d' := fun s => Y.X.d s) (Y.X.d s) (fun u x => hd s u x)])).mp h2)
      have h4 : ∑ μ, p μ * ∑ u, F a (Y.X.d u x) * ∑ s, F i (Y.X.c μ u s) * (w a - w i) s = ∑ u, F a (Y.X.d u x) * ∑ s, C u s * (w a - w i) s := by
        simp only [Ce i, mul_sum, sum_mul]
        exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring))
      simp only [mul_sub _ _ (∑ _, _), sum_sub_distrib, h4, mul_add, sum_add_distrib] at h3 ⊢
      linear_combination h3 - hk a x) s
    simp only [m, this, Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib]; ring
  have J := (hW i).2.1
  have dm : ∀ s t, Y.X.d t (m i s) = (T.map (Y.X.D ν) + T * Y.X.c ν - C * T) s t := fun s t => by
    generalize hM : T + dM (w i) = M at J
    have := coef h (F i) (c := fun s => Y.X.d t (k i s)) (c' := fun s => Y.X.D ν (M s t) + ∑ u, M s u * Y.X.c ν u t - ∑ u, C s u * M u t) (fun x => by
      have h1 := congrArg (Y.X.d t) (hk i x)
      have h2 := sum_congr rfl fun s (_ : s ∈ univ) => congrArg (· * M s t) (hk i (Y.X.d s x))
      simp only [map_sub, map_sum, d_L h (pL _), derivation_liftedDerivation_commutator h, J _ _, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, mul_add, sum_add_distrib] at h1
      simp only [sub_mul, sum_sub_distrib] at h2
      have a1 : ∑ u, Y.X.c ν u t * ∑ s, F i (Y.X.d s x) * M s u = ∑ s, F i (Y.X.d s x) * ∑ u, M s u * Y.X.c ν u t := by
        simp only [mul_sum]; exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
      have a2 : ∑ μ, p μ * ∑ s, F i (Y.X.D μ (Y.X.d s x)) * M s t = ∑ s, (∑ μ, p μ * F i (Y.X.D μ (Y.X.d s x))) * M s t := by
        simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
      have a3 : ∑ μ, p μ * ∑ s, (∑ u, F i (Y.X.c μ u s) * F i (Y.X.d u x)) * M s t = ∑ u, F i (Y.X.d u x) * ∑ s, C u s * M s t := by
        simp only [Ce i, mul_sum, sum_mul]
        exact (sum_congr rfl fun _ _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans
          (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)))
      have a4 : ∑ u, k i u * ∑ s, F i (Y.X.d s (Y.X.d u x)) * M s t = ∑ s, (∑ u, F i (Y.X.d u (Y.X.d s x)) * k i u) * M s t := by
        simp only [mul_sum, sum_mul]; exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hd]; ring)
      have a5 : ∑ s, M s t * Y.X.D ν (F i (Y.X.d s x)) = ∑ s, Y.X.D ν (F i (Y.X.d s x)) * M s t := sum_congr rfl fun _ _ => mul_comm _ _
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
      linear_combination h2 - h1 + a1 - a2 - a3 - a4 + a5) s
    subst hM
    simp only [m, map_add, map_sub, map_sum, d_L h (CL _ _), derivation_liftedDerivation_commutator h, this, Matrix.add_apply, Matrix.sub_apply, mul_apply, map_apply, dM, of_apply, add_mul, mul_add,
      sum_add_distrib, mul_comm (Y.X.c ν _ _)]
    ring
  simp only [← smul_mul_assoc, ← sum_mul]
  refine sub_eq_zero.1 (Matrix.ext fun s t => (dm s t).symm.trans (glob h (fun a => mE a s ▸ mG a s) (fun t => ?_) t))
  rw [dm, Matrix.sub_apply, Matrix.add_apply, mul_apply, mul_apply]
  exact sub_mem (add_mem ((hb.2 ν).1 _ (hT _ _)) (sum_mem fun u _ => mul_mem (hT _ _) ((hb.2 ν).2.1 _ _))) (sum_mem fun u _ => mul_mem (CL _ _) (hT _ _))

end MumfordTateTateForms.LG.LevelRing
