import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

private def vc (w : ℂ) : V := ![w.im, w.re]

private theorem vc_cont : Continuous vc := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact Complex.continuous_im
  · exact Complex.continuous_re

private theorem vc_zero : vc 0 = 0 := by
  funext k; fin_cases k <;> simp [vc]

private theorem zz_I_smul_vc (r : ℝ) (w : ℂ) : zz Complex.I (r • vc w) = r * w := by
  apply Complex.ext <;> simp [zz, vc]

private theorem vc_rot (ε s : ℝ) :
    vc (((1 + Complex.I) * ε) * Complex.exp (2 * Real.pi * Complex.I * s)) = rot (2 * Real.pi * s) (dg ε) := by
  have : (2 * Real.pi * Complex.I * s : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this]
  generalize 2 * Real.pi * s = θ
  funext k
  fin_cases k <;>
    simp [vc, rot, dg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

private theorem np1 {v : V} (hv : ¬ Lat 1 v) : ¬ Pole v := by
  intro h
  refine hv fun k => ?_
  obtain ⟨m, hm⟩ := h k
  fin_cases k
  · refine ⟨2 * m, ?_⟩
    simp at hm ⊢; linarith
  · refine ⟨2 * m + 1, ?_⟩
    simp at hm ⊢; linarith

private theorem np2 {v : V} {k : Fin 3} (h : Lat 2 (v - ep k)) : Lat 1 v ∧ ¬ Pole v := by
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨n, hn⟩ := h 1
  have key : ∃ a b : ℤ, ep k 0 = a ∧ ep k 1 = b ∧ (a = 1 ∨ b = 0) := by
    fin_cases k
    · exact ⟨0, 0, by simp [ep], by simp [ep], .inr rfl⟩
    · exact ⟨1, 0, by simp [ep], by simp [ep], .inr rfl⟩
    · exact ⟨1, 1, by simp [ep], by simp [ep], .inl rfl⟩
  obtain ⟨a, b, ha, hb, hab⟩ := key
  simp only [Pi.sub_apply, ha, hb] at hm hn
  push_cast at hm hn
  constructor
  · intro c
    fin_cases c
    · refine ⟨2 * m + a, ?_⟩
      simp; linarith
    · refine ⟨2 * n + b, ?_⟩
      simp; linarith
  · intro hp
    obtain ⟨m', hm'⟩ := hp 0
    obtain ⟨n', hn'⟩ := hp 1
    simp at hm' hn'
    have h1 : 2 * m' - a = 2 * m := by
      have : (2 * m' - a : ℝ) = 2 * m := by linarith
      exact_mod_cast this
    have h2 : 2 * n' + 1 - b = 2 * n := by
      have : (2 * n' + 1 - b : ℝ) = 2 * n := by linarith
      exact_mod_cast this
    omega

private theorem np3 (k : Fin 3) : ¬ Pole (ep k) :=
  (np2 (k := k) (fun _ => ⟨0, by simp⟩)).2

private theorem tendsto_smul_vc_zero (r : ℝ) : Tendsto (fun w : ℂ => r • vc w) (𝓝[≠] 0) (𝓝 0) := by
  have : Continuous fun w : ℂ => r • vc w := vc_cont.const_smul r
  have h := this.tendsto 0
  rw [vc_zero, smul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

private theorem loc_t {f : V → ℂ} {v : V} {c : ℂ} {n : ℤ} (h : Loc f v c n) {r : ℝ} (hr : r ≠ 0) :
    ∃ l : ℂ, l ≠ 0 ∧ Tendsto (fun w : ℂ => (f (v + r • vc w) - c) / w ^ n) (𝓝[≠] 0) (𝓝 l) := by
  obtain ⟨u, R, hR, hc, hu, hf⟩ := h
  have hb := Metric.ball_mem_nhds (0 : V) hR
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  refine ⟨(r : ℂ) ^ n * u 0, mul_ne_zero (zpow_ne_zero _ hr') (hu 0 (Metric.mem_ball_self hR)), ?_⟩
  refine (((hc.continuousAt hb).tendsto.comp (tendsto_smul_vc_zero r)).const_mul _).congr' ?_
  filter_upwards [tendsto_smul_vc_zero r hb, self_mem_nhdsWithin] with w hw hw0
  have hw0' : w ≠ 0 := hw0
  have hne : r • vc w ≠ 0 := fun h0 => by
    have := zz_I_smul_vc r w
    rw [h0] at this
    exact mul_ne_zero hr' hw0' (by rw [← this]; simp [zz])
  have hz := zpow_ne_zero n hw0'
  rw [hf _ hw hne, zz_I_smul_vc, mul_zpow]
  simp only [Function.comp]
  field_simp
  ring

private theorem loc_c {f : V → ℂ} {v : V} {n : ℕ} (h : Loc f v (f v) (n + 1 : ℕ)) (r : ℝ) :
    Tendsto (fun w : ℂ => f (v + r • vc w)) (𝓝[≠] 0) (𝓝 (f v)) := by
  by_cases hr : r = 0
  · simp [hr]
  obtain ⟨l, -, hl⟩ := loc_t h hr
  have h0 : Tendsto (fun w : ℂ => w ^ (n + 1)) (𝓝[≠] 0) (𝓝 0) := by
    have := ((continuous_pow (n + 1)).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  have := (hl.mul h0).add_const (f v)
  rw [mul_zero, zero_add] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw0
  have hw0' : w ≠ 0 := hw0
  rw [zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hw0')]
  ring

private theorem pillowcase_collision_asymptotics (e : El) (K : Type) [Finite K] (c : K → V) (ρ : K → ℝ) (i : K) (k : Fin 3)
    (hc : Lat 2 (c i - ep k)) (hρ : ρ i ≠ 0) (ok : IsAdmissibleTuple (fun j : {j // j ≠ i} => c j)) :
    ModuliFrameLemmas.IsAsymptoticToMonomials (fun w => Sum.elim (fun k => e.W I (ep k)) fun j => e.W I (c j + ρ j • vc w))
      (cnt [({.inr i, .inl k} : Set (Fin 3 ⊕ K)), {.inr i, .inl k}] 1) := by
  obtain ⟨h1, h2⟩ := np2 hc
  have hW : e.W I (c i) = e.W I (ep k) := (e.pillowcaseCoordinate₂.eq_iff _ _ _ h2 (np3 k)).2 (.inl hc)
  obtain ⟨t, ht, -⟩ := e.cov.rep {j // j ≠ i} ⟨(I, fun j => c j), ok⟩
  let f : Fin 3 ⊕ K → Fin 3 ⊕ {j // j ≠ i} :=
    Sum.elim .inl fun j => if h : j = i then .inl k else .inr ⟨j, h⟩
  have lim : ∀ p, Tendsto (fun w => Sum.elim (fun k => e.W I (ep k))
      (fun j => e.W I (c j + ρ j • vc w)) p) (𝓝[≠] 0) (𝓝 (t.1 (f p))) := by
    rintro (p | j)
    · simp [ht, f]
    · by_cases h : j = i
      · subst h
        simpa [ht, f, ← hW] using loc_c (n := 1) (e.pillowcaseCoordinate₂.loc2 _ h1 h2) (ρ j)
      · simpa [ht, f, h] using loc_c (n := 0) (e.pillowcaseCoordinate₂.loc1 _ (ok.1 ⟨j, h⟩)) (ρ j)
  obtain ⟨l, hl, hl'⟩ := loc_t (e.pillowcaseCoordinate₂.loc2 _ h1 h2) hρ
  rw [hW] at hl'
  intro p q hpq
  by_cases hA : p ∈ ({.inr i, .inl k} : Set (Fin 3 ⊕ K)) ∧ q ∈ ({.inr i, .inl k} : Set (Fin 3 ⊕ K))
  · have h2 : cnt [({.inr i, .inl k} : Set (Fin 3 ⊕ K)), {.inr i, .inl k}] 1 p q = 2 := by
      simp only [cnt, List.map, if_pos hA]; simp
    rw [h2]
    obtain ⟨rfl | rfl, rfl | rfl⟩ := hA
    · exact absurd rfl hpq
    · exact ⟨l, hl, hl'⟩
    · refine ⟨-l, neg_ne_zero.2 hl, hl'.neg.congr fun w => ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr]; ring
    · exact absurd rfl hpq
  · have h2 : cnt [({.inr i, .inl k} : Set (Fin 3 ⊕ K)), {.inr i, .inl k}] 1 p q = 0 := by
      simp only [cnt, List.map, if_neg hA]; simp
    rw [h2]
    refine ⟨t.1 (f p) - t.1 (f q), sub_ne_zero.2 fun h => ?_, by simpa using (lim p).sub (lim q)⟩
    have h := t.2 h
    rcases p with p | p <;> rcases q with q | q
    · simp [f] at h hpq; exact hpq h
    · by_cases hq : q = i <;> simp [f, hq] at h hA; exact hA h
    · by_cases hp : p = i <;> simp [f, hp] at h hA; exact hA h.symm
    · by_cases hp : p = i <;> by_cases hq : q = i <;> simp [f, hp, hq] at h hA hpq
      exact hpq h

theorem meridianAtTwoTorsion_of_lib (l : BaseFacts) : MeridianAtTwoTorsion := by
  intro e K _ c ρ i k hc hρ ok
  obtain ⟨δ, hδ, H⟩ := l.p3.arc _ _ _ (pillowcase_collision_asymptotics e K c ρ i k hc hρ ok)
  set A : Set (Fin 3 ⊕ K) := {.inr i, .inl k} with hA
  have lam : Lam [A, A] := by
    intro B hB C hC
    simp at hB hC
    exact .inl (by rw [hB, hC])
  obtain ⟨o, ho⟩ := ((l.p3.ord (Fin 3 ⊕ K)).1 _ lam).1
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖(1 + Complex.I) * ε‖ < δ := by
    have : Continuous fun ε : ℝ => ‖(1 + Complex.I) * ε‖ := by fun_prop
    exact ((this.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using hδ)
  filter_upwards [ev, self_mem_nhdsWithin] with ε h1 h0 γ hγ
  have h0' : (1 + Complex.I) * ε ≠ 0 := mul_ne_zero
    (fun h => by simpa using congrArg Complex.re h) (by exact_mod_cast (ne_of_gt h0))
  choose t ht ht' using e.cov.rep K
  have hv : ∀ s, (t (γ s)).1 = Sum.elim (fun k => e.W I (ep k)) fun j => e.W I ((γ s).1.2 j) :=
    fun s => by rw [ht]; simp only [(hγ s).1]
  have tc : Continuous fun s => t (γ s) := by
    refine continuous_induced_rng.2 (continuous_pi fun p => ?_)
    simp only [Function.comp, hv]
    rcases p with p | j
    · exact continuous_const
    · have : Continuous fun s => ((I, (γ s).1.2 j) : ℍ × V) := by fun_prop
      exact e.pillowcaseCoordinate₂.cont.comp_continuous this fun s => np1 ((γ s).2.1 j)
  have h01 : γ 1 = γ 0 := by
    refine Subtype.ext (Prod.ext (by rw [(hγ 1).1, (hγ 0).1]) (funext fun j => ?_))
    rw [(hγ 1).2, (hγ 0).2]
    simp [rot]
  let p : Path (t (γ 0)) (t (γ 0)) := ⟨⟨_, tc⟩, rfl, congrArg t h01⟩
  obtain ⟨g, hg, hm⟩ := (H _ _ p h0' h1 fun s => by
    change (t (γ s)).1 = _
    rw [hv, vc_rot]
    simp only [(hγ s).2]).1 o [A, A] 0 lam ho (by simp)
  refine ⟨g A, ?_, ?_⟩
  · rw [ht']
    exact ((((l.p3.fr _ o _).2.2 g hg.1).1) A (ho A (by simp))).2
  · have : multiTwist [A, A] g = g A ^ 2 := by simp [multiTwist, sq]
    rw [← this, ← hm, El.w, curveClass₂, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun s => ht' _

end PadicSections.GrothendieckTeichmullerTheory.R
