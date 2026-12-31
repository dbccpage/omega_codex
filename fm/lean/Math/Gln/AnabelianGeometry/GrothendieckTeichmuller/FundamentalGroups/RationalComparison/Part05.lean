import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Deck
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem diagonalVector_apply (c : ℝ) (k : Fin 2) : dg c k = c := by fin_cases k <;> rfl
private theorem v0k (k : Fin 2) : v0 k = 2 / 3 := diagonalVector_apply _ k

private theorem rightMatrixMul_apply₂ (v : V) (g : SL(2, ℤ)) (k : Fin 2) : rm v g k = v 0 * g.1 0 k + v 1 * g.1 1 k := by
  simp [rm, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem ar (q : ℕ) (hq : q.Prime) (a d t : ℤ) (h3 : 3 < q) (ha : a ≠ 0) (hl : a.natAbs < q)
    (h : (2 / 3 + 2 * a / q : ℝ) * d = 2 * t) : (3 : ℤ) ∣ d ∧ (q : ℤ) ∣ d := by
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h1 : ((q : ℝ) + 3 * a) * d = 3 * q * t := by field_simp at h; linarith
  have h2 : ((q : ℤ) + 3 * a) * d = 3 * q * t := by exact_mod_cast h1
  have n3 : ¬ (3 : ℕ) ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h; omega
  constructor
  · have : (3 : ℤ) ∣ q * d := ⟨q * t - a * d, by linarith⟩
    rcases Int.prime_three.dvd_or_dvd this with h | h
    · exact absurd (by exact_mod_cast h) n3
    · exact h
  · have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
    have : (q : ℤ) ∣ 3 * (a * d) := ⟨3 * t - d, by linarith⟩
    rcases hp.dvd_or_dvd this with h | h
    · have := Int.le_of_dvd (by norm_num) h; omega
    · rcases hp.dvd_or_dvd h with h | h
      · have := Nat.le_of_dvd (Int.natAbs_pos.2 ha) (Int.natCast_dvd.1 h); omega
      · exact h

private theorem base (e : El) {K J : Type} [Finite K] [Finite J] (x : X K) (y : X J) (h : x.1.1 = y.1.1) :
    fg .inl (e.Wm K x) = fg .inl (e.Wm J y) := by
  obtain ⟨a, ha, ea⟩ := e.cov.rep K x
  obtain ⟨b, hb, eb⟩ := e.cov.rep J y
  rw [ea, eb, fg_mk, fg_mk]
  congr 1
  refine Subtype.ext (funext fun k => ?_)
  change a.1 (.inl k) = b.1 (.inl k)
  rw [ha, hb]
  simp only [Sum.elim_inl, h]

private theorem gr (e : El) {K : Type} [Finite K] (ρ : K ↪ ℚ) (φ : C(X Unit, X K)) (n q : ℕ) (hρ : Adm ρ) (hφ : IsRationalMultipleMap ρ φ)
    (n0 : 0 < n) (A : K → ℤ) (hA : ∀ i, ρ i * n = A i) (hq : q.Prime) (h3 : 3 < q) (hl : ∀ i, (A i).natAbs < q)
    (z z' : X Unit) (hw : z.1.2 () = dg (2 * n / q)) (hw' : z'.1.2 () = dg (2 * n / q))
    (hW : e.Wm _ z = e.Wm _ z') (hW' : e.Wm _ (φ z) = e.Wm _ (φ z')) : e.pr i1 φ '' ProfiniteFundamentalGroup z ⊆ e.pr i1 φ '' ProfiniteFundamentalGroup z' := by
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hAr : ∀ i, (ρ i : ℝ) * n = A i := fun i => by exact_mod_cast hA i
  obtain ⟨g, s, t, T, hd, hT⟩ : ∃ (g : SL(2, ℤ)) (s : Unit → ℤˣ) (t : Unit → Fin 2 → ℤ) (T : K → Fin 2 → ℤ), IsDeckRelated z z' g s t ∧
      ∀ j k, (2 / 3 : ℝ) * (1 - (s () : ℤ) * (g.1 0 k + g.1 1 k)) + ρ j * (2 * t () k) = 2 * T j k := by
    rcases isEmpty_or_nonempty K with hK | ⟨⟨i⟩⟩
    · obtain ⟨g, s, t, hd⟩ := (e.cov.fib _ _ _).1 hW
      exact ⟨g, s, t, 0, hd, fun j => hK.elim j⟩
    obtain ⟨g, s, t, hd⟩ := (e.cov.fib _ _ _).1 hW'
    have m0 : A i ≠ 0 := by
      intro h
      have h2 : (n : ℚ) ≠ 0 := by exact_mod_cast n0.ne'
      exact mul_ne_zero (hρ.1 i).1 h2 (by rw [hA, h]; simp)
    have hi : ∀ k, (2 / 3 + 2 * (A i : ℝ) / q : ℝ) * ((1 - s i * (g.1 0 k + g.1 1 k) : ℤ) : ℝ) = 2 * t i k := by
      intro k
      have := congrFun (hd.2.2 i) k
      simp only [(hφ _).2, hw, hw', Pi.add_apply, Pi.smul_apply, smul_eq_mul, rightMatrixMul_apply₂, v0k, diagonalVector_apply] at this
      rw [← hAr]
      push_cast at this ⊢
      linear_combination this
    have ai := fun k => ar q hq (A i) _ _ h3 m0 (hl i) (hi k)
    choose d1 hd1 using fun k => (ai k).1
    choose d3 hd3 using fun k => (ai k).2
    refine ⟨g, fun _ => s i, fun _ k => n * d3 k, fun j k => d1 k + A j * d3 k, ⟨hd.1, ?_, fun u => ?_⟩, fun j k => ?_⟩
    · rw [← (hφ z).1, ← (hφ z').1]; exact hd.2.1
    · funext k
      have h4 := congrArg (Int.cast : ℤ → ℝ) (hd3 k)
      have h7 : (q : ℝ) * (q : ℝ)⁻¹ = 1 := mul_inv_cancel₀ q0
      simp only [hw, hw', Pi.add_apply, Pi.smul_apply, smul_eq_mul, rightMatrixMul_apply₂, diagonalVector_apply]
      push_cast at h4 ⊢
      linear_combination (2 * (n : ℝ) / q) * h4 + 2 * n * d3 k * h7
    · have h1 := congrArg (Int.cast : ℤ → ℝ) (hd1 k)
      push_cast at h1 ⊢
      rw [← hAr]
      linear_combination (2 / 3) * h1
  obtain ⟨h, hh⟩ := exists_deckMap_of_gammaTwo Unit g s t hd.1
  have H0 : h z = z' :=
    Subtype.ext (Prod.ext (smul_left_cancel g (by rw [← (hh z).2.1, ← hd.2.1]))
      (funext fun i => ((hh z).2.2 i).trans (hd.2.2 i).symm))
  have E1 : (e.Wm _).comp (i1.comp h) = (e.Wm _).comp i1 :=
    ContinuousMap.ext fun y => ((e.cov.fib _ _ _).2 ⟨g, s, t, hh y⟩).symm
  have E2 : (e.Wm _).comp (φ.comp h) = (e.Wm _).comp φ := by
    refine ContinuousMap.ext fun y => ((e.cov.fib _ (φ y) (φ (h y))).2 ⟨g, fun _ => s (), T, hd.1, ?_, fun j => ?_⟩).symm
    · rw [(hφ _).1, (hφ _).1]; exact (hh y).2.1
    · rw [(hφ _).2, (hφ _).2, (hh y).2.2]
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rightMatrixMul_apply₂, v0k]
      push_cast
      linear_combination hT j k
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨profinitePathMap h r, mem_Pi.2 (H0 ▸ P.map h (mem_Pi.1 hr)), ?_⟩
  simp only [El.pr, El.w, ← profinitePathMap_comp, E1, E2]

theorem deckMapNormalisation1_of_baseFacts (_l : BaseFacts) (_h0 : E0) : DeckMapNormalisation1 := by
  intro e K _ ρ φ n hρ hφ hn
  choose A hA using hn.2
  filter_upwards [eventually_gt_atTop 3, eventually_all.2 fun i => eventually_gt_atTop (A i).natAbs] with q h3 hl hq
  rintro z hw γ ⟨y1, y2⟩ ⟨x', p, hp, hW, rfl⟩ ⟨u', p', hp', hW', rfl⟩
  have Sp : ∀ s, φ (p s) = p' s := fun s => Subtype.ext (Prod.ext
    (((hφ _).1.trans (hp s).1).trans (hp' s).1.symm)
    (funext fun j => by rw [(hp' s).2, (hφ _).2, (hφ _).2, (hp s).2]))
  obtain rfl : φ x' = u' := by simpa using Sp 1
  have hx : x'.1.2 () = dg (2 * n / q) := by
    have := (hp 1).2
    rw [p.target] at this
    rw [this, hw]
  have c2 : profinitePathMap φ (cls p) = cls p' := by
    rw [gmap_cls_eq_cls_map]
    exact cls_congr _ _ Sp
  have g1 := gr e ρ φ n q hρ hφ hn.1 A hA hq h3 hl z x' hw hx hW.symm hW'.symm
  have g2 := gr e ρ φ n q hρ hφ hn.1 A hA hq h3 hl x' z hx hw hW hW'
  have hP := cls_mem p
  refine ⟨mem_Pi.2 ?_, mem_Pi.2 ?_, ?_, fun g hg => ⟨g2 ?_, ?_⟩⟩
  · have := P.map (e.Wm _) (cls_mem p)
    rwa [hW] at this
  · have := P.map (e.Wm _) (cls_mem p')
    rwa [hW'] at this
  · simp only [El.w, gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun s => base e _ _ ((hp s).1.trans (hp' s).1.symm)
  · obtain ⟨r, hr, rfl⟩ := hg
    refine ⟨cls p * r * (cls p)⁻¹, mem_Pi.2 (P.mul (P.mul hP (mem_Pi.1 hr)) (P.inv hP)), ?_⟩
    simp only [El.pr, El.w, map_mul, map_inv, c2, gmap_id_apply, Prod.inv_mk, Prod.mk_mul_mk]
  · obtain ⟨r, hr, rfl⟩ := g1 hg
    refine ⟨(cls p)⁻¹ * r * cls p, mem_Pi.2 (P.mul (P.mul (P.inv hP) (mem_Pi.1 hr)) hP), ?_⟩
    simp only [El.pr, El.w, map_mul, map_inv, c2, gmap_id_apply, Prod.inv_mk, Prod.mk_mul_mk]

end PadicSections.GrothendieckTeichmullerTheory.R
