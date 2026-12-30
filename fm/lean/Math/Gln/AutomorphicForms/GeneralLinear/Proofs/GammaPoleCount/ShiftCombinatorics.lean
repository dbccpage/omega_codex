import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.ThreeShifts

open Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleOrbitCombinatorics
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.GammaPoleCount
open GeneralLinearForms.Proofs₂.GammaPoleCount_box

def T2 (x : ℤ × ℂ) (D : ArchimedeanParameterMultiset) (s₀ : ℂ) : ArchimedeanParameterMultiset := (tR (tR {x} D) (E3.map fun e => -e - (0, 1))).filter fun t => -1 < s₀.re + t.2.re

theorem T2_re {x y t : ℤ × ℂ} {D : ArchimedeanParameterMultiset} {s₀ : ℂ} (hD : IsSymmetricInOpenHalfStrip D) (hy : y ∈ D) (hxy : x + y = (0, -s₀)) (ht : t ∈ T2 x D s₀) :
    -1 < s₀.re + t.2.re ∧ s₀.re + t.2.re < 0 := by
  rw [T2, Multiset.mem_filter] at ht
  refine ⟨ht.2, ?_⟩
  obtain ⟨w, hw, e', he', rfl⟩ := mem_tR.1 ht.1
  obtain ⟨x', hx', y', hy', rfl⟩ := mem_tR.1 hw
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 he'
  rw [Multiset.mem_singleton.1 hx']
  have h1 := congrArg (fun z : ℤ × ℂ => z.2.re) hxy
  have h2 := abs_lt.1 (hD.2 y hy)
  have h3 := abs_lt.1 (hD.2 y' hy')
  have h4 := threeShifts_re_bounds he
  simp at h1 ⊢
  linarith [h2.1, h3.2, h4.1]

theorem mu_re {p : ArchimedeanParameterMultiset} {s₀ s : ℂ} (hp : IsSymmetricInOpenHalfStrip p) (h : (tR {(0, -s₀)} p).count (0, -s) ≠ 0) : |s₀.re - s.re| < 1 / 2 := by
  obtain ⟨a, ha, q, hq, e⟩ := mem_tR.1 (Multiset.count_ne_zero.1 h)
  rw [Multiset.mem_singleton.1 ha] at e
  have h1 := congrArg (fun z : ℤ × ℂ => z.2.re) e
  simp at h1
  have : s₀.re - s.re = q.2.re := by linarith
  rw [this]; exact hp.2 q hq

theorem mu_le (hb : GammaPoleCount.St_box) {C D p X : ArchimedeanParameterMultiset} {x y : ℤ × ℂ} {s₀ : ℂ} (s : ℂ) (hD : IsSymmetricInOpenHalfStrip D) (hp : IsSymmetricInOpenHalfStrip p) (hX : IsSymmetricInOpenHalfStrip X) (hXp : pR X = pR (tR D p))
    (hx : x ∈ C) (hy : y ∈ D) (hxy : x + y = (0, -s₀)) :
    (tR {(0, -s₀)} p).count (0, -s) ≤ pc (tR C X) s + (tR (T2 x D s₀) p).count (0, -s) := by
  by_cases h0 : (tR {(0, -s₀)} p).count (0, -s) = 0
  · rw [h0]; exact Nat.zero_le _
  have hs := abs_lt.1 (mu_re hp h0)
  have h1 : tR {(0, -s₀)} p ≤ tR {x} (tR D p) := by
    rw [← tR_assoc]
    exact tR_mono (Multiset.singleton_le.2 (mem_tR.2 ⟨x, by simp, y, hy, hxy⟩)) p
  have h2 := (Multiset.count_le_of_le (0, -s) h1).trans (count_le_poleCount _ s)
  have h3 := hb.2.2 {x} (tR D p) X s (Sy_tR_of_Sy hD.1 hp.1) hX.1 hXp.symm
  have h4 := poleCount_mono (tR_mono (Multiset.singleton_le.2 hx) X) s
  have h5 : pc (dualParameter (tR {x} (tR D p))) (1 - s) ≤ (tR (T2 x D s₀) p).count (0, -s) := by
    rw [T2, count_filter, tR_right, tR_assoc {x} D p]
    · refine poleCount_dual_le_count fun w hw => ?_
      obtain ⟨x', hx', w', hw', rfl⟩ := mem_tR.1 hw
      obtain ⟨y', hy', q, hq, rfl⟩ := mem_tR.1 hw'
      rw [Multiset.mem_singleton.1 hx']
      have g1 := congrArg (fun z : ℤ × ℂ => z.2.re) hxy
      have g2 := abs_lt.1 (hD.2 y hy)
      have g3 := abs_lt.1 (hD.2 y' hy')
      have g4 := abs_lt.1 (hp.2 q hq)
      simp at g1 ⊢
      linarith [g2.1, g3.2, g4.2, hs.1]
    · intro t _ q hq e
      have g1 := congrArg (fun z : ℤ × ℂ => z.2.re) e
      have g4 := abs_lt.1 (hp.2 q hq)
      simp at g1
      linarith [g4.2, hs.1]
  omega

theorem Ap_re {A p : ArchimedeanParameterMultiset} (hA : IsSymmetricInOpenHalfStrip A) (hp : IsSymmetricInOpenHalfStrip p) {w : ℤ × ℂ} (hw : w ∈ tR A p) : -1 < w.2.re ∧ w.2.re < 1 := by
  obtain ⟨a, ha, q, hq, rfl⟩ := mem_tR.1 hw
  have g1 := abs_lt.1 (hA.2 a ha)
  have g2 := abs_lt.1 (hp.2 q hq)
  simp only [Prod.snd_add, add_re]
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]

theorem AE_re {A : ArchimedeanParameterMultiset} (hA : IsSymmetricInOpenHalfStrip A) {w : ℤ × ℂ} (hw : w ∈ tR A E3) : -1 / 2 < w.2.re ∧ w.2.re < 1 := by
  obtain ⟨a, ha, e, he, rfl⟩ := mem_tR.1 hw
  have g1 := abs_lt.1 (hA.2 a ha)
  have g2 := threeShifts_re_bounds he
  simp only [Prod.snd_add, add_re]
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]

theorem main : GammaPoleCount.St_box → GammaPoleCount.RealParameterPoleCombinatorics := by
  intro hb ι _ τ₀ C D A x y s₀ H hx hy hxy hs₀
  have hs₁ : s₀.re < 1 := by
    have g1 := congrArg (fun z : ℤ × ℂ => z.2.re) hxy
    have g2 := abs_lt.1 ((H τ₀).1.2 x hx)
    have g3 := abs_lt.1 ((H τ₀).2.1.2 y hy)
    simp at g1
    linarith [g2.1, g3.1]
  have hT := fun t => T2_re (x := x) (t := t) (H τ₀).2.1 hy hxy
  refine ⟨fun τ => tR (A τ) E3 + if τ = τ₀ then T2 x (D τ₀) s₀ else 0, fun τ t ht => ?_, fin _ _ fun w hw => ?_, fun p X G s => ?_⟩
  · rcases Multiset.mem_add.1 ht with h | h
    · have := AE_re (H τ).2.2.1 h
      exact ⟨by linarith [this.1], this.2, fun _ => this.1⟩
    · split_ifs at h with e
      · have := hT t h
        exact ⟨by linarith [this.1], by linarith [this.2], fun n => absurd e n⟩
      · simp at h
  · obtain ⟨t, ht, e⟩ := mem_orb hw
    rw [e]
    beta_reduce at ht
    rw [if_pos rfl] at ht
    rcases Multiset.mem_add.1 ht with h | h
    · have := AE_re (H τ₀).2.2.1 h
      exact ⟨by linarith [this.1], ne_of_gt (by linarith [this.1])⟩
    · exact ⟨(hT t h).1, (hT t h).2.ne⟩
  have M : 0 < s.re → ∑ τ, pc (tR (A τ) (p τ)) s + (tR {(0, -s₀)} (p τ₀)).count (0, -s) ≤ ∑ τ, pc (tR (C τ) (X τ)) s +
      ∑ τ, (tR ((tR (A τ) E3 + if τ = τ₀ then T2 x (D τ₀) s₀ else 0).bind orb) (p τ)).count (0, -s) := by
    intro hs
    have e : (tR {(0, -s₀)} (p τ₀)).count (0, -s) = ∑ τ, if τ = τ₀ then (tR {(0, -s₀)} (p τ₀)).count (0, -s) else 0 := by simp
    rw [e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    have h1 := Multiset.count_le_of_le (0, -s) (tR_mono (le_orb (tR (A τ) E3 + if τ = τ₀ then T2 x (D τ₀) s₀ else 0)) (p τ))
    rw [tR_add, Multiset.count_add, tR_right] at h1
    have h2 := poleCount_le_count (a := tR (A τ) (p τ)) (s := s) fun w hw => by linarith [(Ap_re (H τ).2.2.1 (G τ).1 hw).1]
    split_ifs at h1 ⊢ with e
    · subst e
      have h3 := mu_le hb s (H τ).2.1 (G τ).1 (G τ).2.1 (G τ).2.2 hx hy hxy
      omega
    · omega
  refine ⟨fun hs => M (by linarith), fun _ => ?_⟩
  by_cases hs : 0 < s.re
  · have h1 := M hs
    have h2 : ∑ τ, pc (tR (C τ) (X τ)) s + ∑ τ, pc (dualParameter (tR (A τ) (p τ))) (1 - s) = ∑ τ, pc (tR (A τ) (p τ)) s + ∑ τ, pc (dualParameter (tR (C τ) (X τ))) (1 - s) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have := hb.2.2 {0} (tR (C τ) (X τ)) (tR (A τ) (p τ)) s (Sy_tR_of_Sy (H τ).1.1 (G τ).2.1.1) (Sy_tR_of_Sy (H τ).2.2.1.1 (G τ).1.1)
        (by rw [pR_tR_eq_bind_map_add, pR_tR_eq_bind_map_add, (G τ).2.2, (H τ).2.2.2, ← pR_tR_eq_bind_map_add, ← pR_tR_eq_bind_map_add, tR_assoc])
      rwa [tR_zero, tR_zero] at this
    beta_reduce
    omega
  · have h1 : (tR {(0, -s₀)} (p τ₀)).count (0, -s) = 0 := by
      by_contra h
      have := abs_lt.1 (mu_re (G τ₀).1 h)
      linarith [this.2]
    have h2 : ∑ τ, pc (dualParameter (tR (A τ) (p τ))) (1 - s) = 0 := Finset.sum_eq_zero fun τ _ => by
      rw [poleCount_dualParameter_eq_sum]
      refine Multiset.sum_eq_zero fun n hn => ?_
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hn
      exact pl_eq_zero_of_re_add_pos (by have := (Ap_re (H τ).2.2.1 (G τ).1 hw).2; simp; linarith)
    rw [h1, h2]
    exact Nat.zero_le _

end GeneralLinearForms.Proofs₂.PoleOrbitCombinatorics
