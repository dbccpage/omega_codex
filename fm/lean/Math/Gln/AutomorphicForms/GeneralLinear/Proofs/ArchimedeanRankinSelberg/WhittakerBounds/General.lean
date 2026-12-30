import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBoundsConcatenation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockListTorusBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem sep (l : List (ℤ × ℂ)) (a : ℝ) (h : ∀ y ∈ l, y.2.re < a) : ∃ m < a, ∀ y ∈ l, y.2.re < m := by
  induction l with
  | nil => exact ⟨a - 1, by linarith, by simp⟩
  | cons y l ih =>
    obtain ⟨m, hm, H⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hy := h y List.mem_cons_self
    refine ⟨max m ((y.2.re + a) / 2), max_lt hm (by linarith), fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact lt_of_lt_of_le (H z hz) (le_max_left _ _)

theorem length_pairBlockList (L : List (ℤ × ℂ)) : (bL L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have : bL (x :: L) = pr x ++ bL L := by simp [bL]
    rw [this, List.length_append, ih]; simp [pr]; ring

theorem torusBound_nil (μ : Measure ℝ) (e : ℕ → ℝ) : TorusBoundWithoutRootDecay μ 0 [] e := by
  haveI : Subsingleton (GL (Fin 0) ℝ) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
  by_cases h : ∃ l, IsLam (n := 0) μ (1 : ℝ) l
  · obtain ⟨N, C, hC⟩ := h.choose_spec.cts [] 0
    refine ⟨N, C, fun f hf B hB y t o _ _ => ?_⟩
    have h1 : (fun x : GL (Fin 0) ℝ => f (x * (y * dg t * o))) = f := by
      funext x; rw [Subsingleton.elim (x * (y * dg t * o)) x]
    have h2 : lam (n := 0) μ (1 : ℝ) = h.choose := by simp only [lam, dif_pos h]
    have h3 := hC 0 (by simp) f (by simpa [auxiliaryItem₄] using hf) B hB
    simp only [Wf, h1, h2]
    simpa [auxiliaryItem₄] using h3
  · refine ⟨0, 0, fun f _ B _ y t o _ _ => ?_⟩
    have h2 : lam (n := 0) μ (1 : ℝ) = 0 := by simp only [lam, dif_neg h]
    simp [Wf, h2]

theorem torusBound_of_strong (μ : Measure ℝ) (n : ℕ) (L : List CharacterEntry) (e : ℕ → ℝ) (h : TpB μ n L e) : TorusBoundWithoutRootDecay μ n L e := by
  obtain ⟨K, C, H⟩ := h 0
  refine ⟨K, C, fun f hf B hB y t o hy ho => ?_⟩
  have := H f hf B hB y t o hy ho
  simpa using this

theorem key (htp2 : OneBlockTorusBound) (htpj : TorusBoundForAppend) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (L : List (ℤ × ℂ)) : ∀ (n : ℕ) (lo hi : ℝ), lo < hi → n = 2 * L.length →
    (∀ x ∈ L, lo < x.2.re ∧ x.2.re < hi) → L.Pairwise (fun x y => y.2.re < x.2.re) →
    ∃ e : ℕ → ℝ, (∀ k, lo < e k ∧ e k < hi) ∧ (∀ a b, a < b → b < n → e a < e b) ∧ TorusBoundWithoutRootDecay μ n (bL L) e := by
  induction L with
  | nil =>
    intro n lo hi hlh hn _ _
    have : n = 0 := by simpa using hn
    subst this
    exact ⟨fun _ => (lo + hi) / 2, fun _ => ⟨by linarith, by linarith⟩, fun a b _ hb => absurd hb (Nat.not_lt_zero _), torusBound_nil μ _⟩
  | cons x L ih =>
    intro n lo hi _ hn hb hP
    have hn' : n = 2 + 2 * L.length := by simp at hn; omega
    subst hn'
    obtain ⟨hx1, hx2⟩ := hb x List.mem_cons_self
    rw [List.pairwise_cons] at hP
    obtain ⟨m, hm, Hm⟩ := sep L x.2.re hP.1
    set a : ℝ := x.2.re with ha
    set η : ℝ := min ((a - max m lo) / 2) ((hi - a) / 2) with hη
    have hml : max m lo < a := max_lt hm hx1
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hη1 : η ≤ (a - max m lo) / 2 := min_le_left _ _
    have hη2 : η ≤ (hi - a) / 2 := min_le_right _ _
    have hm1 : m < a - η := by have := le_max_left m lo; linarith
    have hl1 : lo < a - η := by have := le_max_right m lo; linarith
    obtain ⟨e₂, b2, s2, T2⟩ := ih (2 * L.length) lo (a - η) hl1 rfl
      (fun y hy => ⟨(hb y (List.mem_cons_of_mem _ hy)).1, lt_trans (Hm y hy) hm1⟩) hP.2
    set e₁ : ℕ → ℝ := fun k => if k = 0 then x.2.re - η else x.2.re + η with he1
    have T1 : TorusBoundWithoutRootDecay μ 2 (pr x) e₁ := torusBound_of_strong μ 2 _ _ (htp2 μ hμ x η hη0)
    have s1 : ∀ p q, p < q → q < 2 → e₁ p < e₁ q := by
      intro p q hpq hq
      have hp0 : p = 0 := by omega
      have hq1 : q ≠ 0 := by omega
      simp only [he1, hp0, if_true, if_neg hq1]; linarith
    have g12 : ∀ p q, p < 2 → q < 2 * L.length → e₂ q < e₁ p := by
      intro p q _ _
      have := (b2 q).2
      simp only [he1]; split_ifs <;> linarith
    have T := htpj μ hμ 2 (2 * L.length) (pr x) (bL L) (by simp [pr]) (length_pairBlockList L) e₁ e₂ T1 T2 s1 s2 g12
    have hbl : bL (x :: L) = pr x ++ bL L := by simp [bL]
    rw [hbl]
    have be1 : ∀ k, lo < e₁ k ∧ e₁ k < hi := by
      intro k; simp only [he1]; split_ifs <;> constructor <;> linarith
    refine ⟨ap (2 * L.length) e₂ e₁, fun k => ?_, fun p q hpq hq => ?_, T⟩
    · simp only [ap]; split_ifs
      · exact ⟨(b2 k).1, by have := (b2 k).2; linarith⟩
      · exact be1 _
    · simp only [ap]
      by_cases h1 : q < 2 * L.length
      · rw [if_pos h1, if_pos (lt_trans hpq h1)]; exact s2 p q hpq h1
      · rw [if_neg h1]
        by_cases h2 : p < 2 * L.length
        · rw [if_pos h2]; exact g12 _ _ (by omega) h2
        · rw [if_neg h2]; exact s1 _ _ (by omega) (by omega)

theorem main : OneBlockTorusBound → TorusBoundForAppend → TorusBoundOfWithoutRootDecay → TorusBoundForBlockLists := by
  intro htp2 htpj htpN μ hμ n L δ hδ hn hb hP
  obtain ⟨e, be, -, T⟩ := key htp2 htpj μ hμ L n (-δ) δ (by linarith) hn (fun x hx => abs_lt.mp (hb x hx)) hP
  exact ⟨e, fun k => abs_lt.mpr (be k), htpN μ hμ n _ e T⟩

end GeneralLinearForms.Proofs₂.BlockListTorusBound
