import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowCell

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellSectionSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

def LastRowRatio (m : Mx (n + 1) 𝕜) : Fin n → 𝕜 := fun j => m (Fin.last n) j.succ / m (Fin.last n) 0
def SchurComplementBlock₂ (m : Mx (n + 1) 𝕜) : Mx n 𝕜 := fun a b => m a.castSucc b.succ - LastRowRatio m b * m a.castSucc 0

lemma last_row (y : GL (Fin (n + 1)) 𝕜) (t : Fin (n + 1) → 𝕜ˣ) (g : GL (Fin (n + 1)) 𝕜) (hy : Uni y) (b : Fin (n + 1)) :
    (y * dg t * g).val (Fin.last n) b = (t (Fin.last n)).val * g.val (Fin.last n) b := by
  have hb : ∀ c : Fin (n + 1), (y * dg t).val (Fin.last n) c = if c = Fin.last n then (t (Fin.last n)).val else 0 := by
    intro c
    have : (y * dg t).val (Fin.last n) c = y.val (Fin.last n) c * (t c).val := by
      rw [Units.val_mul]
      show (y.val * diagonal fun i => (t i).val) (Fin.last n) c = _
      rw [Matrix.mul_diagonal]
    rw [this, hy _ _ (Fin.le_last c)]
    by_cases hc : c = Fin.last n
    · subst hc; simp
    · simp [hc, Ne.symm hc]
  rw [Units.val_mul, Matrix.mul_apply]
  simp [hb]

lemma det_uni (y : GL (Fin n) 𝕜) (hy : Uni y) : y.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by rw [hy i i le_rfl, if_pos rfl]
  · intro i j hij
    have hij' : j < i := hij
    rw [hy i j hij'.le, if_neg (ne_of_gt hij')]

lemma det_diagonalUnits_eq_prod (t : Fin n → 𝕜ˣ) : (dg t).val.det = ∏ i, (t i).val := by
  show (diagonal fun i => (t i).val).det = _
  rw [Matrix.det_diagonal]

lemma mp_prod (s : ℂ) (h1 : mp (1 : 𝕜) s = 1) (hm : ∀ u v : 𝕜, u ≠ 0 → v ≠ 0 → mp (u * v) s = mp u s * mp v s) {ι : Type} (S : Finset ι) (t : ι → 𝕜ˣ) :
    mp (∏ i ∈ S, (t i).val) s = ∏ i ∈ S, mp (t i).val s := by
  induction S using Finset.induction_on with
  | empty => simpa using h1
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hm _ _ (t a).ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (t i).ne_zero), ih]

lemma contDiffAt_det_of_of_entries {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} (M : P → Mx k 𝕜) (p₀ : P) (h : ∀ a b, ContDiffAt ℝ ω' (fun p => M p a b) p₀) :
    ContDiffAt ℝ ω' (fun p => (of (M p)).det) p₀ := by
  simp only [Matrix.det_apply]
  refine ContDiffAt.sum fun σ _ => ?_
  refine ContDiffAt.const_smul _ ?_
  exact contDiffAt_prod fun i _ => h (σ i) i

lemma open_det (P : Type) [TopologicalSpace P] (k : ℕ) : IsOpen {p : P × Mx k 𝕜 | (of p.2).det ≠ 0} := by
  have : Continuous fun p : P × Mx k 𝕜 => (of p.2).det := by
    simp only [Matrix.det_apply]
    refine continuous_finset_sum _ fun σ _ => Continuous.const_smul ?_ _
    refine continuous_finset_prod _ fun i _ => ?_
    exact (continuous_apply i).comp ((continuous_apply (σ i)).comp continuous_snd)
  exact isOpen_ne_fun this continuous_const

lemma ent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (a b : Fin k) : ContDiff ℝ ω' (fun q : E × Mx k 𝕜 => q.2 a b) :=
  (contDiff_apply_apply ℝ 𝕜 a b).comp contDiff_snd

lemma theta_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ψ : (E × (Fin n → 𝕜)) × Mx n 𝕜 → ℂ) (A₁ A₂ : 𝕜 → ℂ)
    (hΨ : ContDiffOn ℝ ω' Ψ {p | (of p.2).det ≠ 0}) (h1 : ContDiffOn ℝ ω' A₁ {v | v ≠ 0}) (h2 : ContDiffOn ℝ ω' A₂ {v | v ≠ 0}) (h10 : A₁ 0 = 0)
    (hdH : ∀ m : Mx (n + 1) 𝕜, (of m).det ≠ 0 → m (Fin.last n) 0 ≠ 0 → (of (SchurComplementBlock₂ m)).det ≠ 0)
    (R : ℝ) (hvan : ∀ e X M, R < ‖X‖ → (of M).det ≠ 0 → Ψ ((e, X), M) = 0) :
    ContDiffOn ℝ ω' (fun p : E × Mx (n + 1) 𝕜 => A₁ (p.2 (Fin.last n) 0) * Ψ ((p.1, LastRowRatio p.2), SchurComplementBlock₂ p.2) * A₂ ((of (SchurComplementBlock₂ p.2)).det)) {p | (of p.2).det ≠ 0} := by
  intro p hp
  have hp' : (of p.2).det ≠ 0 := hp
  apply ContDiffAt.contDiffWithinAt
  by_cases hv : p.2 (Fin.last n) 0 = 0
  ·
    obtain ⟨j, hj⟩ : ∃ j : Fin n, p.2 (Fin.last n) j.succ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hp'
      apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last n)
      intro b
      refine Fin.cases ?_ (fun j => ?_) b
      · exact hv
      · exact hcon j
    set δ := ‖p.2 (Fin.last n) j.succ‖ with hδ
    have hδ0 : 0 < δ := norm_pos_iff.mpr hj
    set R' := max R 0 + 1 with hR'
    have hR'0 : 0 < R' := by have := le_max_right R 0; linarith
    have hU1 : IsOpen {q : E × Mx (n + 1) 𝕜 | δ / 2 < ‖q.2 (Fin.last n) j.succ‖} := isOpen_lt continuous_const (ent (n + 1) _ _).continuous.norm
    have hU2 : IsOpen {q : E × Mx (n + 1) 𝕜 | ‖q.2 (Fin.last n) 0‖ * R' < δ / 2} := isOpen_lt ((ent (n + 1) _ _).continuous.norm.mul continuous_const) continuous_const
    have hev : (fun p : E × Mx (n + 1) 𝕜 => A₁ (p.2 (Fin.last n) 0) * Ψ ((p.1, LastRowRatio p.2), SchurComplementBlock₂ p.2) * A₂ ((of (SchurComplementBlock₂ p.2)).det)) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hU1.mem_nhds (show δ / 2 < ‖p.2 (Fin.last n) j.succ‖ by rw [← hδ]; linarith),
        hU2.mem_nhds (show ‖p.2 (Fin.last n) 0‖ * R' < δ / 2 by rw [hv]; simp; exact hδ0), (open_det E (n + 1)).mem_nhds hp] with q hq1 hq2 hq3
      have hq1' : δ / 2 < ‖q.2 (Fin.last n) j.succ‖ := hq1
      have hq2' : ‖q.2 (Fin.last n) 0‖ * R' < δ / 2 := hq2
      by_cases hq : q.2 (Fin.last n) 0 = 0
      · rw [hq, h10]; simp
      · have hn : 0 < ‖q.2 (Fin.last n) 0‖ := norm_pos_iff.mpr hq
        have hX : R < ‖LastRowRatio q.2‖ := by
          have e1 : ‖LastRowRatio q.2 j‖ ≤ ‖LastRowRatio q.2‖ := norm_le_pi_norm _ j
          have e2 : R' < ‖LastRowRatio q.2 j‖ := by
            unfold LastRowRatio
            rw [norm_div, lt_div_iff₀ hn, mul_comm]
            linarith
          have := le_max_left R 0
          linarith
        rw [hvan _ _ _ hX (hdH _ hq3 hq)]; simp
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hX : ∀ j, ContDiffAt ℝ ω' (fun q : E × Mx (n + 1) 𝕜 => LastRowRatio q.2 j) p := fun j => by
      simp only [LastRowRatio, div_eq_mul_inv]
      exact ((ent (n + 1) (Fin.last n) j.succ).contDiffAt).mul (((ent (n + 1) (Fin.last n) 0).contDiffAt).inv hv)
    have hH : ∀ a b, ContDiffAt ℝ ω' (fun q : E × Mx (n + 1) 𝕜 => SchurComplementBlock₂ q.2 a b) p := fun a b =>
      ((ent (n + 1) _ _).contDiffAt).sub ((hX b).mul ((ent (n + 1) _ _).contDiffAt))
    have hD : ContDiffAt ℝ ω' (fun q : E × Mx (n + 1) 𝕜 => (of (SchurComplementBlock₂ q.2)).det) p := contDiffAt_det_of_of_entries (fun q => SchurComplementBlock₂ q.2) p hH
    have hdp := hdH _ hp' hv
    have c1 : ContDiffAt ℝ ω' (fun q : E × Mx (n + 1) 𝕜 => A₁ (q.2 (Fin.last n) 0)) p :=
      ContDiffAt.comp p (h1.contDiffAt (isOpen_ne.mem_nhds hv)) (ent (n + 1) _ _).contDiffAt
    have c2 : ContDiffAt ℝ ω' (fun q : E × Mx (n + 1) 𝕜 => A₂ ((of (SchurComplementBlock₂ q.2)).det)) p :=
      ContDiffAt.comp p (h2.contDiffAt (isOpen_ne.mem_nhds hdp)) hD
    have c3 : ContDiffAt ℝ ω' (fun q : E × Mx (n + 1) 𝕜 => Ψ ((q.1, LastRowRatio q.2), SchurComplementBlock₂ q.2)) p := by
      refine ContDiffAt.comp p (hΨ.contDiffAt ((open_det (E × (Fin n → 𝕜)) n).mem_nhds hdp)) ?_
      refine ContDiffAt.prodMk (ContDiffAt.prodMk contDiffAt_fst (contDiffAt_pi.mpr hX)) ?_
      exact contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => hH a b
    exact (c1.mul c3).mul c2

theorem main : FirstRowCellCoordinates → FirstRowCellCoordinates₂ → CharacterSmoothMultiplicative → CellSectionSmoothFamily := by
  intro hC hC1 hS 𝕜 _ n L E _ _ _ Φ hJS hII hK
  obtain ⟨Ψ, hΨ, hΦΨ⟩ := hJS
  obtain ⟨K, hKc, hK0⟩ := hK
  obtain ⟨hA1, hchm, hmpm1, hch1, hmp11, -⟩ := hS 𝕜 (L.getD n 0) (-(n : ℂ) / 2)
  obtain ⟨hA2, -, hmpm2, -, hmp12, -⟩ := hS 𝕜 0 (1 / 2)
  have hadd : ∀ (s s' : ℂ) (v : 𝕜), mp v (s + s') = mp v s * mp v s' := fun s s' v => (hS 𝕜 0 s).2.2.2.2.2 s' v
  set A₁ : 𝕜 → ℂ := fun v => if h : v = 0 then 0 else ch (L.getD n 0) (Units.mk0 v h) * mp v (-(n : ℂ) / 2) with hA₁
  set A₂ : 𝕜 → ℂ := fun v => if h : v = 0 then 0 else ch 0 (Units.mk0 v h) * mp v (1 / 2) with hA₂
  have hA10 : A₁ 0 = 0 := by simp [hA₁]
  have hA2v : ∀ v : 𝕜, v ≠ 0 → A₂ v = mp v (1 / 2) := by
    intro v hv; simp [hA₂, hv, ArchimedeanWhittaker.ch]
  have hA1m : ∀ (t : 𝕜ˣ) (v : 𝕜), A₁ (t.val * v) = ch (L.getD n 0) t * mp t.val (-(n : ℂ) / 2) * A₁ v := by
    intro t v
    by_cases hv : v = 0
    · subst hv; simp [hA₁]
    · have htv : t.val * v ≠ 0 := mul_ne_zero t.ne_zero hv
      simp only [hA₁, dif_neg hv, dif_neg htv]
      have : Units.mk0 (t.val * v) htv = t * Units.mk0 v hv := Units.ext rfl
      rw [this, hchm, hmpm1 _ _ t.ne_zero hv]; ring
  have hf : ∀ (e : E) (g : GL (Fin (n + 1)) 𝕜), TT L (Φ (e, cx g)) (fun _ => 1) g = A₁ (g.val (Fin.last n) 0) * Φ (e, cx g) (chh g) * mp (chh g).val.det (1 / 2) := by
    intro e g
    unfold TT
    by_cases hv : g.val (Fin.last n) 0 = 0
    · rw [dif_pos hv, hv, hA10]; simp
    · rw [dif_neg hv]; simp only [hA₁, dif_neg hv, mul_one]
  have hHm : ∀ g : GL (Fin (n + 1)) 𝕜, g.val (Fin.last n) 0 ≠ 0 → ((chh g).val : Mx n 𝕜) = SchurComplementBlock₂ g.val := by
    intro g hv; funext a b; exact (hC 𝕜 n g hv).1 a b
  have hdu : ∀ {k : ℕ} (h : GL (Fin k) 𝕜), h.val.det ≠ 0 := fun h => ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero
  have hmk : ∀ {k : ℕ} (m : Mx k 𝕜), (of m).det ≠ 0 → ∃ g : GL (Fin k) 𝕜, (g.val : Mx k 𝕜) = m := fun m hm =>
    ⟨((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm)).unit, rfl⟩
  have hdH : ∀ m : Mx (n + 1) 𝕜, (of m).det ≠ 0 → m (Fin.last n) 0 ≠ 0 → (of (SchurComplementBlock₂ m)).det ≠ 0 := by
    intro m hm hv
    obtain ⟨g, rfl⟩ := hmk m hm
    rw [← hHm g hv]
    exact hdu (chh g)
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  have hvan : ∀ (e : E) (X : Fin n → 𝕜) (M : Mx n 𝕜), R < ‖X‖ → (of M).det ≠ 0 → Ψ ((e, X), M) = 0 := by
    intro e X M hX hM
    obtain ⟨h, rfl⟩ := hmk M hM
    rw [← hΦΨ, hK0 (e, X) (fun hmem => ?_)]
    · rfl
    · have h1 := hR _ hmem
      have h2 : ‖X‖ ≤ ‖(e, X)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      linarith
  have hΘ := theta_smooth Ψ A₁ A₂ hΨ hA1 hA2 hA10 hdH R hvan
  have hfΘ : ∀ (e : E) (g : GL (Fin (n + 1)) 𝕜), TT L (Φ (e, cx g)) (fun _ => 1) g =
      A₁ (g.val (Fin.last n) 0) * Ψ ((e, LastRowRatio g.val), SchurComplementBlock₂ g.val) * A₂ ((of (SchurComplementBlock₂ g.val)).det) := by
    intro e g
    rw [hf]
    by_cases hv : g.val (Fin.last n) 0 = 0
    · rw [hv, hA10]; simp
    · rw [hA2v _ (hdH _ (hdu g) hv), hΦΨ, hHm g hv]
      rfl
  refine ⟨⟨_, hΘ, hfΘ⟩, ?_, ?_, ?_⟩
  · intro e
    refine ⟨?_, ?_⟩
    · intro g
      refine ⟨fun x => A₁ ((g.val * of x) (Fin.last n) 0) * Ψ ((e, LastRowRatio (g.val * of x)), SchurComplementBlock₂ (g.val * of x)) * A₂ ((of (SchurComplementBlock₂ (g.val * of x))).det), ?_, ?_⟩
      · have hmap : ContDiff ℝ ω' (fun x : Mx (n + 1) 𝕜 => ((e, (g.val * of x : Matrix _ _ 𝕜)) : E × Mx (n + 1) 𝕜)) := by
          refine contDiff_const.prodMk ?_
          refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
          simp only [Matrix.mul_apply]
          refine ContDiff.sum fun c _ => contDiff_const.mul ?_
          exact contDiff_apply_apply ℝ 𝕜 c b
        refine hΘ.comp hmap.contDiffOn ?_
        intro x hx
        show (g.val * of x).det ≠ 0
        rw [Matrix.det_mul]
        exact mul_ne_zero (hdu g) hx
      · intro h
        exact hfΘ e (g * h)
    · intro y t g hy
      simp only [hf]
      by_cases hv : g.val (Fin.last n) 0 = 0
      · rw [last_row y t g hy, hv, mul_zero, hA10]; simp
      · obtain ⟨e1, e2, y', hy', e3⟩ := (hC 𝕜 n g hv).2.2.1 y t hy
        rw [e1, e2, e3, hA1m, (hII (e, cx g)).2 y' _ (chh g) hy']
        have hd : (y' * dg (fun i : Fin n => t i.castSucc) * chh g).val.det = (∏ i : Fin n, (t i.castSucc).val) * (chh g).val.det := by
          rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, det_uni y' hy', det_diagonalUnits_eq_prod, one_mul]
        rw [hd, hmpm2 _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => (t i.castSucc).ne_zero) (hdu _), mp_prod _ hmp12 hmpm2, Fin.prod_univ_castSucc]
        have P : (∏ i : Fin n, ch (L.getD i 0) (t i.castSucc) * mp (t i.castSucc).val (((n : ℂ) - 1) / 2 - i.val)) * ∏ i : Fin n, mp (t i.castSucc).val (1 / 2) =
            ∏ i : Fin n, ch (L.getD (i.castSucc : Fin (n + 1)).val 0) (t i.castSucc) * mp (t i.castSucc).val ((((n + 1 : ℕ) : ℂ) - 1) / 2 - ((i.castSucc : Fin (n + 1)).val : ℂ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [mul_assoc, ← hadd]
          simp only [Fin.val_castSucc]
          congr 2
          push_cast; ring
        rw [← P]
        have Q : mp (t (Fin.last n)).val ((((n + 1 : ℕ) : ℂ) - 1) / 2 - ((Fin.last n : Fin (n + 1)).val : ℂ)) = mp (t (Fin.last n)).val (-(n : ℂ) / 2) := by
          congr 1
          simp only [Fin.val_last]
          push_cast; ring
        rw [Q]
        simp only [Fin.val_last]
        ring
  · refine ⟨Prod.fst '' K, hKc.image continuous_fst, fun e he => ?_⟩
    funext g
    rw [hf, hK0 (e, cx g) (fun hmem => he ⟨_, hmem, rfl⟩)]
    simp
  · intro e x
    funext h
    obtain ⟨c1, c2, c3⟩ := hC1 𝕜 n h x
    unfold JacquetFunctionals.res
    beta_reduce
    rw [hf, c1, c2, c3]
    have hA11 : A₁ 1 = 1 := by
      simp only [hA₁, dif_neg (one_ne_zero : (1 : 𝕜) ≠ 0)]
      have : Units.mk0 (1 : 𝕜) one_ne_zero = 1 := Units.ext rfl
      rw [this, hch1, hmp11, one_mul]
    rw [hA11, one_mul, mul_assoc, ← hadd]
    have : (1 / 2 + -1 / 2 : ℂ) = 0 := by ring
    rw [this]
    simp [mp]

end GeneralLinearForms.Proofs₂.CellSectionSmoothness
