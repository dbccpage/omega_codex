import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.ConstantGroups
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def BdI (Km M : ℝ) (P₀ nla nlo : ℕ) : ℝ := Km * (((P₀ : ℝ) + 1) * M) ^ (P₀ ^ 2 + P₀ + nla + nlo)

section
variable {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)} {x M Km Mb : ℝ} {P₀ nla nlo : ℕ}
  (H : IntegrandHolomorphyHypotheses W c i a₀ la lo x M Km Mb P₀ nla nlo)
include H

lemma BdI_nonneg : 0 ≤ BdI Km M P₀ nla nlo := by
  have := H.hM; have := H.hKm; unfold BdI; positivity

lemma pre_snoc {pre : List (Grp B)} (hpre : AdmissibleFixedGroups W c i x pre) {α : ℂ} {cf : List (Ptc B)}
    (h0 : 2 * x + W.ι i / 2 ≤ α.re) (hl : cf.length ≤ c.R)
    (hcf : ∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ |ξ.2.re| ≤ x) : AdmissibleFixedGroups W c i x (pre ++ [(α, cf)]) := by
  obtain ⟨⟨cf₀, rest, rfl⟩, h2, h3⟩ := hpre
  have hα0 : 0 ≤ α.re := by linarith [H.hx, H.hι]
  refine ⟨⟨cf₀, rest ++ [(α, cf)], rfl⟩, fun g hg => ?_, fun g hg => ?_⟩
  · rcases List.mem_append.1 hg with hg | hg
    · exact h2 g hg
    · simp only [List.mem_singleton] at hg; subst hg; exact ⟨hl, hα0, hcf⟩
  · simp only [List.cons_append, List.tail_cons] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h3 g (by simpa using hg)
    · simp only [List.mem_singleton] at hg; subst hg; exact h0

lemma pool_and_abs_re_le_of_mem_lineConfiguration {σ : ℝ} (hσ : |σ| ≤ x) {m : ℕ} {π : Fin m → B.Form} (hπ : ∀ a, W.Pool c i (π a))
    (t : Fin m → ℝ) : ∀ ξ ∈ lineConfiguration σ π t, W.Pool c i ξ.1 ∧ |ξ.2.re| ≤ x := by
  intro ξ hξ
  simp only [lineConfiguration, List.mem_ofFn] at hξ
  obtain ⟨a, rfl⟩ := hξ
  exact ⟨hπ a, by simpa using hσ⟩

variable {σ Kν : ℝ} (X : MeasureLineHypotheses W c i σ Kν)
include X

theorem aux_shift (hcut : LabelledConfigurationBounds.CutInt) {Y a₁ b₁ δ : ℝ} (hY : 1 ≤ Y) (hδ : 0 < δ)
    (ha : 2 * x + W.ι i / 2 ≤ a₁ - δ) (hab : a₁ ≤ b₁) (hb1 : b₁ + δ ≤ 1) (hσ : |σ| ≤ x)
    (u : ℂ) (hu0 : 0 ≤ u.re) (hux : x ≤ u.re + 2 * W.ι i) (k : ℕ) :
    ∀ pre : List (Grp B), AdmissibleFixedGroups W c i x pre → (pre.length + k) * c.R ≤ P₀ →
      auxAt W c i Y a₁ σ k (fun gs => HighRankIntegrand W c i a₀ la lo u (pre ++ gs)) =
        auxAt W c i Y b₁ σ k (fun gs => HighRankIntegrand W c i a₀ la lo u (pre ++ gs)) := by
  have hι := H.hι
  have hx := H.hx
  have ha0 : 0 < a₁ := by linarith
  have hY0 : 0 < Y := by linarith
  obtain ⟨hkcb, Lb, hLb, hkbb⟩ := continuous_kY_and_norm_le hcut hY0 (by linarith : 0 < b₁) (by linarith)
  obtain ⟨hkkd, Kk, hKk, hkkb⟩ := differentiableOn_kk_and_norm_le hcut
  have hρb : 2 * x + W.ι i / 2 ≤ b₁ := by linarith
  induction k with
  | zero => intro pre _ _; rfl
  | succ k ih =>
    intro pre hpre hlen
    set Hf : ℂ → ℂ := fun α => W.nu c i σ fun cf =>
      auxAt W c i Y b₁ σ k fun gs => HighRankIntegrand W c i a₀ la lo u (pre ++ ((α, cf) :: gs)) with hHf
    have hlen' : (pre.length + 1 + k) * c.R ≤ P₀ := by
      calc (pre.length + 1 + k) * c.R = (pre.length + (k + 1)) * c.R := by ring
        _ ≤ P₀ := hlen
    have step : ∀ θ : ℝ, (W.nu c i σ fun cf => auxAt W c i Y a₁ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo u (pre ++ (((a₁ : ℂ) + θ * I, cf) :: gs))) = Hf ((a₁ : ℂ) + θ * I) := by
      intro θ
      apply nu_congr
      intro m π hπ hr t ht
      have hm := k_le X.rk1 hr
      have e : (fun gs => HighRankIntegrand W c i a₀ la lo u (pre ++ (((a₁ : ℂ) + θ * I, lineConfiguration σ π t) :: gs))) =
          fun gs => HighRankIntegrand W c i a₀ la lo u ((pre ++ [((a₁ : ℂ) + θ * I, lineConfiguration σ π t)]) ++ gs) := by
        funext gs; simp
      rw [e]
      refine ih _ (pre_snoc H hpre (by simpa using ha.trans (by linarith)) (by simpa [lineConfiguration] using hm)
        (pool_and_abs_re_le_of_mem_lineConfiguration H hσ hπ t)) (by simpa using hlen')
    set UA : Set ℂ := {w | a₁ - δ < w.re ∧ w.re < b₁ + δ} with hUA
    have hUAo : IsOpen UA := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
    have hsh : ∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → m ≤ c.R →
        IsAdmissibleParametricConfiguration W c i x (UA ×ˢ box W c i m) (fun _ => u)
          (pre.map constGroupFamily ++ [newG (fun q : ℂ × (Fin m → ℝ) => q.1) π (fun q a => (σ : ℂ) + q.2 a * I)]) :=
      fun m π hπ hm => adm_pre hpre (fun _ _ => ⟨hu0, hux⟩) hπ hm hx hι.le
        (fun q hq => le_of_lt (lt_of_le_of_lt ha hq.1.1)) (fun q _ a => by simpa using hσ)
    have hlenL : ∀ m (π : Fin m → B.Form) (s : ℂ × (Fin m → ℝ) → Fin m → ℂ),
        ((pre.map constGroupFamily ++ [newG (fun q : ℂ × (Fin m → ℝ) => q.1) π s]).length + k) * c.R ≤ P₀ := by
      intro m π s; simpa using hlen'
    have hAPm : ∀ (m : ℕ) (π : Fin m → B.Form) (hπ : ∀ a, W.Pool c i (π a)) (hm : m ≤ c.R),
        ContinuousOn (fun q : ℂ × (Fin m → ℝ) => auxAt W c i Y b₁ σ k fun gs =>
          HighRankIntegrand W c i a₀ la lo u (pre ++ ((q.1, lineConfiguration σ π q.2) :: gs))) (UA ×ˢ box W c i m) ∧
        ∀ q ∈ UA ×ˢ box W c i m, ‖auxAt W c i Y b₁ σ k fun gs =>
          HighRankIntegrand W c i a₀ la lo u (pre ++ ((q.1, lineConfiguration σ π q.2) :: gs))‖ ≤ BdI Km M P₀ nla nlo * (Kν * Lb) ^ k := by
      intro m π hπ hm
      have := continuousOn_auxAt_and_norm_le X hkcb hLb hkbb k (Fin m → ℝ) UA (box W c i m) _ _ (BdI_nonneg H)
          (highRankIntegrand_iterated_bound H b₁ σ hρb hσ k (Fin m → ℝ) UA (box W c i m) (fun _ => u) _ (hsh m π hπ hm) (hlenL m π _)
            continuousOn_const (fun G hG => by
              rcases List.mem_append.1 hG with hG | hG
              · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hG
                exact ⟨continuousOn_const, fun a => continuousOn_const⟩
              · simp only [List.mem_singleton] at hG; subst hG
                exact ⟨by simp only [newG]; fun_prop, fun a => by simp only [newG]; fun_prop⟩))
      simp only [pre_ev] at this
      exact this
    have hHb : ∀ w ∈ UA, ‖Hf w‖ ≤ Kν * (BdI Km M P₀ nla nlo * (Kν * Lb) ^ k) := by
      intro w hw
      have := X.Kn
      apply nu_le X _ _ (by have := BdI_nonneg H; positivity)
      intro m π hπ hm t ht
      exact (hAPm m π hπ hm).2 (w, t) ⟨hw, ht⟩
    have hHd : DifferentiableOn ℂ Hf UA := by
      apply nu_diff X UA hUAo
      · intro m π hπ hm
        exact (hAPm m π hπ hm).1
      · intro m π hπ hm t ht
        have := differentiableOn_auxAt X hkcb hLb hkbb k (Fin m → ℝ) UA (box W c i m) _ _ hUAo (BdI_nonneg H)
          (highRankIntegrand_iterated_bound H b₁ σ hρb hσ k (Fin m → ℝ) UA (box W c i m) (fun _ => u) _ (hsh m π hπ hm) (hlenL m π _)
            continuousOn_const (fun G hG => by
              rcases List.mem_append.1 hG with hG | hG
              · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hG
                exact ⟨continuousOn_const, fun a => continuousOn_const⟩
              · simp only [List.mem_singleton] at hG; subst hG
                exact ⟨by simp only [newG]; fun_prop, fun a => by simp only [newG]; fun_prop⟩))
          (DP_of H b₁ σ hρb hσ k (Fin m → ℝ) UA (box W c i m) (fun _ => u) _ hUAo (hsh m π hπ hm) (hlenL m π _)
            (fun _ _ => differentiableOn_const _) (fun G hG => by
              rcases List.mem_append.1 hG with hG | hG
              · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hG
                exact ⟨fun _ _ => differentiableOn_const _, fun a _ _ => differentiableOn_const _⟩
              · simp only [List.mem_singleton] at hG; subst hG
                exact ⟨fun _ _ => by simp only [newG]; exact differentiableOn_id,
                  fun a _ _ => by simp only [newG]; exact differentiableOn_const _⟩)) t ht
        simp only [pre_ev] at this
        exact this
      · exact ⟨_, fun w hw m π hπ hm t ht => (hAPm m π hπ hm).2 (w, t) ⟨hw, ht⟩⟩
    set g : ℂ → ℂ := fun w => ((Y : ℝ) : ℂ) ^ w * kk w * Hf w with hg
    have hpos : ∀ w ∈ UA, 0 < w.re := fun w hw => by linarith [hw.1]
    have hgd : DifferentiableOn ℂ g UA := by
      refine DifferentiableOn.mul (DifferentiableOn.mul ?_ ?_) hHd
      · exact fun w _ => (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hY0.ne'))).differentiableWithinAt
      · exact hkkd.mono fun w hw => hpos w hw
    have hsub : {w : ℂ | a₁ ≤ w.re ∧ w.re ≤ b₁} ⊆ UA := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hline := ArtinGaloisProofs.DeterminantLineShift.line_shift g a₁ b₁ (Y * (Kk / a₁) * (Kν * (BdI Km M P₀ nla nlo * (Kν * Lb) ^ k))) hab
      (hgd.continuousOn.mono hsub) (hgd.mono fun w hw => hsub ⟨hw.1.le, hw.2.le⟩) (by
        intro w h1 h2
        have hw : w ∈ UA := hsub ⟨h1, h2⟩
        have hw0 : 0 < w.re := by linarith
        simp only [hg, norm_mul]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0]
        have e1 : Y ^ w.re ≤ Y := by
          calc Y ^ w.re ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
            _ = Y := Real.rpow_one Y
        have e2 : ‖kk w‖ ≤ Kk / a₁ * (1 + w.im ^ 2)⁻¹ := by
          refine (hkkb w hw0 (by linarith)).trans ?_
          gcongr
        have e3 := hHb w hw
        have := X.Kn
        have := BdI_nonneg H
        calc Y ^ w.re * ‖kk w‖ * ‖Hf w‖ ≤ Y * (Kk / a₁ * (1 + w.im ^ 2)⁻¹) *
            (Kν * (BdI Km M P₀ nla nlo * (Kν * Lb) ^ k)) := by gcongr
          _ = _ := by ring)
    have e1 : ∀ ρ : ℝ, (fun t : ℝ => kY Y ρ t * Hf ((ρ : ℂ) + t * I)) = fun t : ℝ => g ((ρ : ℂ) + t * I) := by
      intro ρ; funext t; simp only [kY, hg]
    show (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, kY Y a₁ t * (W.nu c i σ fun cf => auxAt W c i Y a₁ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo u (pre ++ (((a₁ : ℂ) + t * I, cf) :: gs))) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, kY Y b₁ t * (W.nu c i σ fun cf => auxAt W c i Y b₁ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo u (pre ++ (((b₁ : ℂ) + t * I, cf) :: gs)))
    simp only [step]
    have e2 : (fun t : ℝ => kY Y b₁ t * (W.nu c i σ fun cf => auxAt W c i Y b₁ σ k fun gs =>
        HighRankIntegrand W c i a₀ la lo u (pre ++ (((b₁ : ℂ) + t * I, cf) :: gs)))) = fun t : ℝ => kY Y b₁ t * Hf ((b₁ : ℂ) + t * I) := rfl
    rw [e2, e1 a₁, e1 b₁, hline]

end

end ArtinGaloisProofs.A6High
