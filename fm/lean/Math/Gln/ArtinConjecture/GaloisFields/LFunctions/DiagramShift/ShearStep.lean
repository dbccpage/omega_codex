import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.ShiftedWeights
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdlePieceShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

section kappa
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form) {m r n : ℕ}

def loK (κ : Kind B) : ℝ := match κ with
  | .inl _ => -3 * W.H c i | .inr (_, _, z) => max (-3 * W.H c i) (z.im - 3 * W.H c i)
def hiK (κ : Kind B) : ℝ := match κ with
  | .inl _ => 3 * W.H c i | .inr (_, _, z) => min (3 * W.H c i) (z.im + 3 * W.H c i)

lemma rng_eq' (κ : Kind B) : rng W c i κ = Icc (loK W c i κ) (hiK W c i κ) := by
  rw [rng_eq]; rcases κ with π | ⟨π, π', z⟩ <;> rfl

lemma pt_snd (κ : Kind B) (t : ℝ) : (pt W i M κ t).2 = (((pt W i M κ 0).2.re : ℝ) : ℂ) + t * I := by
  simp [pt]

lemma edge_mem (κ : Kind B) (t : ℝ) (hH : 0 ≤ W.H c i) (ht : t = loK W c i κ ∨ t = hiK W c i κ) :
    ∃ q ∈ kindPointMembers (pt W i M κ t), 5 / 2 * W.H c i ≤ |q.2.im| := by
  have hpt : ∀ κ : Kind B, (pt W i M κ t).2.im = t := fun κ => by rw [pt_snd]; simp
  have lo3 : |-3 * W.H c i| = 3 * W.H c i := by rw [abs_of_nonpos (by linarith)]; ring
  have hi3 : |3 * W.H c i| = 3 * W.H c i := abs_of_nonneg (by linarith)
  rcases κ with π | ⟨π, π', z⟩
  · refine ⟨_, List.mem_singleton_self _, ?_⟩
    show 5 / 2 * W.H c i ≤ |(pt W i M (.inl π) t).2.im|
    rw [hpt]
    rcases ht with h | h <;> simp only [loK, hiK] at h <;> rw [h]
    · rw [lo3]; linarith
    · rw [hi3]; linarith
  · have h1 : (π, (pt W i M (.inr (π, π', z)) t).2) ∈ kindPointMembers (pt W i M (.inr (π, π', z)) t) := by
      simp [pt, kindPointMembers]
    have h2 : (π', (pt W i M (.inr (π, π', z)) t).2 - z) ∈ kindPointMembers (pt W i M (.inr (π, π', z)) t) := by
      simp [pt, kindPointMembers]
    have e2 : ((pt W i M (.inr (π, π', z)) t).2 - z).im = t - z.im := by rw [sub_im, hpt]
    rcases ht with h | h <;> simp only [loK, hiK] at h
    · rcases max_choice (-3 * W.H c i) (z.im - 3 * W.H c i) with h' | h' <;> rw [h'] at h
      · exact ⟨_, h1, by simp only; rw [hpt, h, lo3]; linarith⟩
      · refine ⟨_, h2, ?_⟩
        simp only; rw [e2, h, show z.im - 3 * W.H c i - z.im = -3 * W.H c i by ring, lo3]; linarith
    · rcases min_choice (3 * W.H c i) (z.im + 3 * W.H c i) with h' | h' <;> rw [h'] at h
      · exact ⟨_, h1, by simp only; rw [hpt, h, hi3]; linarith⟩
      · refine ⟨_, h2, ?_⟩
        simp only; rw [e2, h, show z.im + 3 * W.H c i - z.im = 3 * W.H c i by ring, hi3]; linarith

lemma kappa_step (hSh : ArtinGalois.FactorConvergenceClaims.Shear) (e₁ : ℝ) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ)
    (d : Dg m r n) (a : Fin m) (κ : Fin m → Kind B) (α : Fin m → ℂ)
    (hy : 0 < c.y) (hι : 0 < W.ι i) (Bnd BndE : ℝ) (hBE0 : 0 ≤ BndE)
    (hD : ∀ t ∈ Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b))),
      DifferentiableOn ℂ (fun w => diagramIntegrand W c i e₁ a₀ med lg d
        (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) w) α) (OpenShiftStrip W c i))
    (hM : ∀ x : ℝ, 0 ≤ x → x ≤ c.y → AEStronglyMeasurable (fun t : Fin m → ℝ => diagramIntegrand W c i e₁ a₀ med lg d
        (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) (x : ℂ)) α)
        (volume.restrict (Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b))))))
    (hB : ∀ t ∈ Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b))), ∀ x : ℝ, 0 ≤ x → x ≤ c.y →
      ‖diagramIntegrand W c i e₁ a₀ med lg d (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) (x : ℂ)) α‖ ≤ Bnd)
    (hBE : ∀ t ∈ Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b))),
      (∃ b ∈ Finset.univ.filter (· ∈ d.piece a), t b = loK W c i (κ b) ∨ t b = hiK W c i (κ b)) →
      ∀ x : ℝ, 0 ≤ x → x ≤ c.y →
      ‖diagramIntegrand W c i e₁ a₀ med lg d (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) (x : ℂ)) α‖ ≤ BndE) :
    ‖(∫ t in Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b))),
        diagramIntegrand W c i e₁ a₀ med lg d (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) ((0 : ℝ) : ℂ)) α) -
      ∫ t in Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b))),
        diagramIntegrand W c i e₁ a₀ med lg d (shiftPointsOn (Finset.univ.filter (· ∈ d.piece a)) (fun b => pt W i M (κ b) (t b)) (c.y : ℂ)) α‖ ≤
      2 * c.y * BndE * ∏ b, (1 + 2 * |hiK W c i (κ b) - loK W c i (κ b)|) ^ 2 := by
  set A := Finset.univ.filter (· ∈ d.piece a) with hAdef
  set bx := Set.univ.pi (fun b => Icc (loK W c i (κ b)) (hiK W c i (κ b))) with hbx
  set re : Fin m → ℝ := fun b => (pt W i M (κ b) 0).2.re with hre
  set G : (Fin m → ℝ) → ℂ → ℂ := fun t w => diagramIntegrand W c i e₁ a₀ med lg d (shiftPointsOn A (fun b => pt W i M (κ b) (t b)) w) α with hG
  set Pv : (Fin m → ℝ) → ℂ → Fin m → ℂ := fun t w b => (t b : ℂ) * I + if b ∈ A then w else 0 with hPv
  set LC : (Fin m → ℂ) → Prop := fun v => ∃ σ : ℝ, ∀ b, (v b).im + (if b ∈ A then σ else 0) ∈ Icc (loK W c i (κ b)) (hiK W c i (κ b)) with hLC
  set F : (Fin m → ℂ) → ℂ := fun v => if LC v then diagramIntegrand W c i e₁ a₀ med lg d (fun b => (κ b, (re b : ℂ) + v b)) α else 0 with hF
  have hcfg : ∀ t w, (fun b => (κ b, (re b : ℂ) + Pv t w b)) = shiftPointsOn A (fun b => pt W i M (κ b) (t b)) w := by
    intro t w; funext b
    simp only [hPv, hre, shiftPointsOn]
    rw [pt_snd W i M (κ b) (t b), add_assoc]
    rfl
  have hPim : ∀ t w b, (Pv t w b).im = t b + if b ∈ A then w.im else 0 := by
    intro t w b; simp only [hPv]; split_ifs <;> simp
  have hLCiff : ∀ t w, LC (Pv t w) ↔ ∃ σ : ℝ, (fun b => t b + if b ∈ A then σ else 0) ∈ bx := by
    intro t w
    simp only [hLC, hbx, Set.mem_univ_pi, hPim]
    constructor
    · rintro ⟨σ, h⟩; refine ⟨w.im + σ, fun b => ?_⟩
      have := h b; split_ifs at this ⊢ <;> simpa [add_assoc] using this
    · rintro ⟨σ, h⟩; refine ⟨σ - w.im, fun b => ?_⟩
      have := h b; split_ifs at this ⊢ <;> simpa [add_assoc] using this
  have hFbox : ∀ t ∈ bx, ∀ w, F (Pv t w) = G t w := by
    intro t ht w
    have : LC (Pv t w) := (hLCiff t w).2 ⟨0, by simpa using ht⟩
    simp only [hF, if_pos this, hcfg, hG]
  have key := hSh m A (fun b => loK W c i (κ b)) (fun b => hiK W c i (κ b)) F c.y BndE hy.le hBE0
    ⟨a, by simp [hAdef, mem_piece_self]⟩ ?_ ?_ ?_
  · have hbxm : MeasurableSet bx := MeasurableSet.univ_pi fun b => measurableSet_Icc
    have key' : ‖(∫ t in bx, F (Pv t ((0 : ℝ) : ℂ))) - ∫ t in bx, F (Pv t (c.y : ℂ))‖ ≤
        2 * c.y * BndE * ∏ b, (1 + 2 * |hiK W c i (κ b) - loK W c i (κ b)|) ^ 2 := key
    have e0 : ∀ x : ℝ, (∫ t in bx, F (Pv t (x : ℂ))) = ∫ t in bx, G t (x : ℂ) :=
      fun x => setIntegral_congr_fun hbxm (fun t ht => hFbox t ht _)
    rw [e0, e0] at key'
    exact key'
  · intro x hx
    have hbxm : MeasurableSet bx := MeasurableSet.univ_pi fun b => measurableSet_Icc
    have hx' : 0 ≤ x ∧ x ≤ c.y := by
      rcases hx with h | h
      · rw [h]; exact ⟨le_rfl, hy.le⟩
      · rw [Set.mem_singleton_iff.1 h]; exact ⟨hy.le, le_rfl⟩
    change IntegrableOn (fun t => F (Pv t (x : ℂ))) bx
    refine ⟨?_, HasFiniteIntegral.restrict_of_bounded (C := Bnd)
      (isCompact_univ_pi fun b => isCompact_Icc).measure_lt_top ?_⟩
    · exact (hM x hx'.1 hx'.2).congr ((ae_restrict_mem hbxm).mono fun t ht => (hFbox t ht x).symm)
    · exact (ae_restrict_mem hbxm).mono fun t ht => by rw [hFbox t ht]; exact hB t ht x hx'.1 hx'.2
  · intro t
    refine ⟨OpenShiftStrip W c i, isOpen_St W c i, fun w h0 h1 => ⟨by linarith, by linarith⟩, ?_⟩
    change DifferentiableOn ℂ (fun w => F (Pv t w)) (OpenShiftStrip W c i)
    by_cases hex : ∃ σ : ℝ, (fun b => t b + if b ∈ A then σ else 0) ∈ bx
    · obtain ⟨σ, hσ⟩ := hex
      have hshift : ∀ w, Pv t w = Pv (fun b => t b + if b ∈ A then σ else 0) (w - σ * I) := by
        intro w; funext b; simp only [hPv]; split_ifs <;> push_cast <;> ring
      have : (fun w => F (Pv t w)) = fun w => G (fun b => t b + if b ∈ A then σ else 0) (w - σ * I) :=
        funext fun w => by rw [hshift, hFbox _ hσ]
      rw [this]
      refine (hD _ hσ).comp (differentiableOn_id.sub_const _) (fun w hw => ?_)
      have hre' : (w - (σ : ℂ) * I).re = w.re := by simp
      exact ⟨by rw [hre']; exact hw.1, by rw [hre']; exact hw.2⟩
    · have : (fun w => F (Pv t w)) = fun _ => 0 := funext fun w => by
        simp only [hF]; rw [if_neg (fun h => hex ((hLCiff t w).1 h))]
      rw [this]; exact differentiableOn_const _
  · intro t ht he x h0 h1
    change ‖F (Pv t (x : ℂ))‖ ≤ BndE
    rw [hFbox t ht]; exact hBE t ht he x h0 h1
end kappa
end ArtinGaloisProofs.IdlePieceShift
