import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.CompletedGaussField

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

def intertwinesDerivationsAt (σ : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) →+* polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))
    (D1 D2 : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) →+ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))
    (f : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) : Prop :=
  D2 (σ f) = σ (D1 f)

variable (σ : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) →+* polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))
  (D1 D2 : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) →+ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))

theorem intertwinesDerivationsAt_add {f h : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))} (hf : intertwinesDerivationsAt σ D1 D2 f)
    (hh : intertwinesDerivationsAt σ D1 D2 h) : intertwinesDerivationsAt σ D1 D2 (f + h) := by
  unfold intertwinesDerivationsAt at *
  rw [map_add, map_add, hf, hh, map_add, map_add]

theorem intertwinesDerivationsAt_mul (h1 : ∀ a b, D1 (a * b) = D1 a * b + a * D1 b)
    (h2 : ∀ a b, D2 (a * b) = D2 a * b + a * D2 b) {f h : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))}
    (hf : intertwinesDerivationsAt σ D1 D2 f) (hh : intertwinesDerivationsAt σ D1 D2 h) : intertwinesDerivationsAt σ D1 D2 (f * h) := by
  unfold intertwinesDerivationsAt at *
  rw [map_mul, h2, hf, hh, h1, map_add, map_mul, map_mul]

theorem intertwinesDerivationsAt_inv (h1 : ∀ a b, D1 (a * b) = D1 a * b + a * D1 b)
    (h2 : ∀ a b, D2 (a * b) = D2 a * b + a * D2 b) {s t : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))}
    (hs : intertwinesDerivationsAt σ D1 D2 s) (hst : s * t = 1) : intertwinesDerivationsAt σ D1 D2 t := by
  unfold intertwinesDerivationsAt at *
  have hone : ∀ (D : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) →+ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))),
      (∀ a b, D (a * b) = D a * b + a * D b) → D 1 = 0 := by
    intro D hD
    have := hD 1 1
    simp only [mul_one, one_mul] at this
    linear_combination -this
  have ha : D2 (σ s) * σ t + σ s * D2 (σ t) = 0 := by
    rw [← h2, ← map_mul, hst, map_one, hone D2 h2]
  have hb : σ (D1 s) * σ t + σ s * σ (D1 t) = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, ← h1, hst, hone D1 h1, map_zero]
  have huv : σ s * σ t = 1 := by rw [← map_mul, hst, map_one]
  rw [hs] at ha
  linear_combination σ t * ha - σ t * hb + (σ (D1 t) - D2 (σ t)) * huv

variable {σ D1 D2} in
theorem intertwinesDerivationsAt_closed
    (hσ : ∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (σ f : MvPowerSeries (Fin 1) F) ≤
      polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F))
    {ε0 : ℝ} (hε : 0 ≤ ε0)
    (hb1 : ∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (D1 f : MvPowerSeries (Fin 1) F) ≤
      ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F))
    (hb2 : ∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (D2 f : MvPowerSeries (Fin 1) F) ≤
      ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F))
    {f : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))}
    (hf : ∀ δ : ℝ, 0 < δ → ∃ h, intertwinesDerivationsAt σ D1 D2 h ∧
      polyradiusGaussNorm (fun _ => (1 : ℝ)) ((f : MvPowerSeries (Fin 1) F) - (h : MvPowerSeries (Fin 1) F)) < δ) :
    intertwinesDerivationsAt σ D1 D2 f := by
  have hΔ : ∀ x : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)),
      ‖algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (tateGaussField F 1 (fun _ => (1 : ℝ)))
        (D2 (σ x) - σ (D1 x))‖ ≤ ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ)) (x : MvPowerSeries (Fin 1) F) := by
    intro x
    rw [map_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_algebraMap_tateGaussField_eq_gaussNorm]
      exact (hb2 _).trans (mul_le_mul_of_nonneg_left (hσ x) hε)
    · rw [norm_neg, norm_algebraMap_tateGaussField_eq_gaussNorm]
      exact (hσ _).trans (hb1 x)
  unfold intertwinesDerivationsAt
  rw [← sub_eq_zero]
  apply IsFractionRing.injective (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (tateGaussField F 1 (fun _ => (1 : ℝ)))
  rw [map_zero, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  by_contra hpos
  push Not at hpos
  set η := ‖algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (tateGaussField F 1 (fun _ => (1 : ℝ)))
    (D2 (σ f) - σ (D1 f))‖ with hη
  have hε1 : 0 < ε0 + 1 := by linarith
  obtain ⟨h, hh, hlt⟩ := hf (η / (ε0 + 1)) (div_pos hpos hε1)
  have e : D2 (σ f) - σ (D1 f) = D2 (σ (f - h)) - σ (D1 (f - h)) := by
    unfold intertwinesDerivationsAt at hh
    rw [map_sub, map_sub, map_sub, map_sub, hh]
    abel
  have h3 := hΔ (f - h)
  rw [← e, ← hη] at h3
  have h4 : polyradiusGaussNorm (fun _ => (1 : ℝ)) (((f - h : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))) :
      MvPowerSeries (Fin 1) F) < η / (ε0 + 1) := hlt
  have h5 : η ≤ ε0 * (η / (ε0 + 1)) := h3.trans (mul_le_mul_of_nonneg_left h4.le hε)
  have h6 : ε0 * (η / (ε0 + 1)) < η := by
    rw [mul_div_assoc', div_lt_iff₀ hε1]
    nlinarith
  linarith

variable {σ D1 D2} in
theorem derivation_comp_contraction_of_dense (h1 : ∀ a b, D1 (a * b) = D1 a * b + a * D1 b)
    (h2 : ∀ a b, D2 (a * b) = D2 a * b + a * D2 b)
    (hσ : ∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (σ f : MvPowerSeries (Fin 1) F) ≤
      polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F))
    {ε0 : ℝ} (hε : 0 ≤ ε0)
    (hb1 : ∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (D1 f : MvPowerSeries (Fin 1) F) ≤
      ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F))
    (hb2 : ∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (D2 f : MvPowerSeries (Fin 1) F) ≤
      ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F))
    (S : Set F) (hS : Dense S)
    (hC : ∀ a ∈ S, intertwinesDerivationsAt σ D1 D2 (tateConst (fun _ : Fin 1 => (1 : ℝ)) a))
    (x : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (hx : (x : MvPowerSeries (Fin 1) F) = MvPowerSeries.X 0)
    (hX : intertwinesDerivationsAt σ D1 D2 x) (f : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) : intertwinesDerivationsAt σ D1 D2 f := by
  have hconst : ∀ a, intertwinesDerivationsAt σ D1 D2 (tateConst (fun _ : Fin 1 => (1 : ℝ)) a) := by
    intro a
    refine intertwinesDerivationsAt_closed hσ hε hb1 hb2 fun δ hδ => ?_
    obtain ⟨b, hbS, hab⟩ := hS.exists_dist_lt a hδ
    refine ⟨tateConst _ b, hC b hbS, ?_⟩
    change polyradiusGaussNorm _ ((MvPowerSeries.C a : MvPowerSeries (Fin 1) F) - MvPowerSeries.C b) < δ
    rw [← map_sub, polyradiusGaussNorm_C, ← dist_eq_norm]
    exact hab
  have hpoly : ∀ p : MvPolynomial (Fin 1) F, ∃ hp : (p : MvPowerSeries (Fin 1) F) ∈
      polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)), intertwinesDerivationsAt σ D1 D2 ⟨p, hp⟩ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hm : ((MvPolynomial.C a : MvPolynomial (Fin 1) F) : MvPowerSeries (Fin 1) F) ∈
          polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := by
        rw [MvPolynomial.coe_C]; exact MvPowerSeries.isRestricted_C _ a
      refine ⟨hm, ?_⟩
      have : (⟨_, hm⟩ : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) = tateConst _ a :=
        Subtype.ext (MvPolynomial.coe_C a)
      rw [this]; exact hconst a
    | add p q hp hq =>
      obtain ⟨hpm, hpk⟩ := hp
      obtain ⟨hqm, hqk⟩ := hq
      have hm : ((p + q : MvPolynomial (Fin 1) F) : MvPowerSeries (Fin 1) F) ∈
          polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := by
        rw [MvPolynomial.coe_add]; exact add_mem hpm hqm
      refine ⟨hm, ?_⟩
      have : (⟨_, hm⟩ : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) = ⟨_, hpm⟩ + ⟨_, hqm⟩ :=
        Subtype.ext (MvPolynomial.coe_add p q)
      rw [this]; exact intertwinesDerivationsAt_add σ D1 D2 hpk hqk
    | mul_X p n hp =>
      obtain ⟨hpm, hpk⟩ := hp
      have hn : n = 0 := Subsingleton.elim n 0
      subst hn
      have hc : ((p * MvPolynomial.X 0 : MvPolynomial (Fin 1) F) : MvPowerSeries (Fin 1) F) =
          (p : MvPowerSeries (Fin 1) F) * x := by
        rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, hx]
      have hm : ((p * MvPolynomial.X 0 : MvPolynomial (Fin 1) F) : MvPowerSeries (Fin 1) F) ∈
          polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := by
        rw [hc]; exact mul_mem hpm x.2
      refine ⟨hm, ?_⟩
      have : (⟨_, hm⟩ : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) = ⟨_, hpm⟩ * x := Subtype.ext hc
      rw [this]; exact intertwinesDerivationsAt_mul σ D1 D2 h1 h2 hpk hX
  refine intertwinesDerivationsAt_closed hσ hε hb1 hb2 fun δ hδ => ?_
  obtain ⟨b, ⟨pb, hpb⟩, hlt⟩ := poly_approx f hδ
  obtain ⟨hm, hk⟩ := hpoly pb
  have : b = ⟨_, hm⟩ := Subtype.ext hpb
  exact ⟨b, this ▸ hk, hlt⟩

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
