import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements

set_option autoImplicit false

noncomputable section
open Classical

namespace ArtinGaloisProofs.CellUniqueness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma exists_add_smul_sub_mem_of_mem_intrinsicInterior {C : Set E} {q v : E} (hq : q ∈ intrinsicInterior ℝ C) (hv : v ∈ C) :
    ∃ ε : ℝ, 0 < ε ∧ q + ε • (q - v) ∈ C := by
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hq
  have hvA : v ∈ affineSpan ℝ C := subset_affineSpan ℝ C hv
  have hmem : ∀ ε : ℝ, (y : E) + ε • ((y : E) - v) ∈ affineSpan ℝ C := by
    intro ε
    have hdir : ε • ((y : E) - v) ∈ (affineSpan ℝ C).direction :=
      (affineSpan ℝ C).direction.smul_mem ε (AffineSubspace.vsub_mem_direction y.2 hvA)
    have h := AffineSubspace.vadd_mem_of_mem_direction hdir y.2
    rw [vadd_eq_add, add_comm] at h
    exact h
  let g : ℝ → affineSpan ℝ C := fun ε => ⟨(y : E) + ε • ((y : E) - v), hmem ε⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    fun_prop
  have hg0 : g 0 = y := by
    apply Subtype.ext
    simp [g]
  have hnhds : g ⁻¹' interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) ∈ nhds (0 : ℝ) := by
    apply (isOpen_interior.preimage hg).mem_nhds
    rw [Set.mem_preimage, hg0]; exact hy
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨δ / 2, by positivity, ?_⟩
  have h1 : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have h2 := interior_subset (hball h1)
  exact h2

lemma hull_ge {F : Set E} (ℓ : E →L[ℝ] ℝ) (m : ℝ) (h : ∀ v ∈ F, m ≤ ℓ v) :
    ∀ z ∈ convexHull ℝ F, m ≤ ℓ z := by
  intro z hz
  have hc : Convex ℝ {w : E | m ≤ ℓ w} := convex_halfSpace_ge ℓ.toLinearMap.isLinear m
  exact convexHull_min (fun v hv => h v hv) hc hz

lemma hull_le {F : Set E} (ℓ : E →L[ℝ] ℝ) (m : ℝ) (h : ∀ v ∈ F, ℓ v ≤ m) :
    ∀ z ∈ convexHull ℝ F, ℓ z ≤ m := by
  intro z hz
  have hc : Convex ℝ {w : E | ℓ w ≤ m} := convex_halfSpace_le ℓ.toLinearMap.isLinear m
  exact convexHull_min (fun v hv => h v hv) hc hz

lemma eq_const_of_min_at_intrinsicInterior {C : Set E} (ℓ : E →L[ℝ] ℝ) (m : ℝ) (hC : ∀ z ∈ C, m ≤ ℓ z) {q : E}
    (hq : q ∈ intrinsicInterior ℝ C) (hqm : ℓ q = m) : ∀ v ∈ C, ℓ v = m := by
  intro v hv
  obtain ⟨ε, hε, hmem⟩ := exists_add_smul_sub_mem_of_mem_intrinsicInterior hq hv
  have h1 := hC _ hmem
  have h2 := hC v hv
  rw [map_add, map_smul, map_sub, hqm, smul_eq_mul] at h1
  have h3 : 0 ≤ ε * (m - ℓ v) := by linarith
  have h4 : 0 ≤ m - ℓ v := nonneg_of_mul_nonneg_right (by linarith) hε
  linarith

lemma cell_data {Ω S : Set E} {F : Finset E} (hF : F ∈ ArtinGalois.TFanR.argminCells Ω S) :
    ∃ (ℓ : E →L[ℝ] ℝ) (m : ℝ), (∀ x ∈ closure Ω, x ≠ 0 → 0 < ℓ x) ∧ (∀ s ∈ S, m ≤ ℓ s) ∧
      (∀ v ∈ F, ℓ v = m) ∧ (∀ s ∈ S, ℓ s = m → s ∈ F) ∧ (∀ v ∈ F, v ∈ S) := by
  obtain ⟨⟨a, ha⟩, ℓ, hpos, hFeq⟩ := hF
  have hmemF : ∀ v, v ∈ F ↔ v ∈ S ∧ ∀ t ∈ S, ℓ v ≤ ℓ t := by
    intro v
    have := congrArg (fun T : Set E => v ∈ T) hFeq
    simpa using this
  obtain ⟨haS, hamin⟩ := (hmemF a).1 ha
  refine ⟨ℓ, ℓ a, hpos, hamin, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨hvS, hvmin⟩ := (hmemF v).1 hv
    exact le_antisymm (hvmin a haS) (hamin v hvS)
  · intro s hs hsm
    refine (hmemF s).2 ⟨hs, fun t ht => ?_⟩
    rw [hsm]; exact hamin t ht
  · intro v hv
    exact ((hmemF v).1 hv).1

end ArtinGaloisProofs.CellUniqueness

open ArtinGaloisProofs.CellUniqueness in
theorem ArtinGalois.TFanR.koecherCellUnique_holds : ArtinGalois.TFanR.KoecherCellUnique := by
  unfold ArtinGalois.TFanR.KoecherCellUnique
  intro _ E _ _ _ Ω S hS x hx F₁ hF₁ F₂ hF₂ t₁ t₂ ht₁ ht₂ h₁ h₂
  obtain ⟨ℓ₁, m₁, hpos₁, hge₁, heq₁, hin₁, hsub₁⟩ := cell_data hF₁
  obtain ⟨ℓ₂, m₂, hpos₂, hge₂, heq₂, hin₂, hsub₂⟩ := cell_data hF₂
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hS.cone.2.2.2.1 hx
  have hxc : x ∈ closure Ω := subset_closure hx
  have hl₁ : 0 < ℓ₁ x := hpos₁ x hxc hx0
  have hl₂ : 0 < ℓ₂ x := hpos₂ x hxc hx0
  have hF₁F₁ : ∀ z ∈ convexHull ℝ (↑F₁ : Set E), ℓ₁ z = m₁ := by
    intro z hz
    exact le_antisymm (hull_le ℓ₁ m₁ (fun v hv => (heq₁ v hv).le) z hz)
      (hull_ge ℓ₁ m₁ (fun v hv => (heq₁ v hv).ge) z hz)
  have hF₂F₂ : ∀ z ∈ convexHull ℝ (↑F₂ : Set E), ℓ₂ z = m₂ := by
    intro z hz
    exact le_antisymm (hull_le ℓ₂ m₂ (fun v hv => (heq₂ v hv).le) z hz)
      (hull_ge ℓ₂ m₂ (fun v hv => (heq₂ v hv).ge) z hz)
  have hF₂F₁ : ∀ z ∈ convexHull ℝ (↑F₂ : Set E), m₁ ≤ ℓ₁ z :=
    hull_ge ℓ₁ m₁ (fun v hv => hge₁ v (hsub₂ v hv))
  have hF₁F₂ : ∀ z ∈ convexHull ℝ (↑F₁ : Set E), m₂ ≤ ℓ₂ z :=
    hull_ge ℓ₂ m₂ (fun v hv => hge₂ v (hsub₁ v hv))
  have hp₁ := intrinsicInterior_subset h₁
  have hp₂ := intrinsicInterior_subset h₂
  have e1 := hF₁F₁ _ hp₁
  have e2 := hF₂F₂ _ hp₂
  have e3 := hF₂F₁ _ hp₂
  have e4 := hF₁F₂ _ hp₁
  rw [map_smul, smul_eq_mul] at e1 e2 e3 e4
  have ht12 : t₁ ≤ t₂ := le_of_mul_le_mul_right (by linarith) hl₁
  have ht21 : t₂ ≤ t₁ := le_of_mul_le_mul_right (by linarith) hl₂
  have ht : t₁ = t₂ := le_antisymm ht12 ht21
  subst ht
  have hq₁ : ℓ₁ (t₁ • x) = m₁ := hF₁F₁ _ hp₁
  have hq₂ : ℓ₂ (t₁ • x) = m₂ := hF₂F₂ _ hp₂
  ext v
  constructor
  · intro hv
    have hvh : v ∈ convexHull ℝ (↑F₁ : Set E) := subset_convexHull ℝ _ hv
    have := eq_const_of_min_at_intrinsicInterior ℓ₂ m₂ hF₁F₂ h₁ hq₂ v hvh
    exact hin₂ v (hsub₁ v hv) this
  · intro hv
    have hvh : v ∈ convexHull ℝ (↑F₂ : Set E) := subset_convexHull ℝ _ hv
    have := eq_const_of_min_at_intrinsicInterior ℓ₁ m₁ hF₂F₁ h₂ hq₁ v hvh
    exact hin₁ v (hsub₂ v hv) this
