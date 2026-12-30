import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.Averaging
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ G V} (hs : Smooth π)
structure Ch (G : Type) [Group G] [TopologicalSpace G] where
  s : G
  X : ℤ → Subgroup G
  ss : s * s = 1
  cpt : ∀ j, IsCompact (X j : Set G)
  mono : Monotone X
  m : ℤ → ℕ
  m0 : ∀ j, m j ≠ 0
  ind : ∀ j, (X j).relIndex (X (j + 1)) = m j
  Vo : ℤ → ℂ
  hV : ∀ j, Vo (j + 1) = m j * Vo j
  small : ∀ U ∈ 𝓝 (1 : G), ∃ j, ∀ x ∈ X j, s * x * s ∈ U
namespace Ch
variable (c : Ch G) (L : V →ₗ[ℂ] ℂ) (ξ : ℂ)
def Dec (π : Representation ℂ G V) : Prop := ∀ j, ∀ u ∈ c.X j, u ∉ c.X (j - 1) →
  ∃ u' ∈ c.X (-j), ∀ y, L (π (c.s * u) y) = ξ ^ j * L (π (c.s * u' * c.s) y)
def Far (π : Representation ℂ G V) (y : V) (j : ℤ) : Prop := ∀ x ∈ c.X (-(j + 1)), π (c.s * x * c.s) y = y
theorem Far.mono {c : Ch G} {y : V} {i j} (h : c.Far π y i) (l : i ≤ j) : c.Far π y j :=
  fun x hx => h x (c.mono (by omega) hx)
include hs in
theorem far (y : V) : ∃ j, c.Far π y j :=
  let ⟨j, h⟩ := c.small _ ((hs y).mem_nhds (by simp)); ⟨-j - 1, fun x hx => h x (by simpa using hx)⟩
def I (j : ℤ) : V →ₗ[ℂ] ℂ := L ∘ₗ π c.s ∘ₗ ej hs (c.cpt j)
theorem I_apply (j y) : c.I hs L j y = L (π c.s (ej hs (c.cpt j) y)) := rfl
variable {L ξ}
theorem shell (d : c.Dec L ξ π) {y j} (f : c.Far π y j) :
    (c.m j : ℂ) * c.I hs L (j + 1) y = c.I hs L j y + (c.m j - 1) * (ξ ^ (j + 1) * L y) := by
  have e : ej hs (c.cpt (j + 1)) (ej hs (c.cpt j) y) = ej hs (c.cpt (j + 1)) y :=
    master hs (c.cpt j) _ y fun x hx => ej_apply_translate hs _ (c.mono (by omega) hx) y
  have k : ∀ u ∈ c.X (j + 1), u ∉ c.X j → L (π c.s (π u y)) = ξ ^ (j + 1) * L y := fun u a b => by
    obtain ⟨u', h, e⟩ := d (j + 1) u a (by simpa using b)
    rw [← pi_mul, e, f u' h]
  have := UnitaryLift.UnitaryCasselmanShalika₂.avg hs (c.cpt (j + 1)) (c.X j) (c.ind j ▸ c.m0 j) (L ∘ₗ π c.s) (ej hs (c.cpt j) y)
    (A := c.I hs L j y) (B := ξ ^ (j + 1) * L y) (fun u _ h => by rw [ej_mem_fx hs (c.cpt j) y u h]; rfl) fun u a b => by
      have := master hs (c.cpt j) (L ∘ₗ π c.s ∘ₗ π u) y fun x hx => by
        simp only [LinearMap.comp_apply]
        rw [k u a b, ← pi_mul u x, k _ (mul_mem a (c.mono (by omega) hx)) fun h => b (by simpa using mul_mem h (inv_mem hx))]
      exact this.trans (k u a b)
  rw [c.ind, e] at this
  simpa [I_apply] using this
variable {u : ℂ} {R : ℤ → ℂ}
theorem exL (d : c.Dec L ξ π) (hR : ∀ j, u * (c.Vo j * ((c.m j - 1) * ξ ^ (j + 1))) = R j - R (j + 1)) :
    ∃ L' : V →ₗ[ℂ] ℂ, ∀ y j, c.Far π y j → L' y = u * c.Vo j * c.I hs L j y + R j * L y := by
  let F : ℤ → V →ₗ[ℂ] ℂ := fun j => (u * c.Vo j) • c.I hs L j + R j • L
  have hF : ∀ j y, F j y = u * c.Vo j * c.I hs L j y + R j * L y := fun _ _ => rfl
  have k : ∀ y i, c.Far π y i → ∀ j, i ≤ j → F j y = F i y := fun y i h j l => by
    induction j, l using Int.leInduction with
    | base => rfl
    | succ j l ih =>
      rw [← ih, hF, hF, c.hV]
      linear_combination u * c.Vo j * c.shell hs d (h.mono l) + L y * hR j
  have k2 : ∀ y i j, c.Far π y i → c.Far π y j → F i y = F j y := fun y i j a b =>
    (k y i a _ (le_max_left i j)).symm.trans (k y j b _ (le_max_right i j))
  choose j0 h0 using c.far hs
  refine ⟨⟨⟨fun y => F (j0 y) y, fun x y => ?_⟩, fun a y => ?_⟩, fun y j h => k2 y _ _ (h0 y) h⟩
  · have a := (h0 x).mono (le_max_left _ (j0 y))
    have b := (h0 y).mono (le_max_right (j0 x) _)
    rw [k2 x _ _ (h0 x) a, k2 y _ _ (h0 y) b, ← map_add]
    exact k2 _ _ _ (h0 _) fun z hz => by rw [map_add, a z hz, b z hz]
  · exact (k2 (a • y) (j0 (a • y)) (j0 y) (h0 _) fun z hz => by rw [map_smul, h0 y z hz]).trans (map_smul (F (j0 y)) a y)
variable {L' : V →ₗ[ℂ] ℂ} (H : ∀ y j, c.Far π y j → L' y = u * c.Vo j * c.I hs L j y + R j * L y)
include H
theorem inv_X {x j} (hx : x ∈ c.X j) (h : ∀ y, L (π x y) = L y) (y) : L' (π x y) = L' y := by
  obtain ⟨a, ha⟩ := c.far hs y
  obtain ⟨b, hb⟩ := c.far hs (π x y)
  rw [H _ (max j (max a b)) (ha.mono (by omega)), H _ (max j (max a b)) (hb.mono (by omega)), h, I_apply,
    ej_apply_translate hs _ (c.mono (by omega) hx), I_apply]
theorem intertwinedFunctional_equivariant {t : G} {e : ℤ} {χ χ' χ'' : ℂ}
    (hc : ∀ j, ∀ x ∈ c.X j, t⁻¹ * x * t ∈ c.X (j + e)) (hc' : ∀ j, ∀ x ∈ c.X (j + e), t * x * t⁻¹ ∈ c.X j)
    (h1 : ∀ y, L (π t y) = χ * L y) (h2 : ∀ y, L (π c.s (π t y)) = χ' * L (π c.s y))
    (h3 : ∀ j, c.Vo j * χ' = χ'' * c.Vo (j + e)) (h4 : ∀ j, R j * χ = χ'' * R (j + e)) (y) :
    L' (π t y) = χ'' * L' y := by
  obtain ⟨a, ha⟩ := c.far hs y
  obtain ⟨b, hb⟩ := c.far hs (π t y)
  have k : ∀ j, ej hs (c.cpt j) (π t y) = π t (ej hs (c.cpt (j + e)) y) := fun j =>
    ej_eq_of_mem_fx_of_sub_mem_cv hs _ (fun x hx => by
      rw [← pi_mul, show x * t = t * (t⁻¹ * x * t) by group, pi_mul, ej_mem_fx hs _ y _ (hc j x hx)])
      (by rw [← map_sub]; exact action_mem_coinvariantsKer_of_conj (hc' j) (ej_sub_mem_cv hs _ y))
  rw [H _ (max b (a - e)) (hb.mono (by omega)), H y (max b (a - e) + e) (ha.mono (by omega)), h1, I_apply, k, h2,
    I_apply]
  linear_combination u * L (π c.s (ej hs (c.cpt (max b (a - e) + e)) y)) * h3 _ + L y * h4 _
theorem inv_N {n : G} (h1 : ∀ y, L (π n y) = L y)
    (h2 : ∀ j, ∀ x ∈ c.X j, ∀ y, L (π (c.s * (x * n * x⁻¹) * c.s) y) = L y) (y) : L' (π n y) = L' y := by
  obtain ⟨a, ha⟩ := c.far hs y
  obtain ⟨b, hb⟩ := c.far hs (π n y)
  rw [H _ (max a b) (ha.mono (by omega)), H _ (max a b) (hb.mono (by omega)), h1]
  congr 2
  generalize max a b = j
  have k : ∀ x ∈ c.X j, ∀ y, L (π c.s (π x (π n y))) = L (π c.s (π x y)) := fun x hx y => by
    rw [← h2 j x hx (π c.s (π x y))]; simp only [← pi_mul]; congr 2
    rw [mul_assoc (c.s * _), ← mul_assoc c.s c.s, c.ss]; group
  have k1 : L (π c.s (π n y - y)) = 0 := by simpa [sub_eq_zero] using k 1 (one_mem _) y
  have := master hs (c.cpt j) (L ∘ₗ π c.s) (π n y - y) fun x hx => by
    simp only [LinearMap.comp_apply, k1]; simp [k x hx]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, k1, map_sub, map_sub, map_sub, sub_eq_zero] at this
  exact this
theorem zero {y : V} (f : c.Far π y 0) (h0 : L y = 0) (h : ∀ x ∈ c.X 0, L (π c.s (π x y)) = 0) : L' y = 0 := by
  have k := h 1 (one_mem _)
  rw [map_one, Module.End.one_apply] at k
  have := master hs (c.cpt 0) (L ∘ₗ π c.s) y fun x hx => by simp only [LinearMap.comp_apply, k, h x hx]
  rw [H y 0 f, h0, I_apply, show L (π c.s (ej hs (c.cpt 0) y)) = _ from this, LinearMap.comp_apply, k]; simp
theorem fixed {y : V} (f : c.Far π y 0) (h : ∀ x ∈ c.X 0, π x y = y) :
    L' y = u * c.Vo 0 * L (π c.s y) + R 0 * L y := by rw [H y 0 f, I_apply, ej_eq_self_of_mem_fx hs _ h]
end Ch
end UnitaryBaseChange.SphericalIntertwinerFunctionals
