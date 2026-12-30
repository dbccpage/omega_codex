import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.WeightDivisor
open Filter Topology IsLocalRing
namespace ArtinSoluble.L.Edge
open Iwasawa Chars
variable {p : ℕ} [Fact p.Prime] {α G Λ C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
  [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] (E : Edge p G) {x y : E.𝔸 Λ}

theorem lemma7_fraction {ι : Λ →+* C} (hι : IsPoint ι) (hi : Function.Injective ι) (hx : x.IsOver) (hy : y.IsOver) (h0 : x ≠ 0)
    (s : Finset α) (c : α → G →₀ C) (κ : α → C) (μ : G →ₜ* Multiplicative ℚ_[p]) (hℓ : ∀ i ∈ s, linForm (c i) E.ℓ ≠ 0)
    (hμ : ∀ i ∈ s, ∀ q : ℚ_[p], linForm (c i) μ ≠ algebraMap _ C q * linForm (c i) E.ℓ) {f : Chars G C → C} (hf : Hol f)
    (h : ∀ᶠ χ in E.near C, (∏ i ∈ s, (logForm (c i) χ + κ i)) * E.val ι y χ = f χ * E.val ι x χ) :
    ∃ g : Chars G C → C, Hol g ∧ (∃ M : ℝ, ∀ χ, ‖g χ‖ ≤ M) ∧ (∀ χ, f χ = (∏ i ∈ s, (logForm (c i) χ + κ i)) * g χ) ∧
      ∀ᶠ χ in E.near C, E.val ι y χ = g χ * E.val ι x χ := by
  classical
  obtain ⟨a, ha, sees, a0, M, hM⟩ := E.exists_lower (C := C) hι hi hx h0
  have ox := E.overFun_val (C := C) hι hx
  have oy := E.overFun_val (C := C) hι hy
  induction s using Finset.induction generalizing f with
  | empty =>
    simp only [Finset.prod_empty, one_mul] at h
    obtain ⟨⟨δ, a0⟩, N, hN⟩ := And.intro a0 oy.2
    refine ⟨f, hf, ⟨|M| * N / ‖a δ‖, fun χ => ?_⟩, by simp, h⟩
    rw [le_div_iff₀ (norm_pos_iff.2 a0), ← norm_mul]
    refine hf.norm_mul_le_of_mul ha (fun δ => (hf.mul (.const (a δ))).norm_le_of_along (E := E) ?_) χ δ
    filter_upwards [hM δ, (h.and hN).filter_mono (E.along_le δ)] with χ h k
    grw [← k.2, k.1, norm_mul, norm_mul, h, ← le_abs_self M, mul_left_comm]
  | insert i s n ih =>
    simp only [Finset.forall_mem_insert, Finset.prod_insert n] at hℓ hμ h ⊢
    obtain ⟨q, hq, e⟩ := hf.logForm_dvd (c i) (-κ i) fun χ₀ e => hf.eq_zero_of_weight E hℓ.1 hμ.1 ha sees a0 χ₀ fun δ ne => by
      filter_upwards [hM δ, h.filter_mono (E.along_le δ)] with χ h k l
      have : E.val ι x χ ≠ 0 := fun z => by simp [z, ne] at h
      simpa [l, e, this] using k
    have hw (i) := (hol_logForm p (c i)).add (.const (κ i))
    suffices k : ∀ᶠ χ in E.near C, (∏ i ∈ s, (logForm (c i) χ + κ i)) * E.val ι y χ - q χ * E.val ι x χ = 0 by
      obtain ⟨g, g1, g2, g3, g4⟩ := ih hℓ.2 hμ.2 hq (k.mono fun _ => sub_eq_zero.1)
      exact ⟨g, g1, g2, fun χ => by rw [e, g3]; ring, g4⟩
    refine ((((Hol.prod s fun i _ => hw i).holNear E).mul oy.1).sub ((hq.holNear E).mul ox.1)).eq_zero_of_mul ((hw i).holNear E)
      (not_eventually.1 fun k => hℓ.1 ?_) (h.mono fun χ h ne => mul_left_cancel₀ ne (by rw [e] at h; linear_combination h))
    have k := (hw i).eq_of_near (.const 0) k
    obtain ⟨χ, l⟩ := Chars.exists_char_padicLog_eq (p := p) (IrrationalWeightDivisor.cont C E.ℓ) (by simp)
    rw [← logForm_one (c i), ← add_right_cancel ((k χ).trans (k 1).symm)]
    simp only [logForm, linForm, l]

theorem lemma7 {ι : Λ →+* C} (hι : IsPoint ι) (hi : Function.Injective ι) (hx : x.IsOver)
    (s : Finset α) (c : α → G →₀ C) (κ : α → C) (μ : G →ₜ* Multiplicative ℚ_[p]) (hℓ : ∀ i ∈ s, linForm (c i) E.ℓ ≠ 0)
    (hμ : ∀ i ∈ s, ∀ q : ℚ_[p], linForm (c i) μ ≠ algebraMap _ C q * linForm (c i) E.ℓ) {f : Chars G C → C} (hf : Hol f)
    (h : ∀ᶠ χ in E.near C, (∏ i ∈ s, (logForm (c i) χ + κ i)) * E.val ι x χ = f χ) :
    ∃ a : Iwasawa Λ G, x = algebraMap _ _ a := by
  obtain _ | _ := subsingleton_or_nontrivial (E.𝔸 Λ)
  · exact ⟨0, Subsingleton.elim _ _⟩
  have v := E.val_one (C := C) hι
  obtain ⟨g, hg, -, -, k⟩ := E.lemma7_fraction (x := 1) hι hi (by simpa using Bdry.isOver_algebraMap (I := E.I Λ) (T := E.T Λ) 1) hx one_ne_zero
    s c κ μ hℓ hμ hf ((h.and v).mono fun χ h => by rw [h.1, h.2, mul_one])
  exact E.exists_measure_of_hol hι hi hx hg ((k.and v).mono fun χ h => by rw [h.1, h.2, mul_one])

end ArtinSoluble.L.Edge
