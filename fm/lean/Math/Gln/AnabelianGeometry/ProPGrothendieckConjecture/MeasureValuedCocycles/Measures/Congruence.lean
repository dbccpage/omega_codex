import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative

private theorem gr_cong {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {A : FreePair₂ p P} (Λ : Fil A) {j : ℕ} {r f : P}
    (hr : r ∈ Λ.F (j + 1)) (hf : f ∈ Λ.F j) : r * f ∈ Λ.F j ∧ ∀ k φ, Λ.pr j (r * f) k φ = Λ.pr j f k φ := by
  refine ⟨mul_mem (Λ.anti j hr) hf, fun k φ => ?_⟩
  rw [Λ.mul j k φ r (Λ.anti j hr) f hf, (Λ.ker j r (Λ.anti j hr)).1 hr, zero_add]

theorem measure_filtered_group_exists_of_lemmas : FreePairFiltrationExists → NormalisedAutomorphismLemma → NormalisedAutomorphismSubgroup → NormalisedAutomorphismFiltration → MeasureFilteredGroupExists := by
  intro hFL hBI hBS hBT p _ P _ _ _ A B hB
  obtain ⟨Λ⟩ := hFL p P A
  obtain ⟨-, hmul, hen⟩ := hBS p P A
  have uq : ∀ b f f', A.IsNormalisedAutomorphism b f → A.IsNormalisedAutomorphism b f' → f = f' := fun b f f' h h' =>
    (hBI p P A b.1 b.2 1 f f' h (by simpa using h')).2
  choose fb hfb using fun b : B => (hB b.1).1 b.2
  have coc : ∀ b b' : B, fb (b * b') = b.1.1 (fb b') * fb b := fun b b' =>
    uq _ _ _ (hfb _) (hmul _ _ _ _ (hfb b) (hfb b'))
  have f1 : fb 1 = 1 := by simpa using (coc 1 1).symm
  have fN : ∀ b, fb b ∈ A.N := fun b => (hfb b).2.1
  have en := fun (b : B) => Λ.en _ _ _ (hen _ _ (hfb b))
  have bt : ∀ j (b : B), b.1.2 = 1 → fb b ∈ Λ.F j → ∀ g, g⁻¹ * b.1.1 g ∈ Λ.F (j + 1) := fun j b h1 h2 =>
    (hBT p P A Λ j).1 b.1.1 (fb b) (by rw [← h1]; exact hfb b) h2
  let F : ℕ → Subgroup B := fun j =>
    { carrier := {b | b.1.2 = 1 ∧ fb b ∈ Λ.F j}
      one_mem' := ⟨rfl, by rw [f1]; exact one_mem _⟩
      mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by rw [coc]; exact mul_mem (en a j _ hb.2).1 ha.2⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], by
        have h := coc a⁻¹ a
        rw [inv_mul_cancel, f1] at h
        rw [eq_inv_of_mul_eq_one_right h.symm]
        exact inv_mem (en a⁻¹ j _ ha.2).1⟩ }
  have key : ∀ (σ : B) j, ∀ b ∈ F j, ∃ r ∈ Λ.F (j + 1), fb (σ * b * σ⁻¹) = σ.1.1 (r * fb b) := by
    intro σ j b hb
    have h := coc σ σ⁻¹
    rw [mul_inv_cancel, f1] at h
    refine ⟨(fb σ⁻¹ * ((fb σ⁻¹)⁻¹ * b.1.1 (fb σ⁻¹)) * (fb σ⁻¹)⁻¹) * (fb σ⁻¹ * fb b * (fb σ⁻¹)⁻¹ * (fb b)⁻¹),
      mul_mem ((Λ.no _).conj_mem _ (bt j b hb.1 hb.2 _) _) (Λ.comm j _ (fN _) _ hb.2), ?_⟩
    rw [coc, coc, eq_inv_of_mul_eq_one_right h.symm]
    simp [mul_assoc]
  refine ⟨{ F := F
            pr := fun j b => Λ.pr j (fb b)
            one := ?_
            anti := fun j b hb => ⟨hb.1, Λ.anti j hb.2⟩
            no := fun j => ⟨fun b hb σ => ⟨by simp [hb.1], ?_⟩⟩
            sep := ?_
            mul := ?_
            ms := fun j b hb => Λ.ms j _ hb.2
            ker := fun j b hb => ⟨fun h => (Λ.ker j _ hb.2).1 h.2, fun h => ⟨hb.1, (Λ.ker j _ hb.2).2 h⟩⟩
            cj := ?_
            co := fun j b hb => (hBT p P A Λ j).2 _ hb.2 (hfb b).2.2.1 }, ?_⟩
  · ext b
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [Λ.one]; exact fN b⟩⟩
  · obtain ⟨r, hr, h⟩ := key σ j b hb
    rw [h]
    exact (en σ j _ (gr_cong Λ hr hb.2).1).1
  · intro b hb
    have h0 : fb b = 1 := Λ.sep _ fun j => (hb j).2
    have h1 : b.1.2 = 1 := (hb 0).1
    obtain ⟨hc, -, -, hx, hy⟩ := hfb b
    have := continuous_hom_ext_of_topological_generators A.gen b.1.1.toMonoidHom (MonoidHom.id P) hc continuous_id (by
      rintro a (rfl | rfl)
      · simpa [h1] using hx 1
      · simpa [h1, h0] using hy 1)
    exact Subtype.ext (Prod.ext (MulEquiv.ext fun g => DFunLike.congr_fun this g) h1)
  · intro j k φ a ha b hb
    have h := (gr_cong Λ ((Λ.no _).conj_mem _ (bt j a ha.1 ha.2 (fb b)) (fb b)) hb.2).2 k φ
    have e : fb b * ((fb b)⁻¹ * a.1.1 (fb b)) * (fb b)⁻¹ * fb b = a.1.1 (fb b) := by group
    rw [e] at h
    change Λ.pr j (fb (a * b)) k φ = Λ.pr j (fb a) k φ + Λ.pr j (fb b) k φ
    rw [coc, Λ.mul j k φ (a.1.1 (fb b)) (en a j _ hb.2).1 _ ha.2, h, add_comm]
  · intro σ j b hb k φ ψ hT
    obtain ⟨r, hr, h⟩ := key σ j b hb
    change Λ.pr j (fb (σ * b * σ⁻¹)) k φ = Λ.pr j (fb b) k ψ
    rw [h, ← (gr_cong Λ hr hb.2).2 k ψ]
    exact (en σ j _ (gr_cong Λ hr hb.2).1).2 k φ ψ hT
  · intro j k φ
    refine ⟨_, Λ.lc j k φ, fun b b' f f' h h' hc => ?_⟩
    have e := coc (b' * b⁻¹) b
    rw [inv_mul_cancel_right] at e
    rw [uq _ _ _ h (hfb b), uq _ _ _ h' (hfb b'), e, ← mul_assoc]
    exact ((gr_cong Λ (bt j _ hc.1 hc.2 _) hc.2).2 k φ).symm
end ProPGrothendieck.MeasureValuedCocycles
