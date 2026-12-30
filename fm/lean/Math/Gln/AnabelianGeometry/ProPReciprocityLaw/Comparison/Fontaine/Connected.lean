import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Torsion
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
open Matrix MumfordTateTateForms.LG Family Family.Varieties ProP.Count

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] (Φ : Raw K₀ n g) (ι : ℂ ≃+* ℂ_[p])
  (r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b) (y : Fin n → ℂ) (Z : LevelRing.Lin n g) {F : ThetaLaw ℂ_[p] g}
  (U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p])

structure IsConnectedPart {ε : ℕ → ℂ_[p]} (D : Torsion ε F) : Prop where
  gal : ∀ σ, Count.IsLocal ι σ → IsConjugate σ (Z y) (Z y) → (∀ j i, σ (r j i) = r j i) →
    ∀ s : D.T, ∃ t : D.T, t.1 = tate p (Z y) σ *ᵥ s.1 ∧
      ∀ m a, ι (σ (ι.symm (D.point m s a))) = D.point m t a
  commutator_mem : ∀ σ σ', Count.IsLocal ι σ → Count.IsLocal ι σ' → IsConjugate σ (Z y) (Z y) →
    IsConjugate σ' (Z y) (Z y) →
    ∀ v, (tate p (Z y) σ * tate p (Z y) σ' - tate p (Z y) σ' * tate p (Z y) σ) *ᵥ v ∈ D.T
  map : ∀ φ Q ψ, IsFormalMap Φ (ι : ℂ →+* ℂ_[p]) r y F U φ Q ψ → ∀ s : D.T, ∃ t : D.T,
    t.1 = φ.map (Int.cast : ℤ → ℤ_[p]) *ᵥ s.1 ∧ ∀ m a, D.point m t a = evalAt (D.point m s) (ψ a)
  conjugate : ∀ τ w F' U', IsInertial ι τ → IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r w Z →
    IsModel Φ (ι : ℂ →+* ℂ_[p]) r w F' U' → IsConjugate τ (Z y) (Z w) →
    ∃ ρ < 1, ∀ m t, ∃ x : Fin g → ℂ_[p], (∀ a, evalAt x (F'.log a) = 0) ∧
      ∀ a, ‖ι (τ (ι.symm (D.point m t a))) - x a‖ ≤ ρ

variable {Φ ι r y Z U}

theorem exists_isConnectedPart (h : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z)
    (hF : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U) :
    ∃ (ε : ℕ → ℂ_[p]) (D : Torsion ε F), IsRootSystem ε ∧ IsConnectedPart Φ ι r y Z U D := by
  have hy := h.integral.mem
  have hΩ : IsPeriodMatrix (Z y) := (h.std.sieg y hy).1
  have origin {σ w} {γ : Mx g ℤ_[p]} (hw : w ∈ Φ.T) (hγ : IsTateMatrix σ (Z y) (Z w) γ) :
      Takes Φ y w 0 0 σ := by
    simpa using takes_of_isTateMatrix (k := 0) h.std hy hw hγ labels_zero (m' := 0)
      (by simpa using labels_zero)
  refine ⟨_, connectedTorsion h hF, isRootSystem_weilRoot _ h.ne_two, ?_, ?_, ?_, ?_⟩
  · intro σ hσ conj fix s
    have hγ := isTateMatrix_tate p hΩ conj
    have hr (j i) : ‖ι (σ (r j i)) - ι (r j i)‖ ≤ 0 := by simp [fix]
    choose m hm formal using id s.2
    choose m' hm' using fun k => exists_labels k (tate p (Z y) σ *ᵥ s.1)
    have takes (k) := takes_of_isTateMatrix h.std hy hy hγ (hm k) (hm' k)
    refine ⟨⟨_, fun k => ⟨_, hm' k, (takes k).isFormal h hσ one_pos hr h (origin hy hγ) (formal k)⟩⟩,
      rfl, fun k a => Eq.symm ?_⟩
    change tatePoint _ _ _ _ _ _ _ = ι (σ (ι.symm (tatePoint _ _ _ _ _ s.1 _)))
    simpa [(hm k).tatePoint_eq h, (hm' k).tatePoint_eq h, formalPoint, sub_eq_zero] using
      ((takes k).congruent h hσ one_pos hr (formal k)).2.2 a
  · intro σ τ hσ hτ conj conj' v k
    have hγ := isTateMatrix_tate p hΩ conj
    have hδ := isTateMatrix_tate p hΩ conj'
    choose m hm using exists_labels (p := p) (κ := Fin (g + g)) k
    rw [sub_mulVec]
    refine ⟨_, (hm _).sub (hm _), ?_⟩
    rw [map_sub]
    exact isFormal_commutator h hσ hτ
      (takes_of_isTateMatrix h.std hy hy (isTateMatrix_mul hγ hδ) (hm v) (hm _))
      (takes_of_isTateMatrix h.std hy hy (isTateMatrix_mul hδ hγ) (hm v) (hm _))
  · intro φ Q ψ hψ s
    choose m hm formal using id s.2
    have image (k) := hψ.point _ (formal k)
    simp only [← divisionPoint_mulVec] at image
    refine ⟨⟨_, fun k => ⟨_, (hm k).mulVec φ, (image k).1⟩⟩, rfl, fun k a => ?_⟩
    change tatePoint _ _ _ _ _ _ _ = evalAt (tatePoint _ _ _ _ _ s.1) _
    rw [((hm k).mulVec φ).tatePoint_eq h, (hm k).tatePoint_eq h]
    exact (image k).2 a
  · intro τ w F' U' hτ h' hF' conj
    have hw := h'.integral.mem
    obtain ⟨γ, hγ⟩ := exists_isTateMatrix p hΩ (h.std.sieg w hw).1 conj
    obtain ⟨ρ, hρ, hr⟩ : ∃ ρ < 1, ∀ j i, ‖ι (τ (r j i)) - ι (r j i)‖ ≤ ρ := by
      have : Nonempty Φ.ι := ⟨Φ.o⟩
      obtain ⟨x, hx⟩ := Finite.exists_max fun x : _ × _ => ‖ι (τ (r x.1 x.2)) - ι (r x.1 x.2)‖
      exact ⟨_, hτ.2 _ (h.norm_const_le_one _), fun j i => hx (j, i)⟩
    refine ⟨ρ, hρ, fun k t => ?_⟩
    obtain ⟨m, hm, formal⟩ := t.2 k
    obtain ⟨m', hm'⟩ := exists_labels k (γ *ᵥ t.1)
    have takes := takes_of_isTateMatrix h.std hy hw hγ hm hm'
    refine ⟨_, log_divisionPoint h' hF' (NeZero.ne _)
      (takes.isFormal h hτ.1 hρ hr h' (origin hw hγ) formal), fun a => ?_⟩
    change ‖ι (τ (ι.symm (tatePoint _ _ _ _ _ t.1 _))) - _‖ ≤ ρ
    rw [norm_sub_rev, hm.tatePoint_eq h]
    simpa [formalPoint] using (takes.congruent h hτ.1 hρ hr formal).2.2 a

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
