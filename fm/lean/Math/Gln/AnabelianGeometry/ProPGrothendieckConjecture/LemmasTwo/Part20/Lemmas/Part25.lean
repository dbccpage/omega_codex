import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeavesPreserved.Sl2Triple

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.IR Multiplicative MvPowerSeries AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
  (p2 : p ≠ 2) (hQ : ProP p Q) (uv : IsUniversalSurfaceCharacter x χ) {D A : Subgroup Q} {𝓐 : Set (Subgroup Q)} (hA : A ∈ 𝓐) {c c' : O →* O} (cc : Continuous c) (inv : ∀ y, c (c' y) = y) {σ : SurfacePowerSeriesRing p h →+* SurfacePowerSeriesRing p h} (cσ : Continuous σ) (hσ : ∀ y, σ (χ (c y)) = χ y)
  (st₁ : ∀ w ∈ MemberwiseBoundingCocycles χ {D}, σ ∘ w ∘ c ∈ MemberwiseBoundingCocycles χ {D}) (st₂ : ∀ w ∈ MemberwiseBoundingCocycles χ 𝓐, σ ∘ w ∘ c ∈ MemberwiseBoundingCocycles χ 𝓐) {z : O} (zD : z.1 ∈ D) (zA : z.1 ∈ A) (S : Finset O) (mv : ∀ C ∈ ContinuousTwistedCocycles χ, ∃ a ∈ MemberwiseBoundingCocycles χ {D}, (∏ y ∈ S, (χ y - 1)) • C - a ∈ MemberwiseBoundingCocycles χ 𝓐)
include p2 hQ uv hA cc inv cσ hσ st₁ st₂ zD zA mv
theorem cocycle_apply_eq_zero_off_walls {y₁ y₂ : O} (h₁ : y₁.1 ∈ D) (h₂ : y₂.1 ∈ A) {ψ : O →* ℂ_[p]} (cψ : Continuous ψ) (ψz : ψ (c z) = 1) (ψ₁ : ψ (c y₁) ≠ 1) (ψ₂ : ψ (c y₂) ≠ 1) (ψS : ∀ y ∈ S, ψ y ≠ 1) {c₀ : O → ℂ_[p]} (m₀ : c₀ ∈ ContinuousTwistedCocycles ψ) :
    c₀ (c z) = 0 := by
  obtain ⟨E, hE⟩ := VirtuallySolubleAction.exists_evaluation_universalCharacter (VirtuallySolubleAction.ub_of_uv hQ uv)
  obtain ⟨e1, e2⟩ := hE (ψ.comp c) (cψ.comp cc)
  generalize E (ψ.comp c) = ε at e1 e2
  have hev : ∀ y, (ε.comp σ) (χ y) = ψ y := fun y => by
    have := e2 (c' y)
    rwa [← hσ, inv, MonoidHom.comp_apply, inv] at this
  have eψ : (ε.comp σ).toMonoidHom.comp χ = ψ := MonoidHom.ext hev
  have gen : ∀ {𝓑 : Set (Subgroup Q)} {B : Subgroup Q}, B ∈ 𝓑 → (∀ w ∈ MemberwiseBoundingCocycles χ 𝓑, σ ∘ w ∘ c ∈ MemberwiseBoundingCocycles χ 𝓑) → ∀ {y : O}, y.1 ∈ B → z.1 ∈ B → ψ (c y) ≠ 1 → ∀ w ∈ MemberwiseBoundingCocycles χ 𝓑, ε (σ (w (c z))) = 0 := fun hB st y hy zB n w hw => by
    have := congrArg ε ((st w hw).2 _ hB y z hy zB)
    simp only [Function.comp_apply, map_mul, map_sub, map_one, e2, MonoidHom.comp_apply, ψz, sub_self, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (sub_ne_zero.2 n)
  have ce : Continuous ⇑(ε.comp σ) := by rw [RingHom.coe_comp]; exact e1.comp cσ
  rw [← eψ, (VirtuallySolubleAction.cocycles_eq_g3Z_and_finrank p2 hQ uv ce (by rw [eψ]; exact fun o => ψ₁ (by rw [o]; rfl))).1] at m₀
  refine (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (c z) : (O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]))).2 ?_ m₀
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨a, ha, hb⟩ := mv C hC
  have k2 := gen hA st₂ h₂ zA ψ₂ _ hb
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sub, gen (Set.mem_singleton D) st₁ h₁ zD ψ₁ a ha, sub_zero, map_mul, map_mul] at k2
  refine (mul_eq_zero.1 k2).resolve_left ?_
  rw [← RingHom.comp_apply, map_prod]
  exact Finset.prod_ne_zero_iff.2 fun y hy => by rw [map_sub, map_one, hev]; exact sub_ne_zero.2 (ψS y hy)
theorem exists_mem_wallOfElement_image (cc' : Continuous c') (inv' : ∀ y, c' (c y) = y) (nz : χ z ≠ 1)
    (rk : ∀ B, B = D ∨ B = A → ∃ (l m : O →* Multiplicative ℤ_[p]) (y y' : O), Continuous l ∧ Continuous m ∧ y.1 ∈ B ∧ y'.1 ∈ B ∧ (l y).toAdd * (m y').toAdd ≠ (l y').toAdd * (m y).toAdd)
    (wl : ∀ z : O, χ z ≠ 1 → VirtuallySolubleAction.HoldsOffFinitelyManyWalls (wallOfElement χ z) 1 fun ψ : O →* ℂ_[p] => ∃ c ∈ ContinuousTwistedCocycles ψ, c z ≠ 0) : ∃ y ∈ S, y ∈ wallOfElement χ (c z) := by
  classical
  by_contra! H
  have u := VirtuallySolubleAction.ub_of_uv hQ uv
  have := u.1
  have n' : χ (c z) ≠ 1 := fun o => nz (by rw [← hσ z, o, map_one])
  have pick : ∀ B, B = D ∨ B = A → ∃ y : O, y.1 ∈ B ∧ c y ∉ wallOfElement χ (c z) := fun B hB => by
    obtain ⟨l, m, y, y', cl, cm, hy, hy', d⟩ := rk B hB
    by_contra! K
    have := padic_hom_dependent_of_mem_wallOfElement u.2.2.1 uv.2.1 u n' (K y hy) (K y' hy') (l := l.comp c') (m := m.comp c') (cl.comp cc') (cm.comp cc')
    simp only [MonoidHom.comp_apply, inv'] at this
    exact d this
  obtain ⟨y₁, h₁, n₁⟩ := pick D (.inl rfl)
  obtain ⟨y₂, h₂, n₂⟩ := pick A (.inr rfl)
  obtain ⟨S', s1, s2⟩ := wl (c z) n'
  obtain ⟨ψ, mψ, hb, hs⟩ := VirtuallySolubleAction.exists_of_holdsOffFinitelyManyWalls (wallOfElement_cut_out_by_padic_homs u.2.2.1 uv.2.1 u n') (R := fun ψ => (∀ b ∈ wallOfElement χ (c z), ψ b = 1) ∧ ∀ y ∈ S' ∪ S ∪ {c y₁, c y₂}, ψ y ≠ 1)
    ⟨S' ∪ S ∪ {c y₁, c y₂}, fun y hy => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with (hy | hy) | rfl | rfl
      exacts [s1 y hy, H y hy, n₁, n₂], fun ψ _ a b => ⟨fun y hy => by simpa using a y hy, b⟩⟩
  obtain ⟨c₀, m₀, ne⟩ := s2 ψ mψ (fun b hb' => by simpa using hb b hb') fun y hy => hs y (by simp [hy])
  exact ne (cocycle_apply_eq_zero_off_walls p2 hQ uv hA cc inv cσ hσ st₁ st₂ zD zA S mv h₁ h₂ mψ.continuous (hb _ (self_mem_wallOfElement χ _)) (hs _ (by simp)) (hs _ (by simp)) (fun y hy => hs y (by simp [hy])) m₀)
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
