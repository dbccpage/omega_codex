import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.RestrictionNormBounds.Scaling

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.UltrametricPolydiscs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G}

theorem scale_down (hall : DiscAll S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) :
    ∀ k : ℕ, ∀ x ∈ S.A (n + k) ⊤, ∃ y ∈ S.A n ⊤,
      ainfExpMap S y = scale ((p : Cp) ^ k) (ainfExpMap S x) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact ⟨x, hx, by rw [pow_zero, powerSeries_scale_one]⟩
  | succ k ih =>
    intro x hx
    have hTk : S.T ⊆ (S.lat (n + k) : Set (padicRationalSpace p S.h)) :=
      fun a ha => S.lat_mono (Nat.le_add_right n k) (hT ha)
    obtain ⟨y', hy', hye'⟩ := (hall (n + k) hTk).2.1 x (by rwa [← Nat.add_assoc] at hx)
    obtain ⟨y, hy, hye⟩ := ih y' hy'
    refine ⟨y, hy, ?_⟩
    rw [hye, hye', powerSeries_scale_scale, ← pow_succ']

theorem exists_series_subst_eq_scale (hall : DiscAll S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {Z Z' : Fin S.g → S.PS} (hZc : ∀ i, constantCoeff (Z i) = 0)
    (hZ'c : ∀ i, constantCoeff (Z' i) = 0)
    (hrep : ∀ x ∈ S.A n ⊤, ∃ f : S.PS, IsInUnitTateAlgebra f ∧ ainfExpMap S x = subst Z f)
    (hnorm : ∀ x ∈ S.A n ⊤, ∀ f : S.PS, IsInUnitTateAlgebra f → ainfExpMap S x = subst Z f → S.snorm x = gn f)
    (hsurj' : ∀ f : S.PS, IsInUnitTateAlgebra f → ∃ x ∈ S.A (n + S.g) ⊤, ainfExpMap S x = subst Z' f)
    (hnorm' : ∀ x ∈ S.A (n + S.g) ⊤, ∀ f : S.PS, IsInUnitTateAlgebra f → ainfExpMap S x = subst Z' f →
      S.snorm x = gn f)
    (hsm' : ∀ i : Fin S.g, ∃ f : S.PS, IsInUnitTateAlgebra f ∧ gn f < 1 ∧ subst Z' f = scale ((p : Cp) ^ S.g) (Z' i))
    (i : Fin S.g) :
    ∃ ω : S.PS, IsInUnitTateAlgebra ω ∧ gn ω < 1 ∧ constantCoeff ω = 0 ∧
      subst Z ω = scale ((p : Cp) ^ S.g) (Z' i) := by
  obtain ⟨x, hx, hxe⟩ := hsurj' (X i) (restrictedSeries_X_fin i)
  rw [subst_X (hasSubst_of_constantCoeff_zero hZ'c)] at hxe
  obtain ⟨y, hy, hye⟩ := scale_down hall hT S.g x hx
  rw [hxe] at hye
  obtain ⟨f, hfR, hfn, hfe⟩ := hsm' i
  have hsy : S.snorm y = gn f :=
    hnorm' y (S.A_mono (Nat.le_add_right n S.g) ⊤ hy) f hfR (hye.trans hfe.symm)
  obtain ⟨ω, hωR, hωe⟩ := hrep y hy
  have hgω : S.snorm y = gn ω := hnorm y hy ω hωR hωe
  refine ⟨ω, hωR, by rw [← hgω, hsy]; exact hfn, ?_, hωe.symm.trans hye⟩
  rw [← const_subst hZc ω, ← hωe, hye, const_scale, hZ'c i]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
