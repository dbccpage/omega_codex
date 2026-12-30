import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.Basic

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def isWeakLevelDecomposition (N : leafBundle S L Y) (μ : ℝ) (X : Finset Cp)
    (F : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ congrModDisc S μ x y) ∧
  (∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X,
      (∀ i j, F x r i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ F x r * F x r = F x r ∧
      N.B.e r * F x r = F x r ∧ F x r * N.B.e r = F x r ∧
      (∀ y ∈ X, y ≠ x → F x r * F y r = 0) ∧
      (∀ w ∈ subbundleSections N (F x r) r, N.B.na w ∈ subbundleSections N (F x r) r)) ∧
  (∀ r ∈ admissibleNormRadii Cp p, ∀ r' ∈ admissibleNormRadii Cp p, r' ≤ r → ∀ x ∈ X,
      F x r * F x r' = F x r' ∧ F x r' * F x r = F x r) ∧
  (∀ r ∈ admissibleNormRadii Cp p, ∑ x ∈ X, F x r = N.B.e r) ∧
  (∀ x ∈ X, ∀ y : Cp, congrModDisc S μ y x → ∀ r ∈ admissibleNormRadii Cp p,
      imageGeneratedBy N (F x r) r (sectionGrowthLe N r y μ)) ∧
  (∀ σ : N.H, ∀ x ∈ X, (∃ r ∈ admissibleNormRadii Cp p, F x r ≠ 0) → ∃ x' ∈ X,
      congrModDisc S μ (chiTwistedAction S σ x) x' ∧
      ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ subbundleSections N (F x r) r, N.B.ρ σ w ∈ subbundleSections N (F x' r) r)

def hasWeakLevelTower (N : leafBundle S L Y) : Prop :=
  ∃ (μ : ℕ → ℝ) (X : ℕ → Finset Cp)
    (F : ℕ → Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)),
    (∀ j, 0 < μ j) ∧ Antitone μ ∧ Filter.Tendsto μ Filter.atTop (nhds 0) ∧
    (∀ j, isWeakLevelDecomposition N (μ j) (X j) (F j)) ∧
    (∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j,
      F j x r = ∑ x' ∈ (X (j + 1)).filter (fun x' => congrModDisc S (μ j) x' x), F (j + 1) x' r)

theorem eq_zero_of_compatible_of_eq_zero {n g : ℕ} {F : ℝ → Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) Cp)} {A : Set ℝ}
    (hc : ∀ r ∈ A, ∀ r' ∈ A, r' ≤ r → F r * F r' = F r' ∧ F r' * F r = F r)
    {r r' : ℝ} (hr : r ∈ A) (hr' : r' ∈ A) : F r = 0 → F r' = 0 := by
  intro h
  rcases le_total r' r with hle | hle
  · rw [← (hc r hr r' hr' hle).1, h, zero_mul]
  · rw [← (hc r' hr' r hr hle).2, h, zero_mul]

theorem img_ne (N : leafBundle S L Y) {r : ℝ}
    {E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}
    (hm : ∀ i j, E i j ∈ tateAlgebraEqualRadius Cp S.g r) (hidem : E * E = E) (he : N.B.e r * E = E) (hne : E ≠ 0) :
    ∃ v ∈ subbundleSections N E r, v ≠ 0 := by
  have hex : ∃ i k, E i k ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext fun i k => by simpa using h i k)
  obtain ⟨i, k, hik⟩ := hex
  let v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp := fun i' => E i' k
  have hcol : ∀ M : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp),
      M.mulVec v = fun i' => (M * E) i' k := fun M => by
    funext i'
    rfl
  refine ⟨v, ⟨⟨fun i' => hm i' k, by rw [hcol, he]⟩, by rw [hcol, hidem]⟩, fun h => hik ?_⟩
  simpa using congrFun h i

theorem section_eq_zero_of_action_eq_zero (N : leafBundle S L Y) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) (σ : N.H)
    {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hv : v ∈ idempotentBundleSections (N.B.e r) r)
    (h : N.B.ρ σ v = 0) : v = 0 := by
  have e1 := N.B.ρ_one r hr v hv
  have e2 := N.B.ρ_mul r hr σ⁻¹ σ v hv
  rw [inv_mul_cancel] at e2
  rw [← e1, e2, h, map_zero]

open scoped Classical in
theorem tower_of_W (N : leafBundle S L Y) (h : hasWeakLevelTower N) : hasLevelTower N := by
  obtain ⟨μ, X, F, hpos, hanti, hlim, hLvl, hRef⟩ := h
  have r0 := Y.rho_mem 0
  let X' : ℕ → Finset Cp := fun j => (X j).filter (fun x => F j x (Y.rho 0) ≠ 0)
  have hX' : ∀ j x, x ∈ X' j ↔ x ∈ X j ∧ F j x (Y.rho 0) ≠ 0 := fun j x => Finset.mem_filter
  have hz : ∀ j, ∀ x ∈ X j, ∀ r ∈ admissibleNormRadii Cp p, F j x r = 0 ↔ F j x (Y.rho 0) = 0 :=
    fun j x hx r hr => ⟨eq_zero_of_compatible_of_eq_zero (fun a ha b hb hab => (hLvl j).2.2.1 a ha b hb hab x hx) hr r0,
      eq_zero_of_compatible_of_eq_zero (fun a ha b hb hab => (hLvl j).2.2.1 a ha b hb hab x hx) r0 hr⟩
  have hdrop : ∀ j, ∀ s : Finset Cp, s ⊆ X j → ∀ r ∈ admissibleNormRadii Cp p,
      ∑ x ∈ s.filter (fun x => F j x (Y.rho 0) ≠ 0), F j x r = ∑ x ∈ s, F j x r := by
    intro j s hs r hr
    apply Finset.sum_filter_of_ne
    intro x hx hne h0
    exact hne ((hz j x (hs hx) r hr).2 h0)
  refine ⟨μ, X', F, hpos, hanti, hlim, fun j => ?_, ?_⟩
  · obtain ⟨hsep, hblk, hcomp, hsum, hgen, hequiv⟩ := hLvl j
    refine ⟨fun x hx y hy => hsep x ((hX' j x).1 hx).1 y ((hX' j y).1 hy).1, ?_,
      fun r hr r' hr' hle x hx => hcomp r hr r' hr' hle x ((hX' j x).1 hx).1, ?_,
      fun x hx => hgen x ((hX' j x).1 hx).1, ?_⟩
    · intro r hr x hx
      obtain ⟨hm, hidem, he1, he2, horth, hna⟩ := hblk r hr x ((hX' j x).1 hx).1
      exact ⟨hm, hidem, he1, he2, fun y hy => horth y ((hX' j y).1 hy).1,
        fun h0 => ((hX' j x).1 hx).2 ((hz j x ((hX' j x).1 hx).1 r hr).1 h0), hna⟩
    · intro r hr
      rw [hdrop j (X j) subset_rfl r hr]
      exact hsum r hr
    · intro σ x hx
      obtain ⟨hxX, hxne⟩ := (hX' j x).1 hx
      obtain ⟨x', hx', hn, hmap⟩ := hequiv σ x hxX ⟨_, r0, hxne⟩
      refine ⟨x', (hX' j x').2 ⟨hx', fun h0 => ?_⟩, hn, hmap⟩
      obtain ⟨hm, hidem, he1, -, -, -⟩ := hblk _ r0 x hxX
      obtain ⟨v, hv, hvne⟩ := img_ne N hm hidem he1 hxne
      have hw := hmap _ r0 v hv
      rw [h0] at hw
      have hw2 := hw.2
      rw [Matrix.zero_mulVec] at hw2
      exact hvne (section_eq_zero_of_action_eq_zero N r0 σ hv.1 hw2.symm)
  · intro j r hr x hx
    rw [hRef j r hr x ((hX' j x).1 hx).1]
    have e : (X' (j + 1)).filter (fun x' => congrModDisc S (μ j) x' x) =
        ((X (j + 1)).filter (fun x' => congrModDisc S (μ j) x' x)).filter
          (fun x' => F (j + 1) x' (Y.rho 0) ≠ 0) := by
      simp only [X', Finset.filter_filter, and_comm]
    rw [e, hdrop (j + 1) _ (Finset.filter_subset _ _) r hr]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
