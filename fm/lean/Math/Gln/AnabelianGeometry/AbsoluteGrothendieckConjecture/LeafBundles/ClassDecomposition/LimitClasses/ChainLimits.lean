import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.ClassChains

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def limitClasses (S : W4Base p Cp G) (μ : ℕ → ℝ) (X : ℕ → Finset Cp) (j0 : ℕ) : Finset Cp :=
  (X j0).image (classChainLimit S μ X j0)

def limitClassIdempotent {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L} (N : leafBundle S L Y)
    (μ : ℕ → ℝ) (X : ℕ → Finset Cp)
    (F : ℕ → Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (j0 : ℕ) (z : Cp)
    (r : ℝ) : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp) :=
  ∑ x ∈ (X j0).filter (fun x => classChainLimit S μ X j0 x = z), F j0 x r

def limitClassRank {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L} (N : leafBundle S L Y)
    (μ : ℕ → ℝ) (X : ℕ → Finset Cp)
    (F : ℕ → Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (j0 : ℕ) (z : Cp) : ℕ :=
  ∑ x ∈ (X j0).filter (fun x => classChainLimit S μ X j0 x = z), traceRank (F j0 x (Y.rho 0))

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
  {N : leafBundle S L Y} {μ : ℕ → ℝ} {X : ℕ → Finset Cp}
  {F : ℕ → Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}

variable (h0 : (0 : Cp) ∈ leafClassLattice S)
  (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S)
  (hLvl : ∀ j, isLevelDecomposition N (μ j) (X j) (F j))
  (hRef : ∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j, F j x r = ∑ x' ∈ refiningClasses S μ X j x, F (j + 1) x' r)
  {j0 : ℕ} (hstab : ∀ j, j0 ≤ j → (X j).card = (X j0).card)
  (hpos : ∀ j, 0 < μ j) (hanti : Antitone μ) (hlim : Filter.Tendsto μ Filter.atTop (nhds 0))

theorem classChainRep_zero (x : Cp) : classChainRep S μ X j0 x 0 = x := by
  simp [classChainRep, classChain, classChainOffset]

include hLvl hRef hpos hanti hlim in
theorem classChainLimit_near {x : Cp} (hx : x ∈ X j0) : ‖classChainLimit S μ X j0 x - x‖ ≤ μ j0 := by
  have h := classChainLimit_bound hLvl hRef hpos hanti hlim hx 0
  rw [classChainRep_zero, Nat.add_zero] at h
  exact h

include hLvl hRef hpos hanti hlim in
theorem classChainLimit_sep {x₁ x₂ : Cp} (h₁ : x₁ ∈ X j0) (h₂ : x₂ ∈ X j0) (hne : x₁ ≠ x₂) :
    classChainLimit S μ X j0 x₁ - classChainLimit S μ X j0 x₂ ∉ leafClassLattice S := by
  intro ha
  apply (hLvl j0).1 x₁ h₁ x₂ h₂ hne
  refine ⟨_, ha, ?_⟩
  have e : x₁ - x₂ - (classChainLimit S μ X j0 x₁ - classChainLimit S μ X j0 x₂) =
      -(classChainLimit S μ X j0 x₁ - x₁) + (classChainLimit S μ X j0 x₂ - x₂) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_neg]
    exact classChainLimit_near hLvl hRef hpos hanti hlim h₁
  · exact classChainLimit_near hLvl hRef hpos hanti hlim h₂

include h0 hLvl hRef hpos hanti hlim in
theorem classChainLimit_injOn : Set.InjOn (classChainLimit S μ X j0) (X j0 : Set Cp) := by
  intro x₁ h₁ x₂ h₂ he
  simp only [Finset.mem_coe] at h₁ h₂
  by_contra hne
  apply classChainLimit_sep hLvl hRef hpos hanti hlim h₁ h₂ hne
  rw [he, sub_self]
  exact h0

include h0 hLvl hRef hpos hanti hlim in
theorem filter_lim {x₀ : Cp} (hx₀ : x₀ ∈ X j0) :
    (X j0).filter (fun x => classChainLimit S μ X j0 x = classChainLimit S μ X j0 x₀) = {x₀} := by
  ext x
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, he⟩
    exact classChainLimit_injOn h0 hLvl hRef hpos hanti hlim hx hx₀ he
  · rintro rfl
    exact ⟨hx₀, rfl⟩

include h0 hLvl hRef hpos hanti hlim in
theorem limitClassIdempotent_lim {x₀ : Cp} (hx₀ : x₀ ∈ X j0) (r : ℝ) :
    limitClassIdempotent N μ X F j0 (classChainLimit S μ X j0 x₀) r = F j0 x₀ r := by
  unfold limitClassIdempotent
  rw [filter_lim h0 hLvl hRef hpos hanti hlim hx₀, Finset.sum_singleton]

include h0 hLvl hRef hpos hanti hlim in
theorem limitClassRank_lim {x₀ : Cp} (hx₀ : x₀ ∈ X j0) :
    limitClassRank N μ X F j0 (classChainLimit S μ X j0 x₀) = traceRank (F j0 x₀ (Y.rho 0)) := by
  unfold limitClassRank
  rw [filter_lim h0 hLvl hRef hpos hanti hlim hx₀, Finset.sum_singleton]

include h0 hLvl hRef hpos hanti hlim in
theorem isExponentDecomposition_limitClasses :
    isExponentDecomposition N (limitClasses S μ X j0) (limitClassIdempotent N μ X F j0) (limitClassRank N μ X F j0) := by
  have hinj := classChainLimit_injOn h0 hLvl hRef hpos hanti hlim (j0 := j0)
  have hE := fun {x₀} (hx₀ : x₀ ∈ X j0) r => limitClassIdempotent_lim h0 hLvl hRef hpos hanti hlim (F := F) hx₀ r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw hne
    obtain ⟨x₁, h₁, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨x₂, h₂, rfl⟩ := Finset.mem_image.1 hw
    exact classChainLimit_sep hLvl hRef hpos hanti hlim h₁ h₂ (fun h => hne (by rw [h]))
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    rw [limitClassRank_lim h0 hLvl hRef hpos hanti hlim hx]
    exact (lvl_rank (hLvl j0) hx).1
  · unfold limitClasses
    rw [Finset.sum_image hinj]
    rw [← sum_traceRank_of_isLevelDecomposition (hLvl j0)]
    exact Finset.sum_congr rfl fun x hx => limitClassRank_lim h0 hLvl hRef hpos hanti hlim hx
  · intro r hr z hz
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hm, hidem, he1, he2, horth, -, hna⟩ := (hLvl j0).2.1 r hr x₀ hx₀
    rw [hE hx₀ r]
    refine ⟨hm, hidem, he1, he2, ?_, ?_, hna⟩
    · intro w hw hwne
      obtain ⟨x₁, h₁, rfl⟩ := Finset.mem_image.1 hw
      rw [hE h₁ r]
      exact horth x₁ h₁ (fun h => hwne (by rw [h]))
    · rw [limitClassRank_lim h0 hLvl hRef hpos hanti hlim hx₀]
      exact (lvl_rank (hLvl j0) hx₀).2 r hr
  · intro r hr r' hr' hle z hz
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hz
    rw [hE hx₀ r, hE hx₀ r']
    exact (hLvl j0).2.2.1 r hr r' hr' hle x₀ hx₀
  · intro r hr
    unfold limitClasses
    rw [Finset.sum_image hinj, ← (hLvl j0).2.2.2.1 r hr]
    exact Finset.sum_congr rfl fun x hx => hE hx r

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
