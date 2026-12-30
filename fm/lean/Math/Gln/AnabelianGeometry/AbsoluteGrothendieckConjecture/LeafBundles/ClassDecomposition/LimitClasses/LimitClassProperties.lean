import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.ChainLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormLemmas

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
  {N : leafBundle S L Y} {μ : ℕ → ℝ} {X : ℕ → Finset Cp}
  {F : ℕ → Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}

variable (h0 : (0 : Cp) ∈ leafClassLattice S)
  (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S)
  (hLvl : ∀ j, isLevelDecomposition N (μ j) (X j) (F j))
  (hRef : ∀ j, ∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ X j, F j x r = ∑ x' ∈ refiningClasses S μ X j x, F (j + 1) x' r)
  {j0 : ℕ} (hstab : ∀ j, j0 ≤ j → (X j).card = (X j0).card)
  (hpos : ∀ j, 0 < μ j) (hanti : Antitone μ) (hlim : Filter.Tendsto μ Filter.atTop (nhds 0))

include h0 hsub hLvl hRef hstab hpos hanti hlim in
theorem limitClasses_triangularization_of_horizontalGeneration (hH : horizontalGeneration N) :
    exponentTriangularization N (limitClasses S μ X j0) (limitClassIdempotent N μ X F j0) := by
  intro z hz y hy r hr
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hz
  rw [limitClassIdempotent_lim h0 hLvl hRef hpos hanti hlim hx₀ r]
  have hblk : ∀ r ∈ admissibleNormRadii Cp p,
      (∀ i j, F j0 x₀ r i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ F j0 x₀ r * F j0 x₀ r = F j0 x₀ r ∧
      N.B.e r * F j0 x₀ r = F j0 x₀ r ∧ F j0 x₀ r * N.B.e r = F j0 x₀ r ∧
      (∀ w ∈ subbundleSections N (F j0 x₀ r) r, N.B.na w ∈ subbundleSections N (F j0 x₀ r) r) := by
    intro r hr
    obtain ⟨hm, hidem, he1, he2, -, -, hna⟩ := (hLvl j0).2.1 r hr x₀ hx₀
    exact ⟨hm, hidem, he1, he2, hna⟩
  have hcomp : ∀ r ∈ admissibleNormRadii Cp p, ∀ r' ∈ admissibleNormRadii Cp p, r' ≤ r →
      F j0 x₀ r * F j0 x₀ r' = F j0 x₀ r' ∧ F j0 x₀ r' * F j0 x₀ r = F j0 x₀ r :=
    fun r hr r' hr' hle => (hLvl j0).2.2.1 r hr r' hr' hle x₀ hx₀
  have hgen : ∀ t : ℝ, 0 < t → ∀ r ∈ admissibleNormRadii Cp p,
      imageGeneratedBy N (F j0 x₀ r) r (sectionGrowthLe N r y t) := by
    intro t ht r hr
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds ht))
    have hpt := classChain_mem hLvl hRef hx₀ T
    have hnear : congrModDisc S (μ (j0 + T)) y (classChain S μ X j0 x₀ T) := by
      refine ⟨(y - classChainLimit S μ X j0 x₀) - classChainOffset S μ X j0 x₀ T,
        hsub _ hy _ (classChainOffset_mem h0 hsub hLvl hRef hx₀ T), ?_⟩
      have e : y - classChain S μ X j0 x₀ T -
          ((y - classChainLimit S μ X j0 x₀) - classChainOffset S μ X j0 x₀ T) =
          classChainLimit S μ X j0 x₀ - classChainRep S μ X j0 x₀ T := by
        simp only [classChainRep]
        ring
      rw [e]
      exact classChainLimit_bound hLvl hRef hpos hanti hlim hx₀ T
    have hg := (hLvl (j0 + T)).2.2.2.2.1 _ hpt y hnear r hr
    rw [classChain_F h0 hsub hLvl hRef hstab hx₀ T r hr] at hg
    have hle : μ (j0 + T) ≤ t := ((hanti (by omega : T ≤ j0 + T)).trans_lt (hT T le_rfl)).le
    exact imageGeneratedBy_mono (fun w hw => sectionGrowthLe_mono hle hw) hg
  obtain ⟨k, ws, hws, hgen'⟩ := hH (F j0 x₀) y hblk hcomp hgen r hr
  exact ⟨k, ws, hws, hgen'⟩

include hLvl in
theorem target_unique {x₀ x₁ x₂ : Cp} (hx₀ : x₀ ∈ X j0) (hx₁ : x₁ ∈ X j0) (hx₂ : x₂ ∈ X j0)
    (σ : N.H)
    (h₁ : ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ subbundleSections N (F j0 x₀ r) r, N.B.ρ σ w ∈ subbundleSections N (F j0 x₁ r) r)
    (h₂ : ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ subbundleSections N (F j0 x₀ r) r, N.B.ρ σ w ∈ subbundleSections N (F j0 x₂ r) r) :
    x₁ = x₂ := by
  by_contra hne
  have hr0 := Y.rho_mem 0
  obtain ⟨hm, hidem, he1, -, -, hne0, -⟩ := (hLvl j0).2.1 _ hr0 x₀ hx₀
  have hex : ∃ i k, F j0 x₀ (Y.rho 0) i k ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne0 (Matrix.ext fun i k => by simpa using h i k)
  obtain ⟨i, k, hik⟩ := hex
  let v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp := fun i' => F j0 x₀ (Y.rho 0) i' k
  have hcol : ∀ M : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp),
      M.mulVec v = fun i' => (M * F j0 x₀ (Y.rho 0)) i' k := fun M => by
    funext i'
    rfl
  have hv : v ∈ subbundleSections N (F j0 x₀ (Y.rho 0)) (Y.rho 0) :=
    ⟨⟨fun i' => hm i' k, by rw [hcol, he1]⟩, by rw [hcol, hidem]⟩
  have hw1 := h₁ _ hr0 v hv
  have hw2 := h₂ _ hr0 v hv
  have horth := ((hLvl j0).2.1 _ hr0 x₁ hx₁).2.2.2.2.1 x₂ hx₂ (Ne.symm hne)
  have hz : N.B.ρ σ v = 0 := by
    rw [← hw1.2, ← hw2.2, Matrix.mulVec_mulVec, horth, Matrix.zero_mulVec]
  have e1 := N.B.ρ_one _ hr0 v hv.1
  have e2 := N.B.ρ_mul _ hr0 σ⁻¹ σ v hv.1
  rw [inv_mul_cancel] at e2
  have hv0 : v = 0 := by
    rw [← e1, e2, hz, map_zero]
  exact hik (by simpa using congrFun hv0 i)

theorem chiTwistedAction_sub (σ : G) (u w : Cp) :
    chiTwistedAction S σ (u - w) = chiTwistedAction S σ u - chiTwistedAction S σ w := by
  simp only [chiTwistedAction, smul_sub, mul_sub]

theorem dot_norm (σ : G) (u : Cp) : ‖chiTwistedAction S σ u‖ ≤ ‖u‖ := by
  simp only [chiTwistedAction, norm_mul, S.isom]
  exact mul_le_of_le_one_left (norm_nonneg _) (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tateToGaussCompletion_le S _)

include h0 hsub hLvl hRef hstab hpos hanti hlim in
theorem limitClasses_equivariance (hdot : ∀ σ : G, ∀ a ∈ leafClassLattice S, chiTwistedAction S σ a ∈ leafClassLattice S)
    (hclosed : IsClosed (leafClassLattice S)) :
    exponentEquivariance N (limitClasses S μ X j0) (limitClassIdempotent N μ X F j0) := by
  intro σ z hz
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hz
  have htgt : ∀ t, ∃ x₁ ∈ X j0,
      congrModDisc S (μ (j0 + t)) (chiTwistedAction S σ (classChain S μ X j0 x₀ t)) (classChain S μ X j0 x₁ t) ∧
      ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ subbundleSections N (F j0 x₀ r) r, N.B.ρ σ w ∈ subbundleSections N (F j0 x₁ r) r := by
    intro t
    obtain ⟨x', hx', hn, hmap⟩ := (hLvl (j0 + t)).2.2.2.2.2 σ _ (classChain_mem hLvl hRef hx₀ t)
    obtain ⟨x₁, hx₁, rfl⟩ := classChain_surj h0 hsub hLvl hRef hstab t x' hx'
    refine ⟨x₁, hx₁, hn, fun r hr w hw => ?_⟩
    have h := hmap r hr w (by rw [classChain_F h0 hsub hLvl hRef hstab hx₀ t r hr]; exact hw)
    rwa [classChain_F h0 hsub hLvl hRef hstab hx₁ t r hr] at h
  choose x₁ hx₁ hn hmap using htgt
  have hconst : ∀ t, x₁ t = x₁ 0 := fun t =>
    target_unique hLvl hx₀ (hx₁ t) (hx₁ 0) σ (hmap t) (hmap 0)
  refine ⟨classChainLimit S μ X j0 (x₁ 0), Finset.mem_image_of_mem _ (hx₁ 0), ?_, ?_⟩
  · rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    obtain ⟨a, ha, hle⟩ := hn T
    rw [hconst T] at hle
    have hoff0 := classChainOffset_mem h0 hsub hLvl hRef hx₀ T
    have hoff1 := classChainOffset_mem h0 hsub hLvl hRef (hx₁ 0) T
    refine ⟨(a - chiTwistedAction S σ (classChainOffset S μ X j0 x₀ T)) - (0 - classChainOffset S μ X j0 (x₁ 0) T),
      hsub _ (hsub _ ha _ (hdot σ _ hoff0)) _ (hsub 0 h0 _ hoff1), ?_⟩
    rw [dist_eq_norm]
    have key : chiTwistedAction S σ (classChainLimit S μ X j0 x₀) =
        chiTwistedAction S σ (classChain S μ X j0 x₀ T) - chiTwistedAction S σ (classChainOffset S μ X j0 x₀ T) +
          chiTwistedAction S σ (classChainLimit S μ X j0 x₀ - classChainRep S μ X j0 x₀ T) := by
      have hlin : ∀ u v w : Cp, chiTwistedAction S σ (u - v + w) =
          chiTwistedAction S σ u - chiTwistedAction S σ v + chiTwistedAction S σ w := by
        intro u v w
        simp only [chiTwistedAction, smul_add, smul_sub, mul_add, mul_sub]
      have hsplit : classChainLimit S μ X j0 x₀ = classChain S μ X j0 x₀ T - classChainOffset S μ X j0 x₀ T +
          (classChainLimit S μ X j0 x₀ - classChainRep S μ X j0 x₀ T) := by
        simp only [classChainRep]
        ring
      conv_lhs => rw [hsplit]
      exact hlin _ _ _
    have e : chiTwistedAction S σ (classChainLimit S μ X j0 x₀) - classChainLimit S μ X j0 (x₁ 0) -
        ((a - chiTwistedAction S σ (classChainOffset S μ X j0 x₀ T)) - (0 - classChainOffset S μ X j0 (x₁ 0) T)) =
        (chiTwistedAction S σ (classChain S μ X j0 x₀ T) - classChain S μ X j0 (x₁ 0) T - a) +
          chiTwistedAction S σ (classChainLimit S μ X j0 x₀ - classChainRep S μ X j0 x₀ T) +
          -(classChainLimit S μ X j0 (x₁ 0) - classChainRep S μ X j0 (x₁ 0) T) := by
      rw [key]
      simp only [classChainRep]
      ring
    rw [e]
    have b1 := classChainLimit_bound hLvl hRef hpos hanti hlim hx₀ T
    have b2 := classChainLimit_bound hLvl hRef hpos hanti hlim (hx₁ 0) T
    have hμ : μ (j0 + T) < ε := (hanti (by omega : T ≤ j0 + T)).trans_lt (hT T le_rfl)
    refine lt_of_le_of_lt ?_ hμ
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hle ?_)
      exact (dot_norm _ _).trans b1
    · rw [norm_neg]
      exact b2
  · intro r hr w hw
    rw [limitClassIdempotent_lim h0 hLvl hRef hpos hanti hlim hx₀ r] at hw
    rw [limitClassIdempotent_lim h0 hLvl hRef hpos hanti hlim (hx₁ 0) r]
    exact hmap 0 r hr w hw

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
