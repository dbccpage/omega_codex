import Gln.ArtinConjecture.GaloisFields.Lattices.BumpFunction.NoShortVectors
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z IsDedekindDomain Filter Topology Metric MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4bump
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
open ArtinGaloisProofs.StabilizerFiniteness (mv mv_mul)

def componentOrbitSetoid (X : Setup K N) : Setoid (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) where
  r q q' := ∃ g : GL (Fin N) K, iK K N g • q = q'
  iseqv := ⟨fun q => ⟨1, by rw [map_one, one_smul]⟩,
    fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, map_inv, inv_smul_smul]⟩,
    fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [map_mul, mul_smul, h, h']⟩⟩

def rep (X : Setup K N) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U := (Quotient.mk (componentOrbitSetoid X) q).out

theorem rep_smul (X : Setup K N) (g : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : rep X (iK K N g • q) = rep X q := by
  unfold rep; congr 1; exact Quotient.sound ⟨g⁻¹, by rw [map_inv, inv_smul_smul]⟩

theorem rep_rel (X : Setup K N) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ∃ g : GL (Fin N) K, iK K N g • q = rep X q := by
  obtain ⟨g, hg⟩ := Quotient.mk_out (s := componentOrbitSetoid X) q
  exact ⟨g⁻¹, by rw [map_inv, inv_smul_eq_iff]; exact hg.symm⟩

theorem rep_rep (X : Setup K N) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : rep X (rep X q) = rep X q := by
  obtain ⟨g, hg⟩ := rep_rel X q
  calc rep X (rep X q) = rep X (iK K N g • q) := by rw [hg]
    _ = rep X q := rep_smul X g q

theorem mv_one (X : Setup K N) (z : X.Z) : mv X 1 z = z :=
  Prod.ext (ArtinGaloisProofs.StabilizerFiniteness.act_one X z.1) (by show iK K N 1 • z.2 = z.2; rw [map_one, one_smul])

def IsComponentBallChoice (X : Setup K N) (c : ℝ) (bx : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → X.H) (br : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℝ) : Prop :=
  ∀ q, 0 < br q ∧
    (∀ y ∈ ball (bx q) (br q), y ∈ X.cone ∧ ¬ X.Short c (y, q) ∧ 1 ≤ X.m (y, q) ∧ X.m (y, q) ≤ Real.exp 1) ∧
    closedBall (bx q) (br q) ⊆ X.cone ∧
    ∀ g : GL (Fin N) K, iK K N g • q = q → ∀ y ∈ closedBall (bx q) (br q), X.act g y ∈ closedBall (bx q) (br q) → g = 1

theorem isComponentBallChoice_ex (X : Setup K N) {c : ℝ} (hc : c < 1) : ∃ bx br, IsComponentBallChoice X c bx br := by
  choose bx br h using fun q => good_ball X hc q
  exact ⟨bx, br, h⟩

variable {X : Setup K N} {c : ℝ} {bx : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → X.H} {br : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℝ}

def RepresentativeBalls (X : Setup K N) (bx : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → X.H) (br : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℝ) : Set X.Z :=
  {z | rep X z.2 = z.2 ∧ z.1 ∈ closedBall (bx z.2) (br z.2)}

theorem measurableSet_Bset : MeasurableSet (RepresentativeBalls X bx br) := by
  haveI := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  have e : RepresentativeBalls X bx br = ⋃ q, Prod.snd ⁻¹' {q} ∩ Prod.fst ⁻¹' ({_y | rep X q = q} ∩ closedBall (bx q) (br q)) := by
    ext z
    simp only [RepresentativeBalls, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨z.2, rfl, h1, h2⟩
    · rintro ⟨q, hq, h1, h2⟩; subst hq; exact ⟨h1, h2⟩
  rw [e]
  exact MeasurableSet.iUnion fun q => (measurable_snd (measurableSet_singleton q)).inter
    (measurable_fst ((MeasurableSet.const _).inter measurableSet_closedBall))

theorem B_free (hB : IsComponentBallChoice X c bx br) {z : X.Z} {g : GL (Fin N) K} (hz : z ∈ RepresentativeBalls X bx br)
    (hg : mv X g z ∈ RepresentativeBalls X bx br) : g = 1 := by
  have e : iK K N g • z.2 = z.2 := by
    have h := hg.1
    rw [show (mv X g z).2 = iK K N g • z.2 from rfl, rep_smul, hz.1] at h
    exact h.symm
  have h2 : X.act g z.1 ∈ closedBall (bx z.2) (br z.2) := by
    have := hg.2; rw [show (mv X g z).2 = iK K N g • z.2 from rfl, e] at this; exact this
  exact (hB z.2).2.2.2 g e z.1 hz.2 h2

theorem B_cone (hB : IsComponentBallChoice X c bx br) {z : X.Z} (hz : z ∈ RepresentativeBalls X bx br) : z.1 ∈ X.cone :=
  (hB z.2).2.2.1 hz.2

def FundamentalDomainWithBalls (X : Setup K N) (bx : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → X.H) (br : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℝ) (D₁ : Set X.Z) : Set X.Z :=
  RepresentativeBalls X bx br ∪ (D₁ \ ⋃ g, mv X g ⁻¹' RepresentativeBalls X bx br)

theorem D_FD (hB : IsComponentBallChoice X c bx br) {D₁ : Set X.Z} (hD₁ : X.IsStrictFundamentalDomain D₁) : X.IsStrictFundamentalDomain (FundamentalDomainWithBalls X bx br D₁) := by
  refine ⟨measurableSet_Bset.union (hD₁.1.diff (MeasurableSet.iUnion fun g => ArtinGaloisProofs.StabilizerFiniteness.mv_meas X g measurableSet_Bset)),
    fun z hz => ?_, fun z hz => ?_⟩
  · rcases hz with hz | hz
    · exact B_cone hB hz
    · exact hD₁.2.1 z hz.1
  by_cases hex : ∃ g, mv X g z ∈ RepresentativeBalls X bx br
  · obtain ⟨g, hg⟩ := hex
    refine ⟨g, Or.inl hg, fun h hh => ?_⟩
    rcases hh with hh | hh
    · have : mv X (h * g⁻¹) (mv X g z) ∈ RepresentativeBalls X bx br := by rw [← mv_mul, inv_mul_cancel_right]; exact hh
      exact eq_of_mul_inv_eq_one (B_free hB hg this)
    · refine absurd (Set.mem_iUnion.2 ⟨g * h⁻¹, ?_⟩) hh.2
      show mv X (g * h⁻¹) (mv X h z) ∈ RepresentativeBalls X bx br
      rw [← mv_mul, inv_mul_cancel_right]; exact hg
  · replace hex : ∀ g, mv X g z ∉ RepresentativeBalls X bx br := fun g h => hex ⟨g, h⟩
    obtain ⟨g, hg, hu⟩ := hD₁.2.2 z hz
    refine ⟨g, Or.inr ⟨hg, fun hm => ?_⟩, fun h hh => ?_⟩
    · obtain ⟨g', hg'⟩ := Set.mem_iUnion.1 hm
      exact hex (g' * g) (by rw [mv_mul]; exact hg')
    · rcases hh with hh | hh
      · exact absurd hh (hex h)
      · exact hu h hh.1

end ArtinGaloisProofs.z4bump
