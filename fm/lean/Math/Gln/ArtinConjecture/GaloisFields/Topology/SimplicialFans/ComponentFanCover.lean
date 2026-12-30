import Gln.ArtinConjecture.GaloisFields.Topology.SimplicialFans.OrderedFanFaceToFace
import Gln.ArtinConjecture.GaloisFields.Topology.ConeFan.Main

set_option autoImplicit false
open NumberField Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OrderedFanFaceToFace
open ArtinGalois.Z ArtinGalois.LoewnerFineOrderedFan ArtinGalois.FineOrderedFan ArtinGalois.OpenConeFanExistence ArtinGalois.OrderedFanSubdivision ArtinGalois.SmallRelativeCycleSubdivision ArtinGaloisProofs.OrderedFanCone

theorem closure_openConeOfTuple_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (s : Fin n → E) (h : b.det s ≠ 0) {y : E} (hy : y ∈ closure (openConeOfTuple s)) :
    ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧ y = ∑ i, t i • s i := by
  have hli : LinearIndependent ℝ s := ((b.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 h)).1
  have hinj := hli.fintypeLinearCombination_injective
  have hce := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hinj)
  have hI : {t : Fin n → ℝ | ∀ i, 0 ≤ t i} = Set.Ici 0 := by
    ext t
    simp [Pi.le_def]
  have hC : IsClosed ((Fintype.linearCombination ℝ s) '' {t : Fin n → ℝ | ∀ i, 0 ≤ t i}) := by
    rw [hI]
    exact hce.isClosedMap _ isClosed_Ici
  have hsub : openConeOfTuple s ⊆ (Fintype.linearCombination ℝ s) '' {t : Fin n → ℝ | ∀ i, 0 ≤ t i} := by
    rintro z ⟨t, ht, rfl⟩
    exact ⟨t, fun i => (ht i).le, by rw [Fintype.linearCombination_apply]⟩
  obtain ⟨t, ht, hty⟩ := (hC.closure_subset_iff.2 hsub) hy
  exact ⟨t, ht, by rw [← hty, Fintype.linearCombination_apply]⟩

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def CFanEx2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι), X.Std → ∀ ε : ℝ, 0 < ε → ∀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U,
    ∃ S, IsComponentFan X o ε q S ∧ F2F S ∧
      ∀ y ∈ X.cone, ∃ s ∈ S, ∃ t : Fin (Fintype.card X.ι) → ℝ, (∀ i, 0 ≤ t i) ∧ y = ∑ i, t i • s i

theorem cFanEx2_of (hO : OFanGen2) (hP : StabRaysProper) : CFanEx2 := by
  intro K _ _ N X o hS ε hε q
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hε1 : min ε 1 ≤ 1 := min_le_right _ _
  have hδ : 0 < min ε 1 / 4 := by positivity
  have hδ1 : min ε 1 / 4 < 1 := by linarith
  obtain ⟨S, ⟨hinv, hgood, hcov, hdisj, hloc, hfac⟩, hf⟩ := hO X.H (Fintype.card X.ι) (bo X o) X.cone (stab X q)
    (stabilizerActionHom X q) (cov X (min ε 1 / 4)) (cone_openConeOfTuple X) (act_raysProper X hP hS q) (cov_adm X q hδ hδ1)
  refine ⟨S, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hf, ?_⟩
  · intro g hg s hs
    exact hinv ⟨g, (mem_stab X q g).mpr hg⟩ s hs
  · intro s hs
    obtain ⟨_, hΩ, V, ⟨x, hx, rfl⟩, hV⟩ := hgood s hs
    exact ⟨hΩ, fun i j => near_mono X (min_le_left _ _) (hΩ i)
      (near_of_box X hε' hε1 rfl hx (hV i) (hV j))⟩
  · intro s hs
    rw [orient_lift]
    exact sign_ne _ (hgood s hs).1
  · intro y hy
    exact hcov y hy
  · intro s hs s' hs' h
    exact hdisj s hs s' hs' h
  · intro y hy
    exact hloc y hy
  · intro e hpos s hs k
    obtain ⟨s', hs', hne, hfc, hdet, huniq⟩ := hfac e hpos s hs k
    refine ⟨s', hs', hne, ?_, ?_, ?_⟩
    · exact congrArg (fun f : Fin (Fintype.card X.ι - 1) → X.H => fun a => (f a, q)) hfc
    · rw [orient_lift, orient_lift]
      exact sign_opp _ _ hdet
    · intro s'' hs'' k'' h
      exact huniq s'' hs'' k'' (funext fun a => congrArg Prod.fst (congrFun h a))
  · intro y hy
    obtain ⟨s, hs, hys⟩ := hcov y hy
    exact ⟨s, hs, closure_openConeOfTuple_sub (bo X o) s (hgood s hs).1 hys⟩

end ArtinGaloisProofs.OrderedFanFaceToFace
