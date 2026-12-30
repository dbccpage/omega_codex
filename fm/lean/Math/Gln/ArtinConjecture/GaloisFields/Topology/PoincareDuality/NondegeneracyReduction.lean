import Gln.ArtinConjecture.GaloisFields.Topology.CupProduct.DualConeFormula
import Gln.ArtinConjecture.GaloisFields.Topology.ConeHomotopy.Main
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.ConeHomotopyAnyDegree
open ArtinGalois.Z ArtinGalois.CupProductOnCone ArtinGalois.PoincarePairingNondegeneracy ArtinSoluble

theorem faceFunction_boundary_eq_zero_of_vanish_short {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {d n : ℕ}
    {T : FiniteAdelicGeneralLinear₂ K N → (Fin d → X.H) → ℂ} {η : X.ValuedDifferentialForm n} {c : ℝ} (hS : X.Std)
    (hη : ∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η x a = 0)
    (hloc : ∀ a y, (∀ i, y i ∈ X.cone) → (∀ x ∈ convexHull ℝ (Set.range y), η x a = 0) → T a y = 0)
    (t : Fin d → X.Z) (hb : X.Bdc c (Finset.univ.image t)) : ConeHomotopyComponents.gF X T t = 0 := by
  unfold ConeHomotopyComponents.gF
  split_ifs with h
  · refine hloc _ _ h.1 fun x hx => ?_
    obtain ⟨a', ha', v, hv, hlat, hh⟩ := hb
    obtain ⟨_, ⟨i, rfl⟩⟩ := convexHull_nonempty_iff.1 ⟨x, hx⟩
    have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hsub : Set.range (fun i => (t i).1) ⊆
        ((Finset.univ.image t).image Prod.fst : Set X.H) := by
      rintro _ ⟨j, rfl⟩
      simp
    have hx' := convexHull_mono hsub hx
    have hxc : x ∈ X.cone := ((ArtinGaloisProofs.CapProductCycle.cone_convex X).convexHull_subset_iff.2
      (by rintro _ ⟨j, rfl⟩; exact h.1 j)) hx
    have htag : X.tag t = QuotientGroup.mk a' := by
      unfold Setup.tag
      rw [dif_pos hd]
      exact ha' _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    refine hη x hxc _ ?_
    rw [QuotientGroup.out_eq', htag]
    exact ArtinGaloisProofs.CapProductCycle.short_of X hS hv hlat (hh x hx')
  · rfl

theorem alexanderWhitneyHomotopyDual_of (h : PointwiseHomotopyOperatorDual) : AlexanderWhitneyHomotopyDual := by
  intro K _ _ N X hm hm' η' c hη hS hsh β hβ
  have hη0 : X.Closed0 true η' := ⟨hη.smooth, hη.eqv, hη.lev, hη.scale, hη.basic, hη.closed⟩
  obtain ⟨ε, T, hnat, hloc, h0, hid⟩ := h K N X hm hm' η' hη0 β hβ
  refine ⟨ε, ConeHomotopyComponents.gF X T, fun g t => ConeHomotopyComponents.faceFunction_vertexAction X hnat h0 g t, fun t hb => faceFunction_boundary_eq_zero_of_vanish_short X hS hsh hloc t hb,
    fun e σ hσ hc => ?_⟩
  rw [hid e (X.tag σ).out σ hσ]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold ConeHomotopyComponents.gF
  rw [if_pos ⟨fun i => hσ _, fun i j => hc _ _⟩]
  by_cases hd : 0 < Fintype.card X.ι - 1
  · have h1 : X.tag (fun i => σ (e ▸ k.succAbove i)) = X.tag σ := by
      unfold Setup.tag
      rw [dif_pos hd, dif_pos (by omega)]
      exact hc _ _
    rw [h1]
  · exact h0 (by omega) _ _ _

theorem nondegJ_main : NondegJ := by
  intro ha hH hc
  unfold ArtinGalois.CyclePoincareDualitySplit.Nondeg
  intro K _ _ N X hX D hD β hβ hp
  apply ha K N X hX β hβ
  intro z hz
  obtain ⟨o, c, ch, η', hf, hη', hs, he⟩ := hc K N X (card_eq X) hX z hz
  rw [he β hβ]
  obtain ⟨ε, hε⟩ := cupConeD (alexanderWhitneyHomotopyDual_of hH) K N X o D η' c ch hD hη' hX hs hf β hβ
  have h0 := hp η' hη'
  rw [hε] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (by exact_mod_cast ε.ne_zero)
  · exact h

end ArtinGaloisProofs.ConeHomotopyAnyDegree

theorem ArtinGalois.PoincarePairingNondegeneracy.nondegJ_holds : ArtinGalois.PoincarePairingNondegeneracy.NondegJ := ArtinGaloisProofs.ConeHomotopyAnyDegree.nondegJ_main
