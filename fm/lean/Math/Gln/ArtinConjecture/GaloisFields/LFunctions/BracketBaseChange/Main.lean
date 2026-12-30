import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketBaseChange.Regrouping
import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketBaseChange.RamifiedTwist
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z Polynomial Pointwise
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BracketBaseChangeFromLocalFactors
open ArtinGalois.ZZ

theorem sq_ne_zero {u : ℂ} (h : u ^ 4 = 1) : u ≠ 0 := fun e => by simp [e] at h

theorem bracketInductionBaseChange_proof : ArtinGalois.ZZ.BracketInductionBaseChange := by
  unfold ArtinGalois.ZZ.BracketInductionBaseChange
  intro LW TW LE FE hX p _ B hB G G₁ T hle hGE hT
  by_cases hex : ∃ π : Form, π.G = G
  swap
  · exact ⟨1, one_pow 4, fun _ _ => rfl, fun π π₁ S h => (hex ⟨π, h⟩).elim⟩
  obtain ⟨π0, h0⟩ := hex
  obtain ⟨R, hRT, hR⟩ := exists_reps π0 (A := T) (h0 ▸ hT.stable) hT.finite
  choose u hu4 hu1 hcd using fun v => hX LW TW LE FE p B hB G G₁ v hle hGE
  refine ⟨∏ v ∈ R, u v, ?_, fun hn ho => Finset.prod_eq_one fun v _ => hu1 v hn ho, ?_⟩
  · rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun v _ => hu4 v
  intro π π₁ S hπ hπ₁ hS hTS
  subst hπ hπ₁
  have htc : IsOverTotallyComplexField π := totallyComplex_of_le₂ B hGE
  have htc₁ : IsOverTotallyComplexField π₁ := totallyComplex_of_le₂ B (hle.trans hGE)
  have hR' : Set.BijOn π.pl R (π.pl '' T) := bijOn_move h0.symm hR
  have hu : ∀ v, u v ≠ 0 := fun v => sq_ne_zero (hu4 v)
  constructor
  · intro hind b hb
    have h := regroup LW hle htc htc₁ (fun _ : Unit => π) (fun _ => rfl) hS (fun _ => S) (fun _ => subset_rfl)
      (fun _ v h h' => absurd h h') hT R hRT hR'
      (fun v s hs => by simpa using ((hcd v π π₁ s rfl rfl hs).1 hind).1)
      (fun v => u v ^ π₁.N) (fun v => pow_ne_zero _ (hu v))
      (fun v _ s hs => by simpa using ((hcd v π π₁ s rfl rfl hs).1 hind).2)
      (fun _ => b) (fun _ => hb)
    simpa [Finset.prod_pow] using h
  · intro hbc I _ α π' b hcard hc hd ht hcase hb
    have hx := fun v s (hs : Set.BijOn π₁.pl (s : Finset QPlace) (fib π π₁ v)) =>
      (hcd v π π₁ s rfl rfl hs).2 hbc I α π' hcard hc hd ht
    constructor
    · obtain ⟨v, -⟩ := eventually_nonempty (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
      obtain ⟨s, -, hs⟩ := exists_fib (π := π) (π₁ := π₁) hle v
      exact (hx v s hs).1
    have h := regroup LW hle htc htc₁ π' (fun i => (ht i).field) hS
      (fun i => S ∪ {v | ∃ g ∈ π.G, g ∈ v.I ∧ α i g ≠ 1}) (fun i => Set.subset_union_left)
      (fun i v hv hv' => by
        obtain ⟨g, hg, hgI, hne⟩ := hv.resolve_left hv'
        rcases hcase with hall | ⟨hp, hu'⟩
        · exact absurd ((hall i).unr v hv' g hg hgI) hne
        · exact twist_euler_one LW hbc htc htc₁ α π' hcard hp hc hd ht (hu' v hv') (fun s hs => (hx v s hs).2.1)
            hg hgI hne)
      hT R hRT hR' (fun v s hs => (hx v s hs).2.1)
      (fun v => u v ^ π.N) (fun v => pow_ne_zero _ (hu v)) (fun v _ s hs => (hx v s hs).2.2) b hb
    simpa [Finset.prod_pow] using h

end ArtinGaloisProofs.BracketBaseChangeFromLocalFactors

theorem ArtinGalois.ZZ.bracketInductionBaseChange_holds : ArtinGalois.ZZ.BracketInductionBaseChange := ArtinGaloisProofs.BracketBaseChangeFromLocalFactors.bracketInductionBaseChange_proof
