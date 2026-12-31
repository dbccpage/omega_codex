import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.PrismReduction
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.PrismIdentity
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelHadamardSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.LabelledCapChange ArtinSoluble

theorem labelHadamard_of (h : HadamardShortLatticeVectorsSubspace) : LabelHadamard := by
  unfold LabelHadamard
  intro K _ _ N X c L d t hS hc hcN hL hcone hcomp hsm hb
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast X.pos
  intro hs
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have := hs (Pi.single ⟨0, X.pos⟩ 1) (fun γ hγ => by simp at hγ)
    have h1 := congrFun this ⟨0, X.pos⟩
    simp at h1
  obtain ⟨a, ha, v, hv0, hva, hvc⟩ := hb
  let z := t ⟨0, hd⟩
  let w : Fin d → Fin N → K := fun i => col (L (t i)) ⟨0, X.pos⟩
  have hta : ∀ i, t i = ((t i).1, QuotientGroup.mk a) := fun i =>
    Prod.ext rfl (ha _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
  have hlatv : ∀ i, Setup.InLat (t i).2.out v := fun i => by
    rw [ha _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U a
    rw [hu]
    exact ArtinGaloisProofs.CapProductCycle.inLat_mul X hS u.2 hva
  have hshort : ∀ i, X.scaleFreeLength (t i) (w i) < c := fun i => by
    have h1 := (hL.2 (t i) (hcone i)).2.2 v hv0 (hlatv i)
    have h2 := hvc (t i).1 (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨t i, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)))
    rw [← hta i] at h2
    exact lt_of_le_of_lt h1 h2
  have hz : ∀ i, X.scaleFreeLength z (w i) < 1 := fun i => by
    have h1 := hsm ⟨0, hd⟩ i (w i)
    have h2 := hshort i
    have h3 : c * 2 < 1 := by
      have : c < 1 / (2 * N) := hcN
      have h4 : 1 / (2 * (N : ℝ)) ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        linarith
      linarith
    linarith
  have hlat : ∀ i, Setup.InLat z.2.out (w i) := fun i => by
    have := (hL.2 (t i) (hcone i)).2.1
    rwa [hcomp i ⟨0, hd⟩] at this
  obtain ⟨x, hx0, hx⟩ := h K N X z d w hS (hcone _) hlat hz
  apply hx0
  refine hs x fun γ hγ i hi => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hγ
  have hi' : i = ⟨0, X.pos⟩ := Fin.ext hi
  subst hi'
  exact hx j

theorem split_join (h1 : LabelledCapsHomologous) (h2 : HadamardShortLatticeVectorsSubspace) : ArtinGalois.FineFundamentalChainCap.LabelledCapFine := labelledCapFine_of_labelChange_prism_hadamard h1 prism_holds (labelHadamard_of h2)

end ArtinGaloisProofs.LabelHadamardSplit
