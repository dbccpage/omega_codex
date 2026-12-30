import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.IndependentDescentStep
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGaloisProofs.b1_b91

theorem ArtinGalois.BNodes.multiplicityOneReduction_holds : ArtinGalois.BNodes.MultiplicityOneReduction := by
  intro hbc hai hs _ p n _ ι K' _ S0 r hK hr hu H
  have H' : Hyp ι r S0 K' := fun T T' hT hd => by
    obtain ⟨m, t, -, ht, hNF, S, h1, B, h2⟩ := H T T' hT hd
    haveI := hNF
    have hsph : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ := spherical_of_eventually_sumSatake (off_ev B fun P hP o => by
      obtain ⟨-, -, -, -, a, ha, -⟩ := h2 P (pl (t m) P hP) hP o rfl
      exact ⟨a, ha⟩)
    exact ⟨m, t, ht, hNF, cls S hsph, B,
      fun Q hQ hl => formalSumMatchesAt_of_matches hsph (h1 Q (pl (t m) Q hQ) hQ hl rfl),
      fun Q hQ o => formalSumMatchesAt_of_matches hsph (h2 Q (pl (t m) Q hQ) hQ o rfl)⟩
  obtain ⟨m, t, hm, ht, hNF, S, h1, hB⟩ := H ∅ ∅ (fun l hl => absurd hl (Finset.notMem_empty l)) (Finset.disjoint_empty_left _)
  have base : Mch ι r (t m) ∅ := by
    obtain ⟨B, hB⟩ := hB
    haveI := hNF
    have hsph : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ := spherical_of_eventually_sumSatake (off_ev B fun P hP o => by
      obtain ⟨-, -, -, -, a, ha, -⟩ := hB P (pl (t m) P hP) hP o rfl
      exact ⟨a, ha⟩)
    exact ⟨hNF, cls S hsph, B, fun Q _ h => absurd h (by simp),
      fun Q hQ o => formalSumMatchesAt_of_matches hsph (hB Q (pl (t m) Q hQ) hQ o rfl)⟩
  have unr : ∀ i, i ≤ m → ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt (t i) Q r :=
    fun i hi Q hQ o g hg => hu Q hQ o g ⟨hg.1, Gal_anti (tower_mono ht i hi) hg.2⟩
  have desc' : ∀ k, k < m → Mch ι r (t (m - k)) ∅ := fun k => by
    induction k with
    | zero => intro _; exact base
    | succ k ih =>
      intro hk
      obtain ⟨i, hi, hi'⟩ : ∃ i, m - (k + 1) = i ∧ m - k = i + 1 := ⟨_, rfl, by omega⟩
      rw [hi]
      obtain ⟨hN1, M, B, -, hM⟩ := hi' ▸ ih (Nat.lt_of_succ_lt hk)
      haveI := hN1
      haveI := tower_nf ht i (by omega)
      obtain ⟨e, he, hc, -⟩ := ht.2 i (by omega)
      obtain ⟨BL, hBL⟩ := exists_finset_unramified_off K' (t i)
      have hKi := tower_mono ht i (by omega)
      obtain ⟨J, hJ⟩ := key he hc hbc hai hs (totallyComplex_mono hKi hK) (rep_mono hKi hr)
        (D := S0 ∪ BL) Finset.subset_union_left (unr i (by omega))
        (hyp_up ht hbc hK hr H' (by omega) hBL) hM
      exact ⟨inferInstance, J, S0 ∪ BL, fun Q _ h => absurd h (by simp), hJ⟩
  obtain ⟨hN1, M, B, -, hM⟩ := desc' (m - 1) (by omega)
  haveI := hN1
  have e1 : m - (m - 1) = 0 + 1 := by omega
  obtain ⟨e, he, hc, -⟩ := ht.2 0 hm
  rw [ht.1, ← e1] at hc
  obtain ⟨J, hJ⟩ := key he hc hbc hai hs hK hr subset_rfl hu H' hM
  exact ⟨toIsobaricSum J, fun P v hP o hv => matches_of_formalSumMatchesAt hP hv (hJ P hP o)⟩
