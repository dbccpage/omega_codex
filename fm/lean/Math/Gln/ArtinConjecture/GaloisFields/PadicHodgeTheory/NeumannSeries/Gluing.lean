import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.NeumannSeries.FrobeniusRoots
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinGaloisProofs.glue178

theorem ArtinGalois.CyclotomicTiltDescent.glue178_holds : ArtinGalois.CyclotomicTiltDescent.Glue178 := by
  unfold ArtinGalois.CyclotomicTiltDescent.Glue178
  intro h q _ z hz hp G' hG' hGo
  obtain ⟨hEps, hFin, hDE, hLift⟩ := h q
  obtain ⟨n, b, d, U, hd0, hdO, hb, hind, hspan, hUG, hUn, hUo, hA⟩ := hFin z hz G' hG' hGo
  obtain ⟨m, γ, -, hm2, hγU, hN, hN'⟩ := hEps U hUn hUo 0
  obtain ⟨A, hAO, hAb, hA1⟩ := hA γ hγU
  obtain ⟨a, ha⟩ := hDE z hz hp γ m hm2 hN hN' n (fun i j => A i j ^ q ^ m)
    (fun i j => pow_mem (hAO i j) _) (fun i j => by
      rw [sub_delta]
      exact pow_dvd_pow_of_dvd (hA1 i j) _)
  have hγ : γ ∈ G' := hUG hγU
  obtain ⟨a', ha'⟩ := hLift z hz hp G' hG' hGo n (fun i => b i ^ q ^ m) (d ^ q ^ m) (pow_ne m hd0)
    (pow_mem hdO _) (fun i => pow_mem (hb i) _)
    (fun c hc hs i => by
      have hs' : ∑ i, (rt m (c i) * b i) ^ q ^ m = 0 := by
        simpa [mul_pow, frobeniusRoot_pow] using hs
      rw [← sum_pow_char_pow_tilt] at hs'
      have h0 : ∑ i, rt m (c i) * b i = 0 := pow_inj m (by
        rw [hs', zero_pow (pow_ne_zero _ (Fact.out : q.Prime).ne_zero)])
      have := hind (fun i => rt m (c i)) (fun i => frobeniusRoot_mem_fixR (hc i) m) h0 i
      rw [← frobeniusRoot_pow m (c i)]
      rw [show rt m (c i) = 0 from this, zero_pow (pow_ne_zero _ (Fact.out : q.Prime).ne_zero)])
    (fun x hx => by
      obtain ⟨c, hc, hdc⟩ := hspan (rt m x) (frobeniusRoot_mem_fixR hx m)
      refine ⟨fun i => c i ^ q ^ m, fun i => pow_mem (hc i) _, ?_⟩
      have e := congrArg (fun y => y ^ q ^ m) hdc
      simp only [mul_pow, frobeniusRoot_pow, sum_pow_char_pow_tilt] at e
      simpa [mul_pow] using e)
    γ hγ (fun i j => A i j ^ q ^ m) (fun i j => pow_mem (hAO i j) _)
    (fun i => by
      rw [map_pow, hAb i, sum_pow_char_pow_tilt]
      simp [mul_pow])
    a ha
  exact ⟨m, γ, a', hm2, hγ, hN, hN', ha'⟩
