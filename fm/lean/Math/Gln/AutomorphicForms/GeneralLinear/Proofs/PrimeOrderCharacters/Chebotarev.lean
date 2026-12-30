import Gln.AutomorphicForms.GeneralLinear.Proofs.PrimeOrderCharacters.FundamentalIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric Topology
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimeOrderChebotarev
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.NumberFieldPlaces GeneralLinearForms.PrimeOrderCharacters GeneralLinearForms.Proofs₂.PolePushforward

theorem main : DirichletAnalysis.St_pole → NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → NumberFieldPlaces.St_unr → EulerProductPoles.St_pair → St_cheb := by
  intro hpo hq hup hunr hpair Θ hΘ k L _ _ _ _ _ _ hae
  obtain ⟨hover, hsurj, hw⟩ := hup k L
  have hf : ∀ w : Pl L, 0 < w.asIdeal.inertiaDeg (𝓞 k) := fun w => (hw w).1
  obtain ⟨T, hT⟩ := hunr k L
  have hfin := Filter.eventually_cofinite.mp hae
  let S : Finset (Pl k) := T ∪ hfin.toFinset.image fun W => W.under (𝓞 k)
  obtain ⟨S', hO⟩ := hover S
  have hn0 : 0 < Module.finrank k L := Module.finrank_pos
  have hgood : ∀ W : Pl L, W.under (𝓞 k) ∉ S → W.asIdeal.inertiaDeg (𝓞 k) = 1 := by
    intro W hW
    by_contra h
    exact hW (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨W, hfin.mem_toFinset.mpr h, rfl⟩))
  have hcount : ∀ v ∉ S, {x : Pl L | x.under (𝓞 k) = v}.ncard = Module.finrank k L := by
    intro v hv
    obtain ⟨W, rfl⟩ := hsurj v
    have := ncard_places_above_mul_inertiaDeg_eq_finrank W (hT W (fun h => hv (Finset.mem_union_left _ h)))
    rwa [hgood W hv, mul_one] at this
  have h1 := hpair Θ hΘ L S' one one ((hΘ.api L).one S') ((hΘ.api L).one S')
  have h2 : HasSimplePoleOnLogDerivSeries (Ici 1) S' (ps 1 (res L (one : Sys k))) 1 := by
    have e : (if EqOff S' (one : Sys L) one then (1 : ℂ) else 0) = 1 := if_pos fun _ _ => rfl
    rw [e] at h1
    have e2 : (fun p => ps 1 (one : Sys L) p * conj (ps 1 (one : Sys L) p)) = ps 1 (res L (one : Sys k)) := by
      funext p; simp [ps, res, one]
    rw [← e2]; exact h1
  have h3 : HasSimplePoleOnLogDerivSeries (Ici 1) S (fun p => (Module.finrank k L : ℂ) * ps 1 (one : Sys k) p) 1 := by
    obtain ⟨g, hg, hev⟩ := h2
    refine ⟨g, hg, hev.mono fun x hx => ?_⟩
    refine hasSum_push (phi k L hf) hx ?_
    rintro ⟨v, m⟩
    by_cases hv : v ∈ S
    · refine ⟨∅, by simp, fun b hb _ => ?_, ?_⟩
      · exact src_zero S S' hO one x b (by rw [((phi_eq hf b v m).1 hb).1]; exact hv)
      · beta_reduce
        rw [tgt_zero S _ x (v, m) hv, Finset.sum_empty]
    · have hfs : {x : Pl L | x.under (𝓞 k) = v}.Finite :=
        Set.finite_of_ncard_pos (by rw [hcount v hv]; exact hn0)
      refine ⟨hfs.toFinset.image fun W => ((W, m) : PlaceExponentPair L), ?_, ?_, ?_⟩
      · intro b hb
        obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hb
        have hW' : W.under (𝓞 k) = v := hfs.mem_toFinset.mp hW
        rw [phi_eq]
        refine ⟨hW', ?_⟩
        rw [hgood W (by rw [hW']; exact hv), one_mul]
      · rintro ⟨u, j⟩ hb hnot
        obtain ⟨h1, h2⟩ := (phi_eq hf (u, j) v m).1 hb
        dsimp only at h1 h2
        exfalso; apply hnot
        rw [hgood u (by rw [h1]; exact hv), one_mul] at h2
        exact Finset.mem_image.mpr ⟨u, hfs.mem_toFinset.mpr h1, by rw [PNat.eq h2]⟩
      · beta_reduce
        rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
        have e : ∀ W ∈ hfs.toFinset, lw S' (ps 1 (res L (one : Sys k))) (W, m) * ((Qp (W, m) ^ (-x) : ℝ) : ℂ) =
            E one x v m := by
          intro W hW
          have hW' : W.under (𝓞 k) = v := hfs.mem_toFinset.mp hW
          rw [src_ne S S' hO one x W m (hw W).2 (by rw [hW']; exact hv), hW',
            hgood W (by rw [hW']; exact hv)]
          simp
        rw [Finset.sum_congr rfl e, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hfs, hcount v hv,
          nsmul_eq_mul]
        simp [lw, hv, ps, one, Qp, E] <;> ring
  have hP := hpo (PlaceExponentPair k) Qp (GeneralLinearForms.Proofs₂.IsobaricSumUniqueness.one_lt_placeNorm₄ hq)
  have h4 := hpair Θ hΘ k S one one ((hΘ.api k).one S) ((hΘ.api k).one S)
  have h5 : HasSimplePoleOnLogDerivSeries (Ici 1) S (ps 1 (one : Sys k)) 1 := by
    have e : (if EqOff S (one : Sys k) one then (1 : ℂ) else 0) = 1 := if_pos fun _ _ => rfl
    rw [e] at h4
    have e2 : (fun p => ps 1 (one : Sys k) p * conj (ps 1 (one : Sys k) p)) = ps 1 (one : Sys k) := by
      funext p; simp [ps, one]
    rw [← e2]; exact h4
  have h6 := hP.smul _ _ _ (Module.finrank k L : ℂ) h5
  have e3 : (fun p => (Module.finrank k L : ℂ) * lw S (ps 1 (one : Sys k)) p) =
      lw S (fun p => (Module.finrank k L : ℂ) * ps 1 (one : Sys k) p) := by
    funext p; simp only [lw]; split_ifs <;> ring
  rw [e3] at h6
  have h7 := hP.uniq _ _ _ h3 h6
  rw [mul_one] at h7
  exact_mod_cast h7.symm

end GeneralLinearForms.Proofs₂.PrimeOrderChebotarev
