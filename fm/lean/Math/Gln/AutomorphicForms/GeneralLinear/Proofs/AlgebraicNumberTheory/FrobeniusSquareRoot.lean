import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.SquareRootSign

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.FrobeniusSquareRoot
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.NumberFieldPlaces

theorem main : St_leg → St_frobSq := by
  intro hleg k L _ _ _ _ _ _ d δ hδ W h2d
  have hint : IsIntegral ℤ δ := by
    apply IsIntegral.of_pow (n := 2) two_pos
    rw [hδ]
    exact (RingOfIntegers.isIntegral_coe d).algebraMap
  set δ' : 𝓞 L := ⟨δ, hint⟩ with hδ'def
  have hδ' : δ' ^ 2 = algebraMap (𝓞 k) (𝓞 L) d := by
    apply RingOfIntegers.coe_injective
    exact hδ
  have hnot := two_delta_not_mem d δ' hδ' W h2d
  refine ⟨fun s hs => ?_, fun σ hF => ?_⟩
  · show ((s • δ' : 𝓞 L) : L) = (δ' : L)
    rcases sign d δ' hδ' s with h | h
    · rw [h]
    · exfalso
      apply hnot
      have hm := W.asIdeal.neg_mem_iff.mpr (hs δ')
      convert hm using 1
      rw [h]; ring
  · set v := W.under (𝓞 k) with hv
    have h2 : (2 : 𝓞 k) ∉ v.asIdeal := fun h => h2d (Ideal.mul_mem_right _ _ h)
    have hd : d ∉ v.asIdeal := fun h => h2d (Ideal.mul_mem_left _ _ h)
    obtain ⟨e, he, hle, hpow⟩ := ((hleg k v).2.2 h2).2.2 d hd
    have hodd := card_odd v h2
    have habs : Ideal.absNorm v.asIdeal = Nat.card (𝓞 k ⧸ v.asIdeal) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [habs] at hpow
    set q := Nat.card (𝓞 k ⧸ v.asIdeal) with hq
    have hF' : σ • δ' - δ' ^ q ∈ W.asIdeal := by
      have := hF δ'
      simp only [MulSemiringAction.toAlgHom_apply] at this
      exact this
    have hpow' : algebraMap (𝓞 k) (𝓞 L) (d ^ (q / 2) - e) ∈ W.asIdeal := hpow
    have hqe : δ' ^ q = δ' * algebraMap (𝓞 k) (𝓞 L) (d ^ (q / 2)) := by
      rw [map_pow, ← hδ', ← pow_mul]
      conv_lhs => rw [show q = 2 * (q / 2) + 1 by omega]
      ring
    have hkey : σ • δ' - (e : 𝓞 L) * δ' ∈ W.asIdeal := by
      have := W.asIdeal.add_mem hF' (W.asIdeal.mul_mem_left δ' hpow')
      convert this using 1
      rw [hqe, map_sub, map_intCast]
      ring
    rcases sign d δ' hδ' σ with h | h <;> rcases he with he1 | he1 <;> subst he1
    · left
      exact ⟨by show ((σ • δ' : 𝓞 L) : L) = (δ' : L); rw [h], by simpa using hle⟩
    · exfalso
      apply hnot
      convert hkey using 1
      rw [h]; push_cast; ring
    · exfalso
      apply hnot
      have hm := W.asIdeal.neg_mem_iff.mpr hkey
      convert hm using 1
      rw [h]; push_cast; ring
    · right
      exact ⟨by show ((σ • δ' : 𝓞 L) : L) = -(δ' : L); rw [h]; rfl, by simpa using hle⟩

end GeneralLinearForms.Proofs₂.FrobeniusSquareRoot
