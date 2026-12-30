import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.FrobeniusExistence

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.NumberFieldUnramified
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.NumberFieldPlaces

theorem moves {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    (s : Gal(L/k)) (hs : s ≠ 1) : ∃ x : 𝓞 L, s • x ≠ x := by
  by_contra! h
  apply hs
  apply AlgEquiv.ext
  intro y
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 L) y
  have ha : s (algebraMap (𝓞 L) L a) = algebraMap (𝓞 L) L a :=
    congrArg (algebraMap (𝓞 L) L) (h a)
  have hb : s (algebraMap (𝓞 L) L b) = algebraMap (𝓞 L) L b :=
    congrArg (algebraMap (𝓞 L) L) (h b)
  rw [map_div₀, ha, hb]
  rfl

theorem main : St_q3 → St_unr := by
  intro hq3 k L _ _ _ _ _ _
  have hm : ∀ s : Gal(L/k), ∃ x : 𝓞 L, s ≠ 1 → s • x ≠ x := by
    intro s
    by_cases hs : s = 1
    · exact ⟨0, fun h => absurd hs h⟩
    · obtain ⟨x, hx⟩ := moves s hs
      exact ⟨x, fun _ => hx⟩
  choose x hx using hm
  set β : 𝓞 L := ∏ s ∈ Finset.univ.filter (fun s : Gal(L/k) => s ≠ 1), (s • x s - x s) with hβ
  have hβ0 : β ≠ 0 := by
    rw [hβ, Finset.prod_ne_zero_iff]
    intro s hs
    rw [Finset.mem_filter] at hs
    exact sub_ne_zero.mpr (hx s hs.2)
  set c : 𝓞 L := ∏ g : Gal(L/k), g • β with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Finset.prod_ne_zero_iff]
    intro g _ h0
    apply hβ0
    have h1 := congrArg (fun z : 𝓞 L => g⁻¹ • z) h0
    simpa using h1
  have hcinv : ∀ h : Gal(L/k), h • c = c := by
    intro h
    rw [hc, Finset.smul_prod']
    simp_rw [smul_smul]
    exact Fintype.prod_equiv (Equiv.mulLeft h) _ _ (fun g => rfl)
  obtain ⟨γ, hγ⟩ := Algebra.IsInvariant.isInvariant (A := 𝓞 k) (B := 𝓞 L) (G := Gal(L/k)) c hcinv
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    apply hc0
    rw [← hγ, map_zero]
  obtain ⟨T, hT, _⟩ := hq3 k γ hγ0
  refine ⟨T, fun W hW => ?_⟩
  rw [hT] at hW
  rw [Subgroup.eq_bot_iff_forall]
  intro s hs
  by_contra hs1
  apply hW
  change γ ∈ W.asIdeal.under (𝓞 k)
  rw [Ideal.under, Ideal.mem_comap, hγ]
  have hsβ : β ∈ W.asIdeal := by
    have hmem : s ∈ Finset.univ.filter (fun s : Gal(L/k) => s ≠ 1) := by simp [hs1]
    rw [hβ, ← Finset.mul_prod_erase _ _ hmem]
    exact Ideal.mul_mem_right _ _ (hs (x s))
  rw [hc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), one_smul]
  exact Ideal.mul_mem_right _ _ hsβ

end GeneralLinearForms.Proofs₂.NumberFieldUnramified
