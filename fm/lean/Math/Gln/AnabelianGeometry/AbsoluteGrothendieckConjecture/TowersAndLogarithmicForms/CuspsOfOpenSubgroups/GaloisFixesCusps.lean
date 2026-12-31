import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.GaloisOpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 Topology Filter Pointwise

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem eventually_exists_conjugator_mem_open {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] (ρ : Γ →* MulAut F)
    (hc : Continuous fun q : Γ × F => ρ q.1 q.2) (χ : Γ → ℤ_[p]) (hχ : Continuous χ) (hχ1 : χ 1 = 1)
    (E : Multiplicative ℤ_[p] →* F) (hE : Continuous E) (g : F) (hg : E (Multiplicative.ofAdd 1) = g)
    (hmk : ∀ σ : Γ, ∃ T : F, ρ σ g = T * E (Multiplicative.ofAdd (χ σ)) * T⁻¹)
    (hcent : ∀ s : F, s * g * s⁻¹ = g → s ∈ Cyc g) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∀ᶠ σ in 𝓝 (1 : Γ), ∃ w ∈ V, ρ σ g = w * E (Multiplicative.ofAdd (χ σ)) * w⁻¹ := by
  have hK : IsOpen ((V : Set F) * (Cyc g : Set F)) := hV.mul_right
  let Z : Set (Γ × F) := {q | ρ q.1 g = q.2 * E (Multiplicative.ofAdd (χ q.1)) * q.2⁻¹} ∩
      {q | q.2 ∉ (V : Set F) * (Cyc g : Set F)}
  have hZc : IsClosed Z := by
    refine IsClosed.inter (isClosed_eq ?_ ?_) ?_
    · exact hc.comp (continuous_fst.prodMk continuous_const)
    · exact (continuous_snd.mul (hE.comp (continuous_ofAdd.comp (hχ.comp continuous_fst)))).mul
        continuous_snd.inv
    · exact hK.isClosed_compl.preimage continuous_snd
  refine eventually_nhds_iff.2 ⟨(Prod.fst '' Z)ᶜ, ?_, (isClosedMap_fst_of_compactSpace Z hZc).isOpen_compl, ?_⟩
  · intro σ hσ
    obtain ⟨t, ht⟩ := hmk σ
    have htK : t ∈ (V : Set F) * (Cyc g : Set F) := by
      by_contra hn
      exact hσ ⟨(σ, t), ⟨ht, hn⟩, rfl⟩
    obtain ⟨m, hm, y, hy, rfl⟩ := htK
    refine ⟨m, hm, ?_⟩
    have hmem := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p E hE (Multiplicative.ofAdd (χ σ))
    rw [hg] at hmem
    have hcomm := mul_comm_of_mem_cyc₃ g hy hmem
    rw [ht, mul_inv_rev, mul_assoc m y, hcomm]
    group
  · rintro ⟨⟨σ, s⟩, ⟨hq1, hq2⟩, h1⟩
    have h1' : σ = 1 := h1
    subst h1'
    apply hq2
    have hq : ρ 1 g = s * E (Multiplicative.ofAdd (χ 1)) * s⁻¹ := hq1
    rw [map_one, MulAut.one_apply, hχ1, hg] at hq
    exact ⟨1, V.one_mem, s, hcent s hq.symm, one_mul s⟩

theorem hom_galois_subgroupCuspGenerator_eq_chi_mul (X : Ctx p) (A : Arith X) (V : Subgroup X.F) [Finite (X.F ⧸ V)] (hV : IsOpen (V : Set X.F)) :
    ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ U → (∀ v ∈ V, A.ρ1 σ v ∈ V) ∧
      ∀ (i : subgroupCusps V X.x) (ψ : X.F → ℂ_[p]), ContinuousOn ψ V →
        (∀ u ∈ V, ∀ u' ∈ V, ψ (u * u') = ψ u + ψ u') →
        ψ (A.ρ1 σ (subgroupCuspGenerator V X.x i)) = chi p σ * ψ (subgroupCuspGenerator V X.x i) := by
  obtain ⟨U1, hU1⟩ := exists_openSubgroup_action_mapsTo_open p A.G1_open A.ρ1 A.cont V hV
  have key : ∀ i : subgroupCusps V X.x, ∀ᶠ σ in 𝓝 (1 : A.G1), ∀ ψ : X.F → ℂ_[p], ContinuousOn ψ V →
        (∀ u ∈ V, ∀ u' ∈ V, ψ (u * u') = ψ u + ψ u') →
        ψ (A.ρ1 σ (subgroupCuspGenerator V X.x i)) = chi p σ * ψ (subgroupCuspGenerator V X.x i) := by
    intro i
    obtain ⟨e, he, he1, hmk⟩ := A.marked i.1
    set t := subgroupCuspConjugator V X.x i with ht
    let E : Multiplicative ℤ_[p] →* X.F := (MulAut.conj t).toMonoidHom.comp e
    have hEa : ∀ u, E u = t * e u * t⁻¹ := fun u => rfl
    have hE : Continuous E := (continuous_const.mul he).mul continuous_const
    have hg : E (Multiplicative.ofAdd 1) = t * X.x i.1 * t⁻¹ := by rw [hEa, he1]
    have hx1 : t * X.x i.1 * t⁻¹ ≠ 1 := fun h =>
      (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 i.1).1 (by simpa using h)
    have hself : t * X.x i.1 * t⁻¹ ∈ Cyc (t * X.x i.1 * t⁻¹) := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.mem_cyc_self₃ _
    have h := eventually_exists_conjugator_mem_open p A.ρ1 A.cont (fun σ => ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]))
      (padicCyclotomicChar_cont.comp continuous_subtype_val) (by simp) E hE _ hg
      (fun σ => by
        obtain ⟨s, hs⟩ := hmk σ
        refine ⟨A.ρ1 σ t * s * t⁻¹, ?_⟩
        rw [map_mul, map_mul, map_inv, hs, hEa]; group)
      (fun s hs => by
        have h2 := (cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 i.1 i.1 t (s * t) _ hx1 hself (by
          have : s * t * X.x i.1 * (s * t)⁻¹ = t * X.x i.1 * t⁻¹ := by rw [← hs]; simp only [hs]; rw [← hs]; group
          rw [this]; exact hself)).2
        rw [mem_cyc_conj_iff_conj_mem_cyc]; simpa [mul_assoc] using h2) V hV
    refine h.mono fun σ ⟨w, hw, hσ⟩ ψ hψc hψa => ?_
    set m := V.relIndex (Cyc (t * X.x i.1 * t⁻¹)) with hm
    have hpow : ∀ a : ℤ_[p], E (Multiplicative.ofAdd a) ^ m = E (Multiplicative.ofAdd (a * m)) := fun a => by
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
    have hy : subgroupCuspGenerator V X.x i = E (Multiplicative.ofAdd (m : ℤ_[p])) := by
      have := hpow 1
      rw [one_mul, hg] at this
      exact this
    have hyV : E (Multiplicative.ofAdd (m : ℤ_[p])) ∈ V := hy ▸ subgroupCuspGenerator_mem X.x V hV i
    obtain ⟨hm1, hm2⟩ := continuous_hom_padicInt_linear_on_line p V hV E hE m hyV ψ hψc hψa ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])
    have hρ : A.ρ1 σ (subgroupCuspGenerator V X.x i) =
        w * E (Multiplicative.ofAdd (((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) * m)) * w⁻¹ := by
      show A.ρ1 σ ((t * X.x i.1 * t⁻¹) ^ m) = _
      rw [map_pow, hσ, conj_pow, hpow]
    have h1 : ψ 1 = 0 := by
      have := hψa 1 V.one_mem 1 V.one_mem
      rw [mul_one] at this
      linear_combination -this
    have h2 := hψa w hw w⁻¹ (V.inv_mem hw)
    rw [mul_inv_cancel, h1] at h2
    rw [hρ, hψa _ (V.mul_mem hw hm1) _ (V.inv_mem hw), hψa _ hw _ hm1, hm2, hy]
    unfold chi
    linear_combination -h2
  obtain ⟨U2, hU2⟩ := exists_openSubgroup_forall_of_eventually_nhds_one p A.G1 A.G1_open _ (eventually_all.2 key)
  exact ⟨U1 ⊓ U2, fun σ hσ => ⟨hU1 σ hσ.1, hU2 σ hσ.2⟩⟩

end
end AbsoluteGrothendieck.CrossedProductTowers.CP
