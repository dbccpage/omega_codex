import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.IntegralBase
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)

omit [Fact (7 ≤ p)] [HasQuad K] in
theorem asmOver_box_aux {U : Subgroup (GL (Fin N) K × GL (Fin N) K)} {V : Set (GL (Fin N) K × GL (Fin N) K)} {h' : ℕ}
    (hU : ∀ k, k ∈ U ↔ (k.1, k.2⁻¹) ∈ V) (sub : V ⊆ Vec.cpt K N ×ˢ Vec.cpt K N) (hc : ∀ z, (Vec.cen N F z, Vec.cen N F z) ∈ U)
    (near : ∀ u ∈ lev K N h', ∀ v ∈ lev K N h', (u, v) ∈ U) {g a b : GL (Fin N) K}
    (hg : g ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N) (ha : a ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N) (hb : b ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N) :
    IsBox F h' {k | (a⁻¹ * k.1, g * k.2 * g⁻¹ * b⁻¹) ∈ V} := by
  have le : ∀ k : GL (Fin N) K × GL (Fin N) K, k ∈ V → k.1 ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N ∧ k.2 ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N := fun k m => Set.mem_prod.1 (sub m)
  have cc (z) (x : GL (Fin N) K) : Commute (Vec.cen N F z)⁻¹ x := Commute.inv_left (Circ.cen_comm F z x)
  refine ⟨fun k hk => ?_, fun k hk z u hu v hv => ?_⟩
  · obtain ⟨m1, m2⟩ := le (a⁻¹ * k.1, g * k.2 * g⁻¹ * b⁻¹) hk
    exact Set.mem_prod.2 ⟨(mul_mem_cancel_left (inv_mem ha)).1 m1,
      (mul_mem_cancel_left hg).1 ((mul_mem_cancel_right (inv_mem hg)).1 ((mul_mem_cancel_right (inv_mem hb)).1 m2))⟩
  have hk' : (a⁻¹ * k.1, (g * k.2 * g⁻¹ * b⁻¹)⁻¹) ∈ U := (hU _).2 (by rw [inv_inv]; exact hk)
  have mc : g * k.2 * g⁻¹ * b⁻¹ ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N := (le _ hk).2
  have hn := near u hu _ (Circ.conj_lev mc (inv_mem (Circ.conj_lev (mul_mem hb hg) hv)))
  have hall := (hU _).1 (mul_mem (mul_mem (hc z) hk') hn)
  simp only [Prod.mk_mul_mk] at hall
  have e1 : a⁻¹ * (Vec.cen N F z * k.1 * u) = Vec.cen N F z * (a⁻¹ * k.1) * u := by
    simp only [← mul_assoc, Circ.cen_comm F z a⁻¹]
  have e2 : g * (Vec.cen N F z⁻¹ * k.2 * v) * g⁻¹ * b⁻¹ =
      (Vec.cen N F z * (g * k.2 * g⁻¹ * b⁻¹)⁻¹ *
        (g * k.2 * g⁻¹ * b⁻¹ * (b * g * v * (b * g)⁻¹)⁻¹ * (g * k.2 * g⁻¹ * b⁻¹)⁻¹))⁻¹ := by
    rw [map_inv, show g * ((Vec.cen N F z)⁻¹ * k.2 * v) * g⁻¹ * b⁻¹ = g * (Vec.cen N F z)⁻¹ * (k.2 * v * g⁻¹ * b⁻¹) by group,
      ← (cc z g).eq]
    rw [mul_assoc _ g, (cc z _).eq]
    group
  show (a⁻¹ * (Vec.cen N F z * k.1 * u), g * (Vec.cen N F z⁻¹ * k.2 * v) * g⁻¹ * b⁻¹) ∈ V
  rw [e1, e2]
  exact hall

omit [Fact (7 ≤ p)] [HasQuad K] in
theorem asmOver_box (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∃ h', ∀ g ∈ Vec.cpt K N, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N,
    IsBox F h' (coset F 𝔉 j g a b) := by
  filter_upwards [𝔉.eventually_subgroup] with j ⟨U, hU, ho, _, sub, hc⟩
  have h1 : ((1, 1) : GL (Fin N) K × GL (Fin N) K) ∈ 𝔉.U j := by
    have := (hU 1).1 U.one_mem
    rwa [Prod.fst_one, Prod.snd_one, inv_one] at this
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (ho.mem_nhds h1)
  obtain ⟨hA', -, hA''⟩ := (basis_lev (K := K) (N := N)).1.mem_iff.1 hA
  obtain ⟨hB', -, hB''⟩ := (basis_lev (K := K) (N := N)).1.mem_iff.1 hB
  refine ⟨max hA' hB', fun g hg a ha b hb => asmOver_box_aux F hU sub hc (fun u hu v hv => (hU (u, v)).2 <|
    hAB ⟨hA'' (basis_lev.antitone (le_max_left _ _) hu), hB'' (basis_lev.antitone (le_max_right _ _) (inv_mem hv))⟩) hg ha hb⟩

end ArtinAllFieldsProofs.AnalyticPairing
