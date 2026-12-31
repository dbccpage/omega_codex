import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.WeightOneHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology Filter Pointwise
open AbsoluteGrothendieck.L0 (chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem tw_loc (hP : ProP p F) {Γ : Type} [Group Γ] [TopologicalSpace Γ] (ρ : Γ →* MulAut F)
    (hc : Continuous fun q : Γ × F => ρ q.1 q.2) (χ : Γ → ℤ_[p]) (hχ : Continuous χ) (hχ1 : χ 1 = 1)
    {J : Type} [Finite J] (y : J → F) (g : F)
    (hmk : ∀ σ : Γ, ∃ (j : J) (T : F), IsPadicPower₄ p (y j) (χ σ) (T⁻¹ * ρ σ g * T)) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) : ∀ᶠ σ in 𝓝 (1 : Γ), ∃ w ∈ V, IsPadicPower₄ p g (χ σ) (w⁻¹ * ρ σ g * w) := by
  choose E hE hE1 _ using fun j : J => exists_padicInt_hom_range_cyc p hP (y j)
  have key : ∀ j : J, ∀ᶠ σ in 𝓝 (1 : Γ), ∀ T : F, T⁻¹ * ρ σ g * T = E j (Multiplicative.ofAdd (χ σ)) →
      T ∈ (V : Set F) * {a : F | a * y j * a⁻¹ = g} := fun j => by
    have hK : IsOpen ((V : Set F) * {a : F | a * y j * a⁻¹ = g}) := hV.mul_right
    let Z : Set (Γ × F) := {q | q.2⁻¹ * ρ q.1 g * q.2 = E j (Multiplicative.ofAdd (χ q.1))} ∩
      {q | q.2 ∉ (V : Set F) * {a : F | a * y j * a⁻¹ = g}}
    have hZc : IsClosed Z := by
      refine IsClosed.inter (isClosed_eq ?_ ?_) (hK.isClosed_compl.preimage continuous_snd)
      · exact (continuous_snd.inv.mul (hc.comp (continuous_fst.prodMk continuous_const))).mul continuous_snd
      · exact (hE j).comp (continuous_ofAdd.comp (hχ.comp continuous_fst))
    refine eventually_nhds_iff.2 ⟨(Prod.fst '' Z)ᶜ, fun σ hσ T hT => ?_,
      (isClosedMap_fst_of_compactSpace Z hZc).isOpen_compl, ?_⟩
    · by_contra hn
      exact hσ ⟨(σ, T), ⟨hT, hn⟩, rfl⟩
    · rintro ⟨⟨σ, s⟩, ⟨hq1, hq2⟩, h1⟩
      obtain rfl : σ = 1 := h1
      have hq : s⁻¹ * ρ 1 g * s = E j (Multiplicative.ofAdd (χ 1)) := hq1
      rw [map_one, MulAut.one_apply, hχ1, hE1] at hq
      refine hq2 ⟨1, V.one_mem, s, ?_, one_mul s⟩
      show s * y j * s⁻¹ = g
      rw [← hq]
      group
  refine (eventually_all.2 key).mono fun σ h => ?_
  obtain ⟨j, T, hT⟩ := hmk σ
  obtain ⟨w, hw, a, ha, rfl⟩ := h j T (padicPower_unique hT ⟨E j, hE j, hE1 j, rfl⟩)
  refine ⟨w, hw, ?_⟩
  have h2 := padicPower_conj a hT
  rw [show a * y j * a⁻¹ = g from ha] at h2
  convert h2 using 1
  group

theorem tw_val {V : Subgroup F} (hV : IsOpen (V : Set F)) (φ : MulAut F) {g w : F} {u : ℤ_[p]} {m : ℕ}
    (hw : w ∈ V) (h : IsPadicPower₄ p g u (w⁻¹ * φ g * w)) (hm : g ^ m ∈ V) (ψ : F → ℂ_[p]) (hc : ContinuousOn ψ V)
    (ha : ∀ a ∈ V, ∀ b ∈ V, ψ (a * b) = ψ a + ψ b) : ψ (φ (g ^ m)) = GaussFieldAbelConverse.zc p u * ψ (g ^ m) := by
  obtain ⟨E, hE, hg, hu⟩ := h
  have hpow : ∀ a : ℤ_[p], E (Multiplicative.ofAdd a) ^ m = E (Multiplicative.ofAdd (a * m)) := fun a => by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
  have hy : g ^ m = E (Multiplicative.ofAdd (m : ℤ_[p])) := by
    have := hpow 1
    rwa [one_mul, hg] at this
  obtain ⟨h1, h2⟩ := continuous_hom_padicInt_linear_on_line p V hV E hE m (hy ▸ hm) ψ hc ha u
  have hρ : φ (g ^ m) = w * E (Multiplicative.ofAdd (u * m)) * w⁻¹ := by
    rw [map_pow, ← hpow, hu, ← conj_pow]
    congr 1
    group
  have h0 : ψ 1 = 0 := by
    have := ha 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    linear_combination -this
  have h3 := ha w hw w⁻¹ (V.inv_mem hw)
  rw [mul_inv_cancel, h0] at h3
  rw [hρ, ha _ (V.mul_mem hw h1) _ (V.inv_mem hw), ha _ hw _ h1, h2, hy]
  linear_combination -h3

theorem tw_van (hP : ProP p F) {V : Subgroup F} (hV : IsOpen (V : Set F)) {ν z : F} (hν : ν ∈ V) (hz : z ∈ Cyc ν)
    (ψ : F → ℂ_[p]) (hc : ContinuousOn ψ V) (ha : ∀ a ∈ V, ∀ b ∈ V, ψ (a * b) = ψ a + ψ b) (h0 : ψ ν = 0) :
    ψ z = 0 := by
  obtain ⟨u, E, hE, rfl, rfl⟩ := exists_padicPower_of_mem_cyc hP hz
  have := (continuous_hom_padicInt_linear_on_line p V hV E hE 1 hν ψ hc ha u).2
  rwa [mul_one, h0, mul_zero] at this

end
end AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
