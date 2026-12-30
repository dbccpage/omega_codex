import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.FiniteSocle
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.Span
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyVersal ArtinAllFields.Gal.Framed
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {D : Setting p} {Z : Set (Place p)} {j : ℕ} {y : Arc p n}

def powerSeriesRepresentation (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) : D.K.G →* Mat n (PowerSeries (ZMod p)) where
  toFun g := y ↑g
  map_one' := y_one hy
  map_mul' g h := y_mul hy (K_le_k g.2) (K_le_k h.2)

theorem powerSeriesRepresentation_apply (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) (g : D.K.G) : powerSeriesRepresentation hy g = y ↑g := rfl

theorem near (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) {S₀ : D.K.Lev} {z : DualPowerSeriesCochain D n} (hz : IsTorsionDualCocycle y S₀ z) (g : D.K.G)
    (a : PowerSeries (ZMod p)) :
    ∃ M : LimitField p, ∀ h : D.K.G, (h : 𝔾 p) ∈ M → z (g * h) (a • y ↑(g * h)) = z g (a • y ↑g) := by
  classical
  obtain ⟨V, hVo, hV1, hV⟩ := hz.lc (a • y ↑g)
  obtain ⟨N, hN⟩ := hz.tor
  obtain ⟨Nm, -, -, hcont⟩ := hy.cont
  have hgk : (g : 𝔾 p) ∈ D.k := K_le_k g.2
  set J := Ring.jacobson (PowerSeries (ZMod p))
  have hJ : J ≤ Ideal.span {(PowerSeries.X : PowerSeries (ZMod p))} := by
    rw [← PowerSeries.maximalIdeal_eq_span_X]
    exact Ring.jacobson_le_of_isMaximal _
  have key : ∀ e ∈ J ^ N • Nm, ∃ e' : Mat n (PowerSeries (ZMod p)), e = (PowerSeries.X : PowerSeries (ZMod p)) ^ N • e' := by
    intro e he
    have hle : J ^ N • Nm ≤ (PowerSeries.X : PowerSeries (ZMod p)) ^ N • (⊤ : Submodule (PowerSeries (ZMod p)) (Mat n (PowerSeries (ZMod p)))) := by
      rw [← Submodule.ideal_span_singleton_smul, ← Ideal.span_singleton_pow]
      exact Submodule.smul_mono (Ideal.pow_right_mono hJ N) le_top
    obtain ⟨e', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (hle he)
    exact ⟨e', rfl⟩
  set U : Set D.k := {t' | y ↑t' - y ↑g ∈ J ^ N • Nm}
  have hU : U ∈ nhds (⟨g, hgk⟩ : D.k) := hcont N ⟨g, hgk⟩
  have hU' : Subtype.val '' U ∈ nhds (g : 𝔾 p) := (D.k.isOpen.isOpenMap_subtype_val).image_mem_nhds hU
  have hW₁ : (fun x : 𝔾 p => (g : 𝔾 p) * x) ⁻¹' (Subtype.val '' U) ∈ nhds (1 : 𝔾 p) := by
    refine (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds ?_
    simpa using hU'
  have hW₂ : Subtype.val '' V ∈ nhds (1 : 𝔾 p) := by
    refine IsOpen.mem_nhds ((D.K.K.isOpen).isOpenMap_subtype_val V hVo) ⟨1, hV1, rfl⟩
  obtain ⟨C, hC, h1C, hCW⟩ := (isTopologicalBasis_isClopen (X := 𝔾 p)).mem_nhds_iff.1 (Filter.inter_mem hW₁ hW₂)
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hC h1C
  refine ⟨H, fun h hh => ?_⟩
  obtain ⟨⟨t', ht'U, ht'⟩, ⟨h', hh'V, hh'⟩⟩ := hCW (hH hh)
  have hhV : h ∈ V := by
    have : h' = h := Subtype.ext hh'
    rwa [← this]
  obtain ⟨e', he'⟩ := key _ ht'U
  have ht2 : (t' : 𝔾 p) = ↑g * ↑h := ht'
  have hy' : y ↑(g * h) = y ↑g + (PowerSeries.X : PowerSeries (ZMod p)) ^ N • e' := by
    rw [Subgroup.coe_mul, ← ht2, ← he']; abel
  rw [hy', smul_add, map_add, smul_comm, hN, add_zero]
  exact hV g h hhV

theorem kills_Γ {A : D.Cls} {S₀ S₁ : A.Level} (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (h01 : S₀ ≤ S₁) {z : DualPowerSeriesCochain D n}
    (hz : IsTorsionDualCocycle y S₀.1 z) (hall : ∀ T : A.Level, S₁ ≤ T → KillsFrobeniusAtNewPrimes y S₀.1 T.1 z) :
    ∀ γ ∈ GammaSubgroupOf D, ∀ a : PowerSeries (ZMod p), z γ (a • y ↑γ) = 0 := by
  intro γ hγ a
  have hco : IsCo (powerSeriesRepresentation hy) (1 : D.K.G →* PowerSeries (ZMod p)) z := fun g h M => by
    simp [act, hz.co, powerSeriesRepresentation_apply]
  let c : D.K.G → ZMod p := fun g => z g (a • y ↑g)
  have hconj : ∀ h g : D.K.G, c (h * g * h⁻¹) = c g := fun h g => by
    have := hco.conj (g := g) rfl h a
    simpa [c, powerSeriesRepresentation_apply] using this
  have hin : ∀ (b i : D.K.G) (w : Place p), w ∉ S₀.1.set → (i : 𝔾 p) ∈ w.I → c (b * i) = c b := by
    intro b i w hw hi
    have hyi : y ↑i = 1 := y_unr hy hw hi (K_le_k i.2)
    have hzi : z i = 0 := hz.un i ⟨w, hw, hi⟩
    simp only [c]
    rw [Subgroup.coe_mul, y_mul hy (K_le_k b.2) (K_le_k i.2), hyi, mul_one, hz.co, hzi]
    simp
  obtain ⟨M, hM⟩ := near hy hz γ a
  have hγΓ : (γ : 𝔾 p) ∈ D.Γ := (Subgroup.mem_subgroupOf).1 hγ
  obtain ⟨v, S, hS, hv1, hv2, φ, hφM, hφ⟩ := detect S₀ S₁ h01 c hconj hin hγΓ M
  have e := hM (γ⁻¹ * φ) (by simpa using hφM)
  rw [mul_inv_cancel_left] at e
  have h0 : c (frob v.1) = 0 := hall S hS v hv1 hv2 a
  show c γ = 0
  rw [← h0, ← hφ]
  exact e.symm

end ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
