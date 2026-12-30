import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrobeniusReciprocityDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrobeniusReciprocitySurjective
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.CompactInduction
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFieldsProofs.StepFrameModP
open CategoryTheory ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFieldsProofs.FineGroupModule

variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (S : Set (Pl K)) (δ : Fin n → (Af K)ˣ →* Rˣ)

variable {S} {T : Set (Pl K)} {F : Type} [AddCommGroup F] [Module R F] {V : Rep.{0} R (GroupTimesTorus n M K)} (e : V ≅ 𝔫.basic R S F)

theorem sub_supp (hδ : IsChar p S δ) {h : GA K n → V} (hh : h ∈ indSub (torRel X S δ B id) V) :
    ∃ C, IsCompact C ∧ ∀ g, (∀ b ∈ {b : GA K n × Unit × R | b.1 ∈ 𝔫.fine X S ∧ b.2.2 = blockDiagonalScalar X 𝔫 S δ b.1}, g * b.1 ∉ C) →
      evalOneCompIso 𝔫 e (h g) = 0 := by
  obtain ⟨hrel, hsm, C₁, hC₁, hsupp⟩ := hh
  have fin : B.V.Finite := fin_V 𝔫
  have hBS : B.V ⊆ S := 𝔫.wild.trans hδ.lev.wild
  have hfin : (h '' C₁).Finite := by
    let _ : TopologicalSpace V := ⊥
    have : DiscreteTopology V := ⟨rfl⟩
    exact (hC₁.image (ArtinAllFields.Cx.Ind.lc_of_smooth hsm).continuous).finite_of_discrete
  have hs2 : ∀ v : V, ∃ C₂ : Set (GroupTimesTorus n M K), IsCompact C₂ ∧
      ∀ z, (∀ m ∈ {b : GroupTimesTorus n M K × Unit × R | b.1 ∈ 𝔫.set S ∧ b.2.2 = 1}, z * m.1 ∉ C₂) → (e.hom.hom v).1 z = 0 :=
    fun v => (e.hom.hom v).2.2.2
  choose C₂ hC₂ hC₂s using hs2
  have hD : IsCompact (⋃ v ∈ h '' C₁, C₂ v) := hfin.isCompact_biUnion fun v _ => hC₂ v
  have hs : Continuous (sect X S fin) := by
    have := (levi_spec X fin).1
    unfold sect cut; fun_prop
  refine ⟨C₁ * sect X S fin '' (⋃ v ∈ h '' C₁, C₂ v), hC₁.mul (hD.image hs), fun g hg => ?_⟩
  by_contra hne
  have hex : ¬ ∀ b ∈ torRel X S δ B id, g * b.1 ∉ C₁ := fun hall => hne (by rw [hsupp g hall, map_zero])
  push_neg at hex
  obtain ⟨⟨x₀, a₀, c₀⟩, hb, hgx⟩ := hex
  have hrel' := hrel _ hb g
  obtain ⟨-, t₁, ht₁, ha₀⟩ := hb
  have htri : B.IsTri X (part S x₀) a₀.1 a₀.2 := by
    have e2 : a₀.2 = t₁ := ha₀
    rw [e2]; exact ht₁
  have hval : evalOneCompIso 𝔫 e (h g) = c₀ • (e.hom.hom (h (g * x₀))).1 a₀⁻¹ := by
    rw [← hrel', LinearMap.map_smul]
    congr 1
    change ((e.hom.hom (V.ρ a₀ (h (g * x₀)))).1 1 : F) = _
    rw [Rep.hom_comm_apply]
    change (e.hom.hom (h (g * x₀))).1 (a₀⁻¹ * 1) = _
    rw [mul_one]
  have hne' : (e.hom.hom (h (g * x₀))).1 a₀⁻¹ ≠ 0 := fun h0 => hne (by rw [hval, h0, smul_zero])
  have hex2 : ¬ ∀ m ∈ {b : GroupTimesTorus n M K × Unit × R | b.1 ∈ 𝔫.set S ∧ b.2.2 = 1}, a₀⁻¹ * m.1 ∉ C₂ (h (g * x₀)) :=
    fun hall => hne' (hC₂s _ _ hall)
  push_neg at hex2
  obtain ⟨⟨m, mu, mr⟩, ⟨hm, -⟩, hmC⟩ := hex2
  have hdD : a₀⁻¹ * m ∈ ⋃ v ∈ h '' C₁, C₂ v := Set.mem_biUnion ⟨g * x₀, hgx, rfl⟩ hmC
  have hca : cut S B a₀ = a₀ := cut_of_tri hBS htri
  have hy : x₀ * sect X S fin (a₀⁻¹ * m) ∈ 𝔫.fine X S := by
    refine ⟨cut S B m, cut_mem_set 𝔫 S hm, ?_⟩
    have k := Par.tri_mul htri (tri_sect X S fin hBS (a₀⁻¹ * m))
    rw [map_mul]
    have e1 : cut S B (a₀⁻¹ * m) = a₀⁻¹ * cut S B m := by rw [cut_mul₂, cut_inv₂, hca]
    rw [e1] at k
    convert k using 1
    · simp
    · funext i; simp
  refine hg ⟨x₀ * sect X S fin (a₀⁻¹ * m), (), blockDiagonalScalar X 𝔫 S δ (x₀ * sect X S fin (a₀⁻¹ * m))⟩ ⟨hy, rfl⟩ ?_
  rw [← mul_assoc]
  exact Set.mul_mem_mul hgx ⟨_, hdD, rfl⟩


end ArtinAllFieldsProofs.StepFrameModP
