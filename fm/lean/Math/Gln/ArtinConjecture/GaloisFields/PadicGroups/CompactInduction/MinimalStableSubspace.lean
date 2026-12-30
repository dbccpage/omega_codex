import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.FixedVectors
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1c
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n)

def TransformsByLevelCharacter (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (e : ℕ) (w : σ.V) : Prop :=
  ∀ (X : IntegralLocalMatrix x n) (g : x.G n), InCongruenceSubgroup₂ ϖ (e - 1) X g → σ.π g w = thetaV ψ₀ β X • w

def Good (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (e : ℕ)
    (W : Submodule ℂ σ.V) : Prop :=
  W ≤ Fix σ e ∧ (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n), ∀ v ∈ W, σ.π k v ∈ W) ∧ ∃ w ∈ W, w ≠ 0 ∧ TransformsByLevelCharacter σ ϖ ψ₀ β e w

variable {σ}

theorem iso_fix {e : ℕ} {ϖ : x.Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)}
    (he : 1 ≤ e) (hϖ : RamanujanSelberg.Unif x.v ϖ) {a : σ.V} (ha : ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ₀ β σ a) : a ∈ Fix σ e :=
  (mem_Fix σ e a).2 fun g hg => by
    obtain ⟨X, hX, h0⟩ := exists_inKm_residue_eq_zero_of_mem_congruence hϖ he hg
    rw [ha X g hX, h0]
    simp

theorem exists_min {ϖ : x.Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} {e : ℕ}
    (h : ∃ W, Good σ ϖ ψ₀ β e W) : ∃ W, Good σ ϖ ψ₀ β e W ∧
      ∀ W', Good σ ϖ ψ₀ β e W' → Module.finrank ℂ W ≤ Module.finrank ℂ W' := by
  have hex : ∃ d, ∃ W, Good σ ϖ ψ₀ β e W ∧ Module.finrank ℂ W = d := let ⟨W, hW⟩ := h; ⟨_, W, hW, rfl⟩
  obtain ⟨W, hW, hd⟩ := Nat.find_spec hex
  exact ⟨W, hW, fun W' hW' => hd ▸ Nat.find_min' hex ⟨W', hW', rfl⟩⟩

theorem min_irr {ϖ : x.Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} {e : ℕ}
    (he : 2 ≤ e) (hϖ : RamanujanSelberg.Unif x.v ϖ) {W : Submodule ℂ σ.V} (hW : Good σ ϖ ψ₀ β e W)
    (hmin : ∀ W', Good σ ϖ ψ₀ β e W' → Module.finrank ℂ W ≤ Module.finrank ℂ W')
    (U : Submodule ℂ σ.V) (hUW : U ≤ W) (hU : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n), ∀ v ∈ U, σ.π k v ∈ U) :
    U = ⊥ ∨ U = W := by
  by_contra hc
  push Not at hc
  haveI := fix_fd σ e
  haveI : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hW.1
  obtain ⟨P, hP1, hP2, hP3⟩ := proj σ e U hU
  obtain ⟨w, hwW, hw0, hwT⟩ := hW.2.2
  have hwF : w ∈ Fix σ e := hW.1 hwW
  have hTP : ∀ v : Fix σ e, TransformsByLevelCharacter σ ϖ ψ₀ β e v.1 → TransformsByLevelCharacter σ ϖ ψ₀ β e (P v).1 := fun v hv X g hg => by
    have hk : g ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ (mem_principalCongruenceSubgroup_of_inKm₃ hϖ (by omega) hg)
    rw [← hP3 g hk v]
    have : (⟨σ.π g v.1, fix_integralGLSubgroup σ hk v.2⟩ : Fix σ e) = thetaV ψ₀ β X • v := Subtype.ext (hv X g hg)
    rw [this, map_smul]; rfl
  by_cases hp : (P ⟨w, hwF⟩).1 = 0
  · let W' : Submodule ℂ σ.V := W ⊓ (LinearMap.ker P).map (Fix σ e).subtype
    have hGood : Good σ ϖ ψ₀ β e W' := by
      refine ⟨le_trans inf_le_left hW.1, fun k hk v hv => ?_, w, ⟨hwW, ⟨w, hwF⟩, ?_, rfl⟩, hw0, hwT⟩
      · obtain ⟨hvW, y, hy, rfl⟩ := hv
        refine ⟨hW.2.1 k hk _ hvW, ⟨σ.π k y.1, fix_integralGLSubgroup σ hk y.2⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hy ⊢
        exact Subtype.ext (by rw [hP3 k hk y, hy]; simp)
      · rw [SetLike.mem_coe, LinearMap.mem_ker]; exact Subtype.ext hp
    have hlt : W' < W := by
      refine lt_of_le_of_ne inf_le_left fun heq => ?_
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc.1
      have huW' : u ∈ W' := heq ▸ hUW hu
      obtain ⟨-, y, hy, rfl⟩ := huW'
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hy
      exact hu0 (by rw [Submodule.subtype_apply, ← hP2 y hu, hy]; rfl)
    exact absurd (hmin W' hGood) (not_le.2 (Submodule.finrank_lt_finrank_of_lt hlt))
  · have hGood : Good σ ϖ ψ₀ β e U := ⟨hUW.trans hW.1, hU, _, hP1 _, hp, hTP _ hwT⟩
    have hlt : U < W := lt_of_le_of_ne hUW hc.2
    exact absurd (hmin U hGood) (not_le.2 (Submodule.finrank_lt_finrank_of_lt hlt))

theorem exists_irr {ϖ : x.Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} {e : ℕ}
    (he : 2 ≤ e) (hϖ : RamanujanSelberg.Unif x.v ϖ) {a : σ.V} (ha0 : a ≠ 0) (ha : ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ₀ β σ a) :
    ∃ W : Submodule ℂ σ.V, W ≤ Fix σ e ∧ (∀ g ∈ CenterMulIntegralPoints x n, ∀ v ∈ W, σ.π g v ∈ W) ∧
      (∃ w ∈ W, w ≠ 0 ∧ TransformsByLevelCharacter σ ϖ ψ₀ β e w) ∧
      ∀ U : Submodule ℂ σ.V, U ≤ W → (∀ g ∈ CenterMulIntegralPoints x n, ∀ v ∈ U, σ.π g v ∈ U) → U = ⊥ ∨ U = W := by
  have h0 : Good σ ϖ ψ₀ β e (Fix σ e) :=
    ⟨le_rfl, fun k hk v hv => fix_integralGLSubgroup σ hk hv, a, iso_fix (by omega) hϖ ha, ha0, fun X g hg => ha X g hg⟩
  obtain ⟨W, hW, hmin⟩ := exists_min ⟨_, h0⟩
  refine ⟨W, hW.1, ZK_stable_of_integralGL_stable σ hW.2.1, hW.2.2, fun U hUW hU => min_irr he hϖ hW hmin U hUW
    fun k hk => hU k (integralGL_le_ZKs hk)⟩

end ArtinGaloisProofs.a5_e1c
