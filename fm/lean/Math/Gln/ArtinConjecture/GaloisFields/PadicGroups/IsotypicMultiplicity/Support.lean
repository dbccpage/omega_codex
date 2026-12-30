import Gln.ArtinConjecture.GaloisFields.PadicGroups.IsotypicMultiplicity.WeightSpaces
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.a5_e1e
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem map_residue_inv_mul_map_residue_eq_one {k : x.G n} {A B : IntegralLocalMatrix x n} (hA : A.map (fun y => (y : x.K)) = k.val)
    (hB : B.map (fun y => (y : x.K)) = (k⁻¹).val) : B.map (res x) * A.map (res x) = 1 := by
  have hBA1 : B * A = 1 := by
    have : (B * A).map (cO x) = (1 : IntegralLocalMatrix x n).map (cO x) := by
      rw [Matrix.map_mul, ← map_coe_eq_map_integerInclusion, ← map_coe_eq_map_integerInclusion, hA, hB, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.map_injective Subtype.val_injective this
  rw [← Matrix.map_mul, hBA1, Matrix.map_one _ (map_zero _) (map_one _)]

theorem Orb_charpoly {δ γ : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hγ : γ ∈ Orb δ) : γ.charpoly = δ.charpoly := by
  obtain ⟨k, A, B, _, hA, hB, rfl⟩ := hγ
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, map_residue_inv_mul_map_residue_eq_one hA hB, Matrix.one_mul]

theorem Wt_ne_bot {L : Lam x n} {e : ℕ} {ϖ : x.Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ}
    {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hL : L.Has e ϖ ψ₀ β) : CharacterEigenspace₂ L e ϖ ψ₀ β ≠ ⊥ := by
  obtain ⟨v, hv0, hv⟩ := hL
  intro hb
  have hm : v ∈ CharacterEigenspace₂ L e ϖ ψ₀ β := hv
  rw [hb] at hm
  exact hv0 ((Submodule.mem_bot ℂ).1 hm)

section cind
variable {σ : LocalCorrespondence.Irr x n} {L : Lam x n} {T : σ.V →ₗ[ℂ] (x.G n → L.V)}

theorem T_left (hR : Set.range T = cIndSet L) (a : σ.V) {k : x.G n} (hk : k ∈ CenterMulIntegralPoints x n) (g : x.G n) :
    T a (k * g) = L.ρ k (T a g) := by
  have hc : T a ∈ cIndSet L := hR ▸ ⟨a, rfl⟩
  exact hc.1 k hk g

theorem supp (hA : OnlyCenterCompactIntertwines) {e : ℕ} (he : 2 ≤ e) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ}
    (hψ : ψ₀ ≠ 1) {β β' : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hβ : Irreducible β.charpoly)
    (hβ' : Irreducible β'.charpoly) (hL : L.Has e ϖ ψ₀ β) (hR : Set.range T = cIndSet L)
    (hπ : ∀ g a h, T (σ.π g a) h = T a (h * g)) {a : σ.V} (ha : ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ₀ β' σ a) {g : x.G n}
    (hg : g ∉ CenterMulIntegralPoints x n) : T a g = 0 := by
  have htop := span_top L he hϖ ψ₀ β (Wt_ne_bot hL)
  let I := {p : IntegralLocalMatrix x n × IntegralLocalMatrix x n × x.G n // InCongruenceSubgroup₂ ϖ (e - 1) p.1 p.2.2 ∧ InCongruenceSubgroup₂ ϖ (e - 1) p.2.1 (g⁻¹ * p.2.2 * g)}
  refine indep (I := I) (fun p => L.ρ p.1.2.2) (CharacterEigenspace₂ L e ϖ ψ₀) (fun γ p => thetaV ψ₀ γ p.1.1)
    (fun γ v hv p => hv _ _ p.2.1) (fun p => thetaV ψ₀ β' p.1.2.1) (OrbitFinset₂ β) ?_ (T a g) ?_ (by rw [htop]; trivial)
  · intro γ hγ
    have hirr : Irreducible γ.charpoly := by rw [Orb_charpoly (mem_orbitFinset₂.1 hγ)]; exact hβ
    obtain ⟨X, Y, h, h1, h2, h3⟩ := hA x n e ϖ ψ₀ γ β' he hϖ hψ hirr hβ' g hg
    exact ⟨⟨(X, Y, h), h1, h2⟩, h3⟩
  · rintro ⟨⟨X, Y, h⟩, h1, h2⟩
    show L.ρ h (T a g) = thetaV ψ₀ β' Y • T a g
    have e1 : h * g = g * (g⁻¹ * h * g) := by group
    rw [← T_left hR a (mem_ZK_of_inKm_pred hϖ he h1) g, e1, ← hπ, ha Y _ h2, map_smul]
    rfl

def isoSub (e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β' : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x))
    (σ : LocalCorrespondence.Irr x n) : Submodule ℂ σ.V where
  carrier := {a | ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ₀ β' σ a}
  add_mem' := by
    intro a b ha hb X h hh
    rw [map_add, ha X h hh, hb X h hh, smul_add]
  zero_mem' := by intro X h _; rw [map_zero, smul_zero]
  smul_mem' := by
    intro c a ha X h hh
    rw [map_smul, ha X h hh, smul_comm]

end cind
end ArtinGaloisProofs.a5_e1e
