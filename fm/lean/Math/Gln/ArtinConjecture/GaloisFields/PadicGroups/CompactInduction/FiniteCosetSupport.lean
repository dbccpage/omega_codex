import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.InvariantPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.NearAndFarCosets
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InvariantFunctionalFiniteCosets
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b

theorem main : CSuppSt := by
  intro x n e ϖ ψ₀ β L σ₁ T lam m hn he h hψ hβ hL hT hran heq hinv
  obtain ⟨a₀, ha₀, heig⟩ := hL
  have hM1 : 1 ≤ m + 1 := by omega
  obtain ⟨C, hC⟩ := near (n := n) h ((n + 1) * (m + 1))
  refine ⟨C, fun g a hsupp hne => ?_⟩
  by_contra hnot
  obtain ⟨P, Q, v, hg⟩ := cartan h g
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  have hmin' : ∀ i, v i₀ ≤ v i := fun i => hmin i (Finset.mem_univ i)
  obtain ⟨j₀, hj₀⟩ : ∃ j, v i₀ + (((n + 1) * (m + 1) : ℕ) : ℤ) ≤ v j := by
    by_contra hc
    push Not at hc
    apply hnot
    rw [hg]
    exact hC P Q v (v i₀) fun i => ⟨hmin' i, hc i⟩
  obtain ⟨S, hSi, hSj, hgap⟩ := gap v hM1 hmin' hj₀
  have hgap' : ∀ a b, S a → ¬ S b → (m : ℤ) ≤ v b - v a := fun a b ha hb => by
    have := hgap a b ha hb
    omega
  have hex : ∀ w : L.V, ∃ b : σ₁.V, T b = CosetSupportedFunction L w := fun w => by
    have := Fa_mem_cIndSet L w
    rw [← hran] at this
    exact this
  choose A hA using hex
  have hFa : ∀ (w : L.V) (y : x.G n), y ∈ CenterMulIntegralPoints x n → CosetSupportedFunction L w y = L.ρ y w := fun w y hy => if_pos hy
  have hFn : ∀ (w : L.V) (y : x.G n), y ∉ CenterMulIntegralPoints x n → CosetSupportedFunction L w y = 0 := fun w y hy => if_neg hy
  have hadd : ∀ p q, A (p + q) = A p + A q := fun p q => hT (by
    rw [map_add, hA, hA, hA]
    funext y
    by_cases hy : y ∈ CenterMulIntegralPoints x n <;> simp [hFa, hFn, hy])
  have hsmul : ∀ (r : ℂ) p, A (r • p) = r • A p := fun r p => hT (by
    rw [map_smul, hA, hA]
    funext y
    by_cases hy : y ∈ CenterMulIntegralPoints x n <;> simp [hFa, hFn, hy])
  let μ : L.V →ₗ[ℂ] ℂ :=
    { toFun := fun w => lam (σ₁.π g⁻¹ (A w))
      map_add' := fun p q => by rw [hadd, map_add, map_add]
      map_smul' := fun r p => by rw [hsmul, map_smul, map_smul]; rfl }
  have hact : ∀ u ∈ CenterMulIntegralPoints x n, ∀ w, σ₁.π u (A w) = A (L.ρ u w) := fun u hu w => hT (by
    funext y
    rw [heq, hA, hA]
    by_cases hy : y ∈ CenterMulIntegralPoints x n
    · rw [hFa _ _ (centreCompact_mul_mem hy hu), hFa _ _ hy, rho_mul L hy hu]
    · rw [hFn _ _ hy, hFn]
      intro hyu
      apply hy
      have := centreCompact_mul_mem hyu (centreCompact_inv_mem hu)
      rwa [mul_inv_cancel_right] at this)
  have hzero : ∀ k : ZKs x n, μ (L.ρ k a₀) = 0 := fun k => by
    have hk : (k : x.G n) ∈ CenterMulIntegralPoints x n := k.2
    obtain ⟨β', hβ', hBY⟩ := levelCharacter_conj_centreCompact (ϖ := ϖ) (e := e) ψ₀ hβ hk
    obtain ⟨X, Y, u, hX, hY, hχ⟩ := far (e := e) h hψ hβ' P Q v S hSi hSj hgap'
    rw [← hg] at hY
    obtain ⟨Z, hZ, hθ⟩ := hBY X u hX
    have hu : u ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm h (by omega) hX
    have hc' : (k : x.G n)⁻¹ * u * k ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm h (by omega) hZ
    have hev : L.ρ u (L.ρ k a₀) = thetaV ψ₀ β' X • L.ρ k a₀ := by
      rw [← rho_mul L hu hk, show u * (k : x.G n) = k * ((k : x.G n)⁻¹ * u * k) by group,
        rho_mul L hk hc', heig Z _ hZ, map_smul, hθ]
    have key : μ (L.ρ u (L.ρ k a₀)) = μ (L.ρ k a₀) := by
      show lam (σ₁.π g⁻¹ (A _)) = lam (σ₁.π g⁻¹ (A _))
      rw [← hact u hu, ← Module.End.mul_apply, ← map_mul,
        show g⁻¹ * u = (g⁻¹ * u * g) * g⁻¹ by group, map_mul, Module.End.mul_apply]
      exact hinv Y _ hY _
    rw [hev, map_smul, smul_eq_mul] at key
    have h2 : (thetaV ψ₀ β' X - 1) * μ (L.ρ k a₀) = 0 := by rw [sub_mul, key, one_mul, sub_self]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (sub_eq_zero.1 h3) hχ
    · exact h3
  have hμ : μ = 0 := LinearMap.ext_on_range (span_orbit L ha₀) hzero
  apply hne
  have hA' : a = A (T a 1) := hT (by
    rw [hA]
    funext y
    by_cases hy : y ∈ CenterMulIntegralPoints x n
    · have hm : T a ∈ cIndSet L := hran ▸ Set.mem_range_self a
      rw [hFa _ _ hy, ← hm.1 y hy 1, mul_one]
    · rw [hFn _ _ hy]
      by_contra hc
      exact hy (hsupp y hc))
  rw [hA']
  exact congrArg (fun f : L.V →ₗ[ℂ] ℂ => f (T a 1)) hμ

end ArtinGaloisProofs.InvariantFunctionalFiniteCosets

theorem ArtinGalois.EllipticWhittakerLocal.compactSupportOfMackey_holds : ArtinGalois.EllipticWhittakerLocal.CompactSupportOfMackey := by
  unfold ArtinGalois.EllipticWhittakerLocal.CompactSupportOfMackey
  intro _ _
  exact ArtinGaloisProofs.InvariantFunctionalFiniteCosets.main
