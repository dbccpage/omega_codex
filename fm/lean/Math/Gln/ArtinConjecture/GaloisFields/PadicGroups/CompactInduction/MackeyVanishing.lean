import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EigenvectorSums
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1b
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem rho_mul (L : Lam x n) {g k : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) (hk : k ∈ CenterMulIntegralPoints x n) (b : L.V) :
    L.ρ (g * k) b = L.ρ g (L.ρ k b) := by
  rw [L.mul g hg k hk, LinearMap.comp_apply]

theorem span_orbit (L : Lam x n) {a : L.V} (ha : a ≠ 0) :
    Submodule.span ℂ (Set.range fun k : ZKs x n => L.ρ k a) = ⊤ := by
  rcases L.irr (Submodule.span ℂ (Set.range fun k : ZKs x n => L.ρ k a)) (fun g hg b hb => by
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨k, rfl⟩ := hb
      rw [← rho_mul L hg k.2]
      exact Submodule.subset_span ⟨⟨g * k, mul_mem (mem_centreCompactSubgroup_iff.2 hg) k.2⟩, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add b c _ _ hb hc => rw [map_add]; exact add_mem hb hc
    | smul r b _ hb => rw [map_smul]; exact Submodule.smul_mem _ r hb) with h | h
  · exfalso
    have : a ∈ Submodule.span ℂ (Set.range fun k : ZKs x n => L.ρ k a) :=
      Submodule.subset_span ⟨1, by simp [L.one]⟩
    rw [h] at this
    exact ha ((Submodule.mem_bot ℂ).1 this)
  · exact h

theorem vanish (L : Lam x n) (hE1a : OnlyCenterCompactIntertwines) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e)
    {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} (hψ : ψ₀ ≠ 1) {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hβ : Irreducible β.charpoly)
    {a : L.V} (ha0 : a ≠ 0) (ha : ∀ (X : IntegralLocalMatrix x n) (g : x.G n), InCongruenceSubgroup₂ ϖ (e - 1) X g → L.ρ g a = thetaV ψ₀ β X • a)
    (φ : x.G n → L.V) (heq : ∀ k ∈ CenterMulIntegralPoints x n, ∀ g, φ (k * g) = L.ρ k (φ g))
    (hiso : ∀ (X : IntegralLocalMatrix x n) (g' : x.G n), InCongruenceSubgroup₂ ϖ (e - 1) X g' → ∀ g, φ (g * g') = thetaV ψ₀ β X • φ g)
    (y : x.G n) (hy : y ∉ CenterMulIntegralPoints x n) : φ y = 0 := by
  have hv : φ y ∈ Submodule.span ℂ (Set.range fun k : ZKs x n => L.ρ k a) := by
    rw [span_orbit L ha0]; trivial
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hv
  have hb := fun i : ZKs x n => levelCharacter_conj_centreCompact (ϖ := ϖ) (e := e) ψ₀ hβ i.2
  choose B hB hBY using hb
  let T := {t : x.G n × IntegralLocalMatrix x n × IntegralLocalMatrix x n // InCongruenceSubgroup₂ ϖ (e - 1) t.2.1 t.1 ∧ InCongruenceSubgroup₂ ϖ (e - 1) t.2.2 (y⁻¹ * t.1 * y)}
  refine kill (T := T) (fun t => L.ρ t.1.1) (fun t => thetaV ψ₀ β t.1.2.2) (fun i t => thetaV ψ₀ (B i) t.1.2.1)
    c.support (fun i => c i • L.ρ i a) (φ y) ?_ ?_ ?_ ?_
  · rintro i - ⟨⟨g, X, Y⟩, hX, hY⟩
    dsimp only
    obtain ⟨Z, hZ, hθ⟩ := hBY i X g hX
    have hg : g ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm h (by omega) hX
    have hk : (i : x.G n) ∈ CenterMulIntegralPoints x n := i.2
    have hc' : (i : x.G n)⁻¹ * g * i ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm h (by omega) hZ
    rw [map_smul, ← rho_mul L hg hk, show g * (i : x.G n) = i * ((i : x.G n)⁻¹ * g * i) by group,
      rho_mul L hk hc', ha Z _ hZ, map_smul, hθ, smul_comm]
  · rintro ⟨⟨g, X, Y⟩, hX, hY⟩
    dsimp only
    have hg : g ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm h (by omega) hX
    rw [← heq g hg y, show g * y = y * (y⁻¹ * g * y) by group, hiso Y _ hY y]
  · rw [← hc]; rfl
  · intro i _
    obtain ⟨X, Y, g, hX, hY, hne⟩ := hE1a x n e ϖ ψ₀ (B i) β he h hψ (hB i) hβ y hy
    exact ⟨⟨(g, X, Y), hX, hY⟩, hne⟩

end ArtinGaloisProofs.a5_e1b
