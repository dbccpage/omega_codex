import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.IsotypicProjector
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1b
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem coe_sum_apply (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {ι : Type} (s : Finset ι) (f : ι → CompactInducedSubmodule L h)
    (y : x.G n) : (∑ i ∈ s, f i).1 y = ∑ i ∈ s, (f i).1 y := by
  rw [Submodule.coe_sum, Finset.sum_apply]

theorem irr_main (L : Lam x n) (hE1a : OnlyCenterCompactIntertwines) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e)
    {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} (hψ : ψ₀ ≠ 1) {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)}
    (hβ : Irreducible β.charpoly) (hL : L.Has e ϖ ψ₀ β) (W : Submodule ℂ (CompactInducedSubmodule L h))
    (hW : ∀ g, ∀ f ∈ W, pi L h g f ∈ W) (hne : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨a0, ha0, ha⟩ := hL
  obtain ⟨f, hfW, hf0⟩ := (Submodule.ne_bot_iff W).1 hne
  obtain ⟨y, hy⟩ : ∃ y, f.1 y ≠ 0 := by
    by_contra hc; push Not at hc
    exact hf0 (Subtype.ext (funext hc))
  obtain ⟨f1, hf1W, hv⟩ : ∃ f1 : CompactInducedSubmodule L h, f1 ∈ W ∧ f1.1 1 ≠ 0 :=
    ⟨pi L h y f, hW y f hfW, by rw [pi_apply, one_mul]; exact hy⟩
  obtain ⟨-, -, ϖ1, m1, h1, r1⟩ := f1.2
  set M := max e m1 with hM
  have hM1 : 1 ≤ M := by omega
  set S := (fin_quot h (n := n) (by omega : 1 ≤ e - 1) hM1).toFinset with hS
  have hmem : ∀ q ∈ S, q.out ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n)) := fun q hq =>
    out_mem h (by omega) hM1 (by omega) ((Set.Finite.mem_toFinset _).1 hq)
  let Q : L.V →ₗ[ℂ] L.V := ∑ q ∈ S, (thG ϖ e ψ₀ β q.out)⁻¹ • L.ρ q.out
  have hQ : ∀ w, Q w = ∑ q ∈ S, (thG ϖ e ψ₀ β q.out)⁻¹ • L.ρ q.out w := fun w => by
    simp [Q, LinearMap.sum_apply]
  have hQa : Q a0 ≠ 0 := by
    rw [hQ]
    have : ∀ q ∈ S, (thG ϖ e ψ₀ β q.out)⁻¹ • L.ρ q.out a0 = a0 := fun q hq => by
      obtain ⟨X, hX⟩ := hmem q hq
      rw [ha X _ hX, ← levelCharacter_eq hX, smul_smul, inv_mul_cancel₀ (levelCharacter_ne_zero _ _ _ _ _), one_smul]
    rw [Finset.sum_congr rfl this, Finset.sum_const]
    have hSne : S.Nonempty := ⟨QuotientGroup.mk 1, (Set.Finite.mem_toFinset _).2 ⟨1, ⟨0, by unfold InCongruenceSubgroup₂; simp⟩, rfl⟩⟩
    intro h0
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact hSne.card_pos.ne' (by exact_mod_cast h0)
    · exact ha0 h0
  obtain ⟨k, hk, hQk⟩ : ∃ k ∈ CenterMulIntegralPoints x n, Q (L.ρ k (f1.1 1)) ≠ 0 := by
    by_contra hc; push Not at hc
    apply hQa
    have hle : Submodule.span ℂ (Set.range fun k : ZKs x n => L.ρ k (f1.1 1)) ≤ LinearMap.ker Q :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun k => hc k k.2)
    rw [span_orbit L hv] at hle
    exact hle trivial
  obtain ⟨f2, hf2W, hf2⟩ : ∃ f2 : CompactInducedSubmodule L h, f2 ∈ W ∧ ∀ g, f2.1 g = f1.1 (g * k) :=
    ⟨pi L h k f1, hW k f1 hf1W, fun g => rfl⟩
  have hinv : ∀ c ∈ (LevelCongruenceSet₂ ϖ M : Set (x.G n)), ∀ g, f2.1 (g * c) = f2.1 g := by
    rintro c ⟨X, hX⟩ g
    obtain ⟨β2, -, hY⟩ := levelCharacter_conj_centreCompact (ϖ := ϖ) (e := M + 1) ψ₀ hβ hk
    obtain ⟨Y, hY', -⟩ := hY X c hX
    obtain ⟨Z, hZ⟩ := levelCongruenceSet_subset h h1 (le_max_right e m1) (mem_levelSubgroup_of_inKm hY')
    rw [hf2, hf2, show g * c * k = g * k * (k⁻¹ * c * k) by group, r1 Z _ _ hZ]
  set f3 : CompactInducedSubmodule L h := ∑ q ∈ S, (thG ϖ e ψ₀ β q.out)⁻¹ • pi L h q.out f2 with hf3
  have hf3W : f3 ∈ W := Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hW _ _ hf2W)
  have hf3v : ∀ g, f3.1 g = UnnormalisedIsotypicProjector ϖ e ψ₀ β S f2.1 g := fun g => by
    rw [hf3, coe_sum_apply]; rfl
  have hiso : ∀ (X : IntegralLocalMatrix x n) (g' : x.G n), InCongruenceSubgroup₂ ϖ (e - 1) X g' → ∀ g, f3.1 (g * g') = thetaV ψ₀ β X • f3.1 g := by
    intro X g' hX g
    rw [hf3v, hf3v, hS, Pr_isotypic_of_mem_levelSubgroup h he (le_max_left e m1) ψ₀ β f2.1 hinv (mem_levelSubgroup_of_inKm hX) g, levelCharacter_eq hX]
  have hzero : ∀ y', y' ∉ CenterMulIntegralPoints x n → f3.1 y' = 0 :=
    vanish L hE1a h he hψ hβ ha0 ha f3.1 f3.2.1 hiso
  have hb : f3.1 1 = Q (L.ρ k (f1.1 1)) := by
    rw [hf3v, hQ]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨X, hX⟩ := hmem q hq
    have hz : q.out ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm h (by omega) hX
    rw [one_mul, hf2, f1.2.1 _ hz, show k = k * 1 by rw [mul_one], f1.2.1 _ hk, mul_one]
  have hFb : f3 = CosetSupportedVector L h (f3.1 1) := by
    refine Subtype.ext (funext fun g => ?_)
    show f3.1 g = CosetSupportedFunction L (f3.1 1) g
    unfold CosetSupportedFunction
    by_cases hg : g ∈ CenterMulIntegralPoints x n
    · rw [if_pos hg, ← f3.2.1 g hg 1, mul_one]
    · rw [if_neg hg, hzero g hg]
  let S' : Submodule ℂ L.V :=
    { carrier := {a | CosetSupportedVector L h a ∈ W}
      add_mem' := fun {a b} ha hb => by
        show CosetSupportedVector L h (a + b) ∈ W; rw [cosetSupportedVector_add]; exact add_mem ha hb
      zero_mem' := by show CosetSupportedVector L h 0 ∈ W; rw [FI_map_zero]; exact zero_mem _
      smul_mem' := fun r a ha => by
        show CosetSupportedVector L h (r • a) ∈ W; rw [FI_map_smul]; exact Submodule.smul_mem _ r ha }
  have hS'b : f3.1 1 ∈ S' := by show CosetSupportedVector L h (f3.1 1) ∈ W; rw [← hFb]; exact hf3W
  rcases L.irr S' (fun g hg a ha' => by
    show CosetSupportedVector L h (L.ρ g a) ∈ W
    rw [FI_rho_eq_pi_FI L h hg]; exact hW g _ ha') with hbot | htop
  · exfalso
    rw [hbot] at hS'b
    exact (hb ▸ hQk) ((Submodule.mem_bot ℂ).1 hS'b)
  · have hall : ∀ a, CosetSupportedVector L h a ∈ W := fun a => by
      have : a ∈ S' := by rw [htop]; trivial
      exact this
    exact eq_top_iff.2 fun f' _ => decomp L h W hW hall f'

end ArtinGaloisProofs.a5_e1b
