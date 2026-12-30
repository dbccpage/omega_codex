import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.InvariantPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.InducedSpace
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CongruenceSubgroups
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.PairingMapToFunctions
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem reps (C0 : Finset (x.G n)) : ∃ C : Finset (x.G n),
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c) ∧ ∀ d ∈ C0, ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, d = k * c := by
  induction C0 using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert d C0 _ ih =>
    obtain ⟨C, hC, hcov⟩ := ih
    by_cases hd : ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, d = k * c
    · exact ⟨C, hC, fun d' h => (Finset.mem_insert.1 h).elim (fun e => e ▸ hd) (hcov d')⟩
    · refine ⟨insert d C, fun c hc c' hc' hne k hk e => ?_, fun d' h => ?_⟩
      · rcases Finset.mem_insert.1 hc with h1 | h1 <;> rcases Finset.mem_insert.1 hc' with h2 | h2
        · exact hne (h1.trans h2.symm)
        · exact hd ⟨c', h2, k⁻¹, ArtinGaloisProofs.a5_e1b.centreCompact_inv_mem hk, by rw [e, h1, inv_mul_cancel_left]⟩
        · exact hd ⟨c, h1, k, hk, h2 ▸ e⟩
        · exact hC c h1 c' h2 hne k hk e
      · rcases Finset.mem_insert.1 h with h1 | h1
        · exact ⟨d, Finset.mem_insert_self _ _, 1, (ArtinGaloisProofs.a5_e1c.ZKs x n).one_mem, by rw [h1, one_mul]⟩
        · obtain ⟨c, hc, k, hk, e⟩ := hcov d' h1
          exact ⟨c, Finset.mem_insert_of_mem hc, k, hk, e⟩

theorem Fa_rho_eq_Fa_mul (L : Lam x n) {k : x.G n} (hk : k ∈ CenterMulIntegralPoints x n) (a : L.V) (g : x.G n) :
    ArtinGaloisProofs.a5_e1b.CosetSupportedFunction L (L.ρ k a) g = ArtinGaloisProofs.a5_e1b.CosetSupportedFunction L a (g * k) := by
  unfold ArtinGaloisProofs.a5_e1b.CosetSupportedFunction
  by_cases hg : g ∈ CenterMulIntegralPoints x n
  · rw [if_pos hg, if_pos (ArtinGaloisProofs.a5_e1b.centreCompact_mul_mem hg hk), ArtinGaloisProofs.a5_e1b.rho_mul L hg hk]
  · have : g * k ∉ CenterMulIntegralPoints x n := fun h => hg (by
      simpa using ArtinGaloisProofs.a5_e1b.centreCompact_mul_mem h (ArtinGaloisProofs.a5_e1b.centreCompact_inv_mem hk))
    rw [if_neg hg, if_neg this]

theorem main : PairMapSt := by
  intro x n L σ₁ σ₂ T B _ hinj hran hT hB hBi
  have hrange : ∀ v, ∃ a, T a = ArtinGaloisProofs.a5_e1b.CosetSupportedFunction L v := fun v => by
    have h := ArtinGaloisProofs.a5_e1b.Fa_mem_cIndSet L v
    rw [← hran] at h
    exact h
  choose ev hev using hrange
  let e : L.V →ₗ[ℂ] σ₁.V :=
    { toFun := ev
      map_add' := fun v w => hinj (by
        rw [map_add, hev, hev, hev]
        funext g
        simp only [Pi.add_apply, ArtinGaloisProofs.a5_e1b.CosetSupportedFunction]
        split_ifs <;> simp)
      map_smul' := fun r v => hinj (by
        rw [RingHom.id_apply, map_smul, hev, hev]
        funext g
        simp only [Pi.smul_apply, ArtinGaloisProofs.a5_e1b.CosetSupportedFunction]
        split_ifs <;> simp) }
  have he : ∀ v, T (e v) = ArtinGaloisProofs.a5_e1b.CosetSupportedFunction L v := hev
  have cancel : ∀ (σ : LocalCorrespondence.Irr x n) (g : x.G n) (b : σ.V), σ.π g⁻¹ (σ.π g b) = b := fun σ g b => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have adj : ∀ g a b, B (σ₁.π g⁻¹ a) b = B a (σ₂.π g b) := fun g a b => by
    conv_lhs => rw [← cancel σ₂ g b]
    exact hBi _ _ _
  let T₂ : σ₂.V →ₗ[ℂ] (x.G n → Module.Dual ℂ L.V) :=
    { toFun := fun b g => (B.flip (σ₂.π g b)).comp e
      map_add' := fun b b' => by funext g; ext v; simp
      map_smul' := fun r b => by funext g; ext v; simp }
  have hT₂ : ∀ b g v, T₂ b g v = B (e v) (σ₂.π g b) := fun b g v => rfl
  have hsum : ∀ (a : σ₁.V) (b : σ₂.V) (C : Finset (x.G n)),
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c) →
      (∀ g, T a g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) → B a b = ∑ c ∈ C, T₂ b c (T a c) := by
    intro a b C hC hcov
    obtain ⟨hequiv, -, -⟩ := (hran ▸ ⟨a, rfl⟩ : T a ∈ cIndSet L)
    have ha : a = ∑ c ∈ C, σ₁.π c⁻¹ (e (T a c)) := hinj (by
      funext g
      rw [map_sum, Finset.sum_apply]
      have hterm : ∀ c, T (σ₁.π c⁻¹ (e (T a c))) g = if g * c⁻¹ ∈ CenterMulIntegralPoints x n then T a g else 0 := fun c => by
        rw [hT, he]
        unfold ArtinGaloisProofs.a5_e1b.CosetSupportedFunction
        split_ifs with h
        · rw [← hequiv _ h, inv_mul_cancel_right]
        · rfl
      rw [Finset.sum_congr rfl fun c _ => hterm c]
      by_cases hg : T a g = 0
      · simp [hg]
      · obtain ⟨c, hc, k, hk, hgc⟩ := hcov g hg
        rw [Finset.sum_eq_single_of_mem c hc]
        · rw [if_pos (by rw [hgc, mul_inv_cancel_right]; exact hk)]
        · intro c' hc' hne
          refine if_neg fun h => hC c hc c' hc' (Ne.symm hne) ((g * c'⁻¹)⁻¹ * k)
            (ArtinGaloisProofs.a5_e1b.centreCompact_mul_mem (ArtinGaloisProofs.a5_e1b.centreCompact_inv_mem h) hk) ?_
          rw [mul_assoc, ← hgc]; group)
    conv_lhs => rw [ha]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [adj, hT₂]
  refine ⟨T₂, ?_, ?_, ?_, ?_, hsum⟩
  · have hker : ∀ b, T₂ b = 0 → b ∈ LinearMap.ker B.flip := fun b hb => by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun a => ?_
      obtain ⟨-, ⟨C0, hC0⟩, -⟩ := (hran ▸ ⟨a, rfl⟩ : T a ∈ cIndSet L)
      obtain ⟨C, hC, hcov⟩ := reps C0
      rw [LinearMap.flip_apply, hsum a b C hC fun g hg => by
        obtain ⟨d, hd, k, hk, rfl⟩ := hC0 g hg
        obtain ⟨c, hc, k', hk', rfl⟩ := hcov d hd
        exact ⟨c, hc, k * k', ArtinGaloisProofs.a5_e1b.centreCompact_mul_mem hk hk', by rw [mul_assoc]⟩]
      simp [hb]
    rcases (ArtinGaloisProofs.FlathLocalFixedLines.irred (w := x.v) σ₂).2 (LinearMap.ker B.flip) (fun g b hb => by
      rw [LinearMap.mem_ker] at hb ⊢
      refine LinearMap.ext fun a => ?_
      rw [LinearMap.flip_apply, ← adj, ← LinearMap.flip_apply (f := B), hb, LinearMap.zero_apply,
        LinearMap.zero_apply]) with h | h
    · intro b b' hbb
      have := hker (b - b') (by rw [map_sub, hbb, sub_self])
      rw [h, Submodule.mem_bot, sub_eq_zero] at this
      exact this
    · refine absurd (LinearMap.ext fun a => LinearMap.ext fun b => ?_) hB
      have hb : b ∈ LinearMap.ker B.flip := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hb
      exact LinearMap.congr_fun hb a
  · intro g b h
    refine LinearMap.ext fun v => ?_
    rw [hT₂, hT₂, map_mul, Module.End.mul_apply]
  · intro b k hk g
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, hT₂, hT₂, map_mul, Module.End.mul_apply, ← adj k]
    congr 2
    refine hinj (funext fun h => ?_)
    rw [hT, he, he]
    exact (Fa_rho_eq_Fa_mul L (ArtinGaloisProofs.a5_e1b.centreCompact_inv_mem hk) v h).symm
  · intro b
    obtain ⟨ϖ, _, hϖ, -⟩ := L.smooth
    obtain ⟨N, hN⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL ((σ₂.smooth b).mem_nhds (by simp : (1 : x.G n) ∈ _))
    refine ⟨ϖ, N + 1, hϖ, fun X h g hX => ?_⟩
    have hb : σ₂.π h b = b :=
      hN h (SymplecticTransfer.principalCongruenceSubgroupGL_anti (Nat.le_succ N) (ArtinGaloisProofs.a5_e1c.mem_principalCongruenceSubgroup_of_inKm₃ hϖ (Nat.succ_pos N) hX))
    refine LinearMap.ext fun v => ?_
    rw [hT₂, hT₂, map_mul, Module.End.mul_apply, hb]

end ArtinGaloisProofs.PairingMapToFunctions

namespace ArtinGalois.EllipticWhittakerLocal

theorem d4PairMap_holds : ArtinGalois.EllipticWhittakerLocal.D4PairMap := by
  unfold ArtinGalois.EllipticWhittakerLocal.D4PairMap
  exact ArtinGaloisProofs.PairingMapToFunctions.main

end ArtinGalois.EllipticWhittakerLocal
