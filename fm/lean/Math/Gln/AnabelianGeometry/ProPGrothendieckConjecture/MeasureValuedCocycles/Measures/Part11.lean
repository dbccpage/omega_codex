import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative

theorem cocycle_common_kernel_extension_of_lemmas : FreePairExistence → ProfiniteExtensionLemma → NormalisedAutomorphismSubgroup → MeasureFilteredGroupExists → AutomorphismNormalisation → NormalisedAutomorphismLemma → MeasureFilteredCocycleLemma → CocycleCommonKernelExtension := by
  intro fm se bs gr nm bi cw p _ G P E E' _ _ _ _ _ _ _ _ _ _ _ _ n χ s M M' W J w₀ U hc hχ hA hU hK hK' hJ h0
  obtain ⟨A, hx, hy⟩ := fm p P (M.c 0) (M.c 1) M.free
  obtain ⟨d, ρ, f, hf, H⟩ := se p G P E n χ s M A U hχ hx hy hU hK
  obtain ⟨d', ρ', f', hf', H'⟩ := se p G P E' n χ s M' A U hχ (by rw [hc, hx]) (by rw [hc, hy]) hU hK'
  obtain ⟨⟨B, hB⟩, -, -⟩ := bs p P A
  obtain ⟨Γ, hΓ⟩ := gr p P A B hB
  let r : U →* B := ρ.codRestrict B fun g => (hB _).2 ⟨_, (H g).2.2.1⟩
  let r' : U →* B := ρ'.codRestrict B fun g => (hB _).2 ⟨_, (H' g).2.2.1⟩
  have uniq : ∀ (b b' : B) (q : P), b'.1.2 = b.1.2 → b'.1.1 = MulAut.conj q * b.1.1 → b' = b := by
    rintro ⟨⟨σ, u⟩, hb⟩ ⟨⟨σ', u'⟩, hb'⟩ q h1 h2
    dsimp only at h1 h2
    subst h1 h2
    obtain ⟨a, ha⟩ := (hB _).1 hb
    obtain ⟨a', ha'⟩ := (hB _).1 hb'
    obtain ⟨rfl, -⟩ := bi p P A σ u' q a a' ha ha'
    simp
  have key : ∀ (w : W) (α : P ≃ₜ* P), Eqv M M' (fun _ => 1) (J w) α → ∀ g : U, g.1 ∈ J w →
      ∃ q, ∀ x, (ρ' g).1 (α x) = q * α ((ρ g).1 x) * q⁻¹ := by
    intro w α hα g hg
    obtain ⟨e', he', h⟩ := hα.2 (d g) (by rw [(H g).1]; exact hg)
    obtain ⟨q, hq⟩ := (M'.ex (d' g * e'⁻¹)).1 (by rw [map_mul, map_inv, he', (H g).1, (H' g).1, mul_inv_cancel])
    refine ⟨q, fun x => M'.inj ?_⟩
    rw [← (H' g).2.2.2, map_mul, map_mul, map_inv, hq, ← h x _ ((H g).2.2.2 x)]
    group
  have hla : ((MonoidHom.snd _ _).comp B.subtype).comp r = χ.comp U.subtype := by
    ext g : 1
    exact (H g).2.1
  have h2 : ∀ g, (ρ' g).2 = (ρ g).2 := fun g => (H' g).2.1.trans (H g).2.1.symm
  have main : r' = r := by
    refine cw p B _ Γ U W (fun w => (J w).subgroupOf U) r r' w₀ (hla ▸ hA) h2 ?_ ?_ ?_
    · intro j hj k φ
      obtain ⟨Φ, hΦ, h⟩ := hΓ j k φ
      have : (fun g => Γ.pr j (r' g * (r g)⁻¹) k φ) = Φ ∘ fun g => (f g)⁻¹ * f' g :=
        funext fun g => h (r g) (r' g) _ _ (H g).2.2.1 (H' g).2.2.1 (hj g)
      rw [this]
      exact hΦ.comp_continuous (by fun_prop)
    · intro w
      obtain ⟨α, hα⟩ := hJ w
      obtain ⟨q, a, ha⟩ := nm p P A α.toMulEquiv 1 α.continuous_toFun
        (by have := hα.1 0; rw [hc, ← hx] at this; exact this) (by have := hα.1 1; rw [hc, ← hy] at this; exact this)
      refine ⟨⟨_, (hB _).2 ⟨a, ha⟩⟩, rfl, fun g hg => ?_⟩
      obtain ⟨q0, h⟩ := key w α hα g hg
      refine uniq _ _ (q0 * α ((ρ g).1 (α.symm q)) * q⁻¹) ?_ ?_
      · simp [r, r', h2]
      · change (ρ' g).1 = _ * (MulAut.conj q * α.toMulEquiv * (ρ g).1 * (MulAut.conj q * α.toMulEquiv)⁻¹)
        rw [← mul_assoc, eq_mul_inv_iff_mul_eq]
        ext x
        obtain ⟨q, rfl⟩ := α.surjective q
        change (ρ' g).1 (α q * α x * (α q)⁻¹) = (q0 * α ((ρ g).1 (α.symm (α q))) * (α q)⁻¹) * (α q * α ((ρ g).1 x) * (α q)⁻¹) *
          (q0 * α ((ρ g).1 (α.symm (α q))) * (α q)⁻¹)⁻¹
        rw [map_mul, map_mul, map_inv, h, h, α.symm_apply_apply]
        group
    · intro g hg
      obtain ⟨q0, h⟩ := key w₀ _ h0 g hg
      exact uniq _ _ q0 (h2 g) (MulEquiv.ext h)
  refine ⟨fun i => by rw [hc]; exact IsConj.refl _, fun e he => ?_⟩
  let g : U := ⟨_, he⟩
  have hg : ρ' g = ρ g := congrArg Subtype.val (DFunLike.congr_fun main g)
  obtain ⟨q1, hq⟩ := (M.ex (e * (d g)⁻¹)).1 (by rw [map_mul, map_inv, (H g).1, mul_inv_cancel])
  refine ⟨M'.j q1 * d' g, by rw [map_mul, (M'.ex _).2 ⟨q1, rfl⟩, one_mul, (H' g).1], fun q x h => ?_⟩
  have : x = q1 * (ρ g).1 q * q1⁻¹ := by
    apply M.inj
    rw [← h, map_mul, map_mul, map_inv, hq, ← (H g).2.2.2]
    group
  change _ * M'.j q * _ = M'.j x
  rw [this, map_mul, map_mul, map_inv, ← hg, ← (H' g).2.2.2]
  group
end ProPGrothendieck.MeasureValuedCocycles
