import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.Irreducibility
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1b
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

def stab (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (f : CompactInducedSubmodule L h) : Subgroup (x.G n) where
  carrier := {g | pi L h g f = f}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem smooth (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (f : CompactInducedSubmodule L h) :
    IsOpen {g | pi L h g f = f} := by
  obtain ⟨-, -, ϖ1, m1, h1, r1⟩ := f.2
  exact isOpen_of_levelSubgroup_subset (stab L h f) (ϖ := ϖ1) (m := m1) (fun g ⟨X, hX⟩ =>
    Subtype.ext (funext fun y => by rw [pi_apply]; exact r1 X g y hX))

theorem irr (L : Lam x n) (hE1a : OnlyCenterCompactIntertwines) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e)
    {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} (hψ : ψ₀ ≠ 1) {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)}
    (hβ : Irreducible β.charpoly) (hL : L.Has e ϖ ψ₀ β) : (pi L h).IsIrreducible := by
  obtain ⟨a0, ha0, -⟩ := id hL
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h0 => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have hm : CosetSupportedVector L h a0 ∈ (⊤ : Subrepresentation (pi L h)) := trivial
    rw [← h0] at hm
    have h2 : CosetSupportedVector L h a0 = 0 := (Submodule.mem_bot ℂ).1 hm
    have h3 := congrFun (congrArg Subtype.val h2) 1
    change CosetSupportedFunction L a0 1 = 0 at h3
    unfold CosetSupportedFunction at h3
    rw [if_pos (mem_centreCompact_of_mem_integralGL (one_mem _)), L.one, LinearMap.id_apply] at h3
    exact ha0 h3
  · by_cases hW : W.toSubmodule = ⊥
    · left; exact Subrepresentation.ext hW
    · right
      exact Subrepresentation.ext (irr_main L hE1a h he hψ hβ hL W.toSubmodule
        (fun g f hf => W.apply_mem_toSubmodule g hf) hW)

end ArtinGaloisProofs.a5_e1b

namespace ArtinGalois.EllipticWhittakerLocal

theorem e1b_holds : ArtinGalois.EllipticWhittakerLocal.E1b := by
  unfold ArtinGalois.EllipticWhittakerLocal.E1b
  intro hE1a hSC x n e ϖ ψ₀ β L hn he h hψ hβ hL
  let σ : LocalCorrespondence.Irr x n :=
    { V := ArtinGaloisProofs.a5_e1b.CompactInducedSubmodule L h
      π := ArtinGaloisProofs.a5_e1b.pi L h
      smooth := ArtinGaloisProofs.a5_e1b.smooth L h
      irr := ArtinGaloisProofs.a5_e1b.irr L hE1a h he hψ hβ hL }
  refine ⟨σ, ?_, ?_⟩
  · obtain ⟨a0, ha0, ha⟩ := hL
    refine hSC x n e σ hn ⟨he, ϖ, ψ₀, β, ArtinGaloisProofs.a5_e1b.CosetSupportedVector L h a0, h, hψ, hβ, fun h0 => ?_, fun X g hg => ?_⟩
    · have h3 := congrFun (congrArg Subtype.val h0) 1
      change ArtinGaloisProofs.a5_e1b.CosetSupportedFunction L a0 1 = 0 at h3
      unfold ArtinGaloisProofs.a5_e1b.CosetSupportedFunction at h3
      rw [if_pos (ArtinGaloisProofs.a5_e1b.mem_centreCompact_of_mem_integralGL (one_mem _)), L.one, LinearMap.id_apply] at h3
      exact ha0 h3
    · have hg' : InCongruenceSubgroup₂ ϖ (e - 1) X g := hg
      have hz : g ∈ CenterMulIntegralPoints x n := ArtinGaloisProofs.a5_e1b.mem_ZK_of_inKm h (by omega) hg'
      refine Subtype.ext (funext fun y => ?_)
      change ArtinGaloisProofs.a5_e1b.CosetSupportedFunction L a0 (y * g) = thetaV ψ₀ β X • ArtinGaloisProofs.a5_e1b.CosetSupportedFunction L a0 y
      unfold ArtinGaloisProofs.a5_e1b.CosetSupportedFunction
      by_cases hy : y ∈ CenterMulIntegralPoints x n
      · rw [if_pos (ArtinGaloisProofs.a5_e1b.centreCompact_mul_mem hy hz), if_pos hy, ArtinGaloisProofs.a5_e1b.rho_mul L hy hz, ha X g hg', map_smul]
      · have : y * g ∉ CenterMulIntegralPoints x n := fun h2 => hy (by
          have := ArtinGaloisProofs.a5_e1b.centreCompact_mul_mem h2 (ArtinGaloisProofs.a5_e1b.centreCompact_inv_mem hz)
          rwa [mul_assoc, mul_inv_cancel, mul_one] at this)
        rw [if_neg this, if_neg hy, smul_zero]
  · refine ⟨(ArtinGaloisProofs.a5_e1b.CompactInducedSubmodule L h).subtype, Subtype.val_injective, ?_, fun g a y => rfl⟩
    ext f
    constructor
    · rintro ⟨f', rfl⟩; exact f'.2
    · intro hf; exact ⟨⟨f, hf⟩, rfl⟩

end ArtinGalois.EllipticWhittakerLocal
