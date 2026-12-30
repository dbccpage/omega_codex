import Mathlib
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.ConstantFieldLemmas

noncomputable section

namespace PadicSections
namespace G
namespace LabelledCurveModuli

open B HR

theorem key_constant_field_degree {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [CharP (HE.Cl K) p]
    (H : Subgroup (HE.GK K)) (M : IntermediateField K (HE.Cl K))
    (hMH : ∀ t ∈ M.fixingSubgroup, t ∈ H) (d0 : ℕ) (hd0 : 0 < d0)
    (hd : ∀ c : HE.Cl K, (c ∈ M ∧ c ∈ HE.kSet (K := K) p) ↔ c ^ (p ^ d0) = c)
    (dg : HE.GK K → ProfiniteInteger) (hdg : ∀ g, HE.CDegIs p g (dg g)) :
    ∀ s ∈ H, ∃ g ∈ H, ∃ i : ℕ, (∀ x ∈ HE.kSet (K := K) p, g x = x ^ (p ^ i)) ∧
      ∀ x : HE.Cl K, x ^ (p ^ d0) = x → s x = x ^ (p ^ i) := by
  have : ExpChar (HE.Cl K) p := ExpChar.prime (Fact.out)
  intro s hs
  have ha := hdg s
  let n0 : ℕ+ := ⟨d0, hd0⟩
  let i : ℕ := ((dg s).1 n0).val
  let b : ProfiniteInteger := ⟨fun n => (i : ZMod n) - (dg s).1 n, fun m n h => by
    rw [map_sub, map_natCast, (dg s).2 m n h]⟩
  have hsi : ∀ x : HE.Cl K, x ^ (p ^ d0) = x → s x = x ^ (p ^ i) := fun x hx =>
    ha n0 x ⟨d0, hd0, hx⟩ hx
  have hsum : ∀ n : ℕ+, ((b.1 n).val + ((dg s).1 n).val) % (n : ℕ) = i % n := by
    intro n
    have e : ((((b.1 n).val + ((dg s).1 n).val : ℕ)) : ZMod n) = (i : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact sub_add_cancel _ _
    rw [← ZMod.val_natCast, e, ZMod.val_natCast]
  have hlift : ∀ n : ℕ+, ∃ g ∈ M.fixingSubgroup, ∀ c : HE.Cl K, c ^ (p ^ (n : ℕ)) = c →
      g c = c ^ (p ^ (b.1 n).val) := by
    intro n
    refine frobeniusPowerLifts_holds p K M n (b.1 n).val n.2 fun c hcM hcn => ?_
    have hck : c ∈ HE.kSet (K := K) p := ⟨n, n.2, hcn⟩
    have hc0 : c ^ (p ^ d0) = c := (hd c).1 ⟨hcM, hck⟩
    have e1 : c ^ (p ^ ((dg s).1 n).val) = c ^ (p ^ i) := by
      rw [← ha n c hck hcn, hsi c hc0]
    apply (iterateFrobenius (HE.Cl K) p ((dg s).1 n).val).injective
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, pow_pow_eq_pow_pow_mod₅ hcn,
      hsum n, ← pow_pow_eq_pow_pow_mod₅ hcn, e1]
  obtain ⟨t, ht, htb⟩ := profiniteDegreeOfLevels_holds absoluteGaloisCompact_holds p K M b hlift
  refine ⟨s * t, H.mul_mem hs (hMH t ht), i, fun c hc => ?_, hsi⟩
  obtain ⟨n, hn, hcn⟩ := hc
  let n' : ℕ+ := ⟨n, hn⟩
  have h1 : t c = c ^ (p ^ (b.1 n').val) := htb n' c ⟨n, hn, hcn⟩ hcn
  have hc' : (t c) ^ (p ^ n) = t c := by rw [← map_pow, hcn]
  have hs' : ((b.1 n').val + ((dg s).1 n').val) % n = i % n := hsum n'
  rw [AlgEquiv.mul_apply, ha n' (t c) (galois_apply_mem_constants₂ t ⟨n, hn, hcn⟩) hc', h1, ← pow_mul, ← pow_add,
    pow_pow_eq_pow_pow_mod₅ hcn, hs', ← pow_pow_eq_pow_pow_mod₅ hcn]

end LabelledCurveModuli
end G
end PadicSections
