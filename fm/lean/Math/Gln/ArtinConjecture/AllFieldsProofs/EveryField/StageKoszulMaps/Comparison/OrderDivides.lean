import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.FineSet
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta
variable {p n M q r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem q_dvd (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K}
    {ψ : Fin (r + 1) → Chr p K} (ba : IsBasis S u 0 τ ψ) : q ∣ 𝔫.Q := by
  obtain ⟨e, he⟩ := ba.pow
  obtain ⟨f, hf⟩ := 𝔫.pow
  subst he
  rw [hf]
  by_contra h
  have lt : f < e := by
    by_contra h'
    exact h (pow_dvd_pow p (by omega))
  obtain ⟨⟨v, hv⟩, hPw⟩ := X.nonempty
  have hw : v ∈ wild p K := hPw.subset hv
  set x := algebraMap K (v.adicCompletion K) (u 0 : K) with hxdef
  have hx : x ^ (p ^ (e + 1)) = 1 := by
    rw [hxdef, ← map_pow, ← Units.val_pow_eq_pow_val, ba.root, Units.val_one, map_one]
  have key : ((x ^ (p ^ (e - f - 1))) ^ 𝔫.Q) ^ p = 1 := by
    rw [hf, ← pow_mul, ← pow_mul, show p ^ (e - f - 1) * (p ^ (f + 1) * p) = p ^ (e + 1) by
      rw [← pow_succ, ← pow_add]; congr 1; omega]
    exact hx
  have h1 := 𝔫.free v hw _ key
  rw [hf, ← pow_mul, ← pow_add, show e - f - 1 + (f + 1) = e by omega, hxdef, ← map_pow] at h1
  have h2 : u 0 ^ (p ^ e) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact (algebraMap K (v.adicCompletion K)).injective (h1.trans (map_one _).symm))
  have d := ba.dual 0 0
  rw [if_pos rfl] at d
  have d' := congrArg (· ^ (p ^ e)) d
  simp only [← map_pow, h2, map_one, ← ofAdd_nsmul, nsmul_eq_mul, mul_one] at d'
  have z : ((p ^ e : ℕ) : ZMod (p ^ (e + 1))) = 0 := by
    have := congrArg Multiplicative.toAdd d'
    simpa using this.symm
  have z' : p ^ (e + 1) ∣ p ^ e := (ZMod.natCast_eq_zero_iff _ _).1 z
  exact absurd (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos e) z')
    (not_le.2 (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self e)))

end ArtinAllFieldsProofs.StageKoszulMapReduction
