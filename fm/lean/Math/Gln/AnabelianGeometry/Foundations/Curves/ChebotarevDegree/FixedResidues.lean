import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.Valuations
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.FibreBound

noncomputable section
namespace PadicSections
namespace G
namespace ChebotarevFixedPlaceResidue
open PadicSections.B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem mem_pow (ps : ConstantPreservingAut₃ k L) (m : ℕ) (V : HPlace k L) (a : L) :
    a ∈ ((K.PlacePermOfAut ps ^ m) V).1 ↔ (⇑ps.σ.symm)^[m] a ∈ V.1 := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply]
    change a ∈ (((K.PlacePermOfAut ps ^ m) V).1.comap ps.σ.symm.toRingHom) ↔ _
    rw [ValuationSubring.mem_comap]
    exact ih _

theorem fix_mem (ps : ConstantPreservingAut₃ k L) {m : ℕ} {V : HPlace k L} (hV : (K.PlacePermOfAut ps ^ m) V = V) (b : L) :
    (⇑ps.σ)^[m] b ∈ V.1 ↔ b ∈ V.1 := by
  have h := mem_pow ps m V ((⇑ps.σ)^[m] b)
  rw [hV] at h
  rw [h, Function.LeftInverse.iterate (fun x => ps.σ.symm_apply_apply x) m]

def rp (ps : ConstantPreservingAut₃ k L) (m : ℕ) : L →+* L := (ps.σ.toRingHom) ^ m

theorem iterateAut_apply (ps : ConstantPreservingAut₃ k L) (m : ℕ) (x : L) : rp ps m x = (⇑ps.σ)^[m] x := by
  unfold rp; rw [RingHom.coe_pow]; rfl

theorem fix_lt (ps : ConstantPreservingAut₃ k L) {m : ℕ} {V : HPlace k L} (hV : (K.PlacePermOfAut ps ^ m) V = V) (b : L) :
    V.1.valuation ((⇑ps.σ)^[m] b) < 1 ↔ V.1.valuation b < 1 := by
  have e : V.1 = V.1.comap (rp ps m) := by
    ext x; rw [ValuationSubring.mem_comap, iterateAut_apply, fix_mem ps hV]
  rw [← iterateAut_apply]; exact (valuation_comap_lt_one_iff₁₅ (rp ps m) V.1 V.1 e b).symm

theorem iterate_algebraMap_const (ps : ConstantPreservingAut₃ k L) {Q : ℕ} (hc : ∀ c : k, ps.σ (algebraMap k L c) = algebraMap k L (c ^ Q))
    (m : ℕ) (c : k) : (⇑ps.σ)^[m] (algebraMap k L c) = algebraMap k L (c ^ (Q ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, hc, ← pow_mul, ← pow_succ]

theorem fix_res (ps : ConstantPreservingAut₃ k L) {Q : ℕ} (hc : ∀ c : k, ps.σ (algebraMap k L c) = algebraMap k L (c ^ Q))
    {m : ℕ} {V : HPlace k L} (hV : (K.PlacePermOfAut ps ^ m) V = V) {b : L} {c : k}
    (hb : V.1.valuation (b - algebraMap k L c) < 1) :
    V.1.valuation ((⇑ps.σ)^[m] b - algebraMap k L (c ^ (Q ^ m))) < 1 := by
  rw [← fix_lt ps hV] at hb
  rwa [← iterateAut_apply, map_sub, iterateAut_apply, iterateAut_apply, iterate_algebraMap_const ps hc] at hb

theorem fix_val (ps : ConstantPreservingAut₃ k L) {Q : ℕ} (hc : ∀ c : k, ps.σ (algebraMap k L c) = algebraMap k L (c ^ Q))
    {m : ℕ} {V : HPlace k L} (hV : (K.PlacePermOfAut ps ^ m) V = V) {b : L} (hb0 : (⇑ps.σ)^[m] b = b) {c : k}
    (hb : V.1.valuation (b - algebraMap k L c) < 1) : c ^ (Q ^ m) = c := by
  have h1 := fix_res ps hc hV hb
  rw [hb0] at h1
  have h2 : V.1.valuation (algebraMap k L (c - c ^ (Q ^ m))) < 1 := by
    have : algebraMap k L (c - c ^ (Q ^ m)) = (b - algebraMap k L (c ^ (Q ^ m))) - (b - algebraMap k L c) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hb)
  exact (sub_eq_zero.1 (ChebotarevPoleDivisor.const_lt V _ h2)).symm

end ChebotarevFixedPlaceResidue
end G
end PadicSections
