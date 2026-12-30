import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.BoundingCochain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.RootSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.CyclicTowerValuations.FixedFields

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFields.CyclicTowerValuations AbsoluteGrothendieck.GaussFieldAbelConverse

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

theorem et_roots_ne {f : CC} (hf0 : f ≠ 0) {r : ℕ → CC} (hr : isCompatiblePowRoots p f r) (n : ℕ) :
    r n ≠ 0 := by
  induction n with
  | zero => rw [hr.1]; exact hf0
  | succ n ih =>
    intro h
    apply ih
    rw [← hr.2 n, h, zero_pow (Fact.out : p.Prime).ne_zero]

theorem et_eps_inj {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) (k : ℕ) {a b : ZMod (p ^ k)}
    (h : ε k ^ a.val = ε k ^ b.val) : a = b := by
  have hp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have : NeZero (p ^ k) := ⟨hp.ne'⟩
  have hfo : IsOfFinOrder (ε k) := isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ k, hp, isCompatibleRootsOfUnity_pow_eq_one hε k⟩
  have h3 := hfo.pow_eq_pow_iff_modEq.1 h
  rw [← (isCompatibleRootsOfUnity_isPrimitiveRoot hε k).eq_orderOf] at h3
  have h4 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h3
  simpa only [ZMod.natCast_zmod_val] using h4

theorem et_hom_kummer [IsUltrametricDist CC] [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε)
    {f : CC} (hf : f ∈ S.FF) (hf0 : f ≠ 0) {r : ℕ → CC} (hr : isCompatiblePowRoots p f r)
    {κ : isometricAutFixing S.FF → ℤ_[p]} (hκ : isKummerMap S.FF ε r κ) : Hom S.FF κ := by
  have hr0 := et_roots_ne hf0 hr
  refine ⟨kummer_add S hε hr0 hκ, fun k => ⟨{r k}, ?_, ?_⟩⟩
  · intro s hs
    rw [Finset.mem_singleton] at hs
    subst hs
    have hpow : r k ^ (p ^ k) = f := by
      have := isCompatiblePowRoots_add_pow hr 0 k
      rwa [Nat.zero_add, hr.1] at this
    refine isAlgebraicOverSubfield_of_pow (pow_pos (Fact.out : p.Prime).pos k) ?_
    rw [hpow]
    exact isAlgebraicOverSubfield_of_mem hf
  · intro σ τ h
    have e := h (r k) (Finset.mem_singleton_self _)
    rw [hκ σ k, hκ τ k] at e
    exact et_eps_inj hε k (mul_right_cancel₀ (hr0 k) e)

theorem et_hom_lin {K : Subfield CC} {P Q : isometricAutFixing K → ℤ_[p]} (hP : Hom K P) (hQ : Hom K Q)
    (a b : ℤ_[p]) : Hom K (fun σ => a * P σ + b * Q σ) := by
  classical
  refine ⟨fun σ τ => by dsimp only; rw [hP.1, hQ.1]; ring, fun k => ?_⟩
  obtain ⟨T1, h1, e1⟩ := hP.2 k
  obtain ⟨T2, h2, e2⟩ := hQ.2 k
  refine ⟨T1 ∪ T2, fun s hs => ?_, fun σ τ h => ?_⟩
  · rcases Finset.mem_union.1 hs with hs | hs
    exacts [h1 s hs, h2 s hs]
  · have x1 := e1 σ τ (fun s hs => h s (Finset.mem_union_left _ hs))
    have x2 := e2 σ τ (fun s hs => h s (Finset.mem_union_right _ hs))
    dsimp only at x1 x2 ⊢
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, x1, x2]

theorem et_hom_div {K : Subfield CC} {P P' : isometricAutFixing K → ℤ_[p]} (m : ℕ) (hP : Hom K P)
    (h : ∀ σ, P σ = (p : ℤ_[p]) ^ m * P' σ) : Hom K P' := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpm : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero _ hp0
  refine ⟨fun σ τ => ?_, fun k => ?_⟩
  · apply mul_left_cancel₀ hpm
    rw [← h, mul_add, ← h, ← h, hP.1]
  · obtain ⟨T, hT, e⟩ := hP.2 (k + m)
    refine ⟨T, hT, fun σ τ hστ => ?_⟩
    have x := e σ τ hστ
    dsimp only at x ⊢
    rw [toZModPow_eq_iff_pow_dvd_sub₃] at x ⊢
    rw [h, h, ← mul_sub, pow_add, mul_comm ((p : ℤ_[p]) ^ k)] at x
    exact (mul_dvd_mul_iff_left hpm).1 x

end AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

end
