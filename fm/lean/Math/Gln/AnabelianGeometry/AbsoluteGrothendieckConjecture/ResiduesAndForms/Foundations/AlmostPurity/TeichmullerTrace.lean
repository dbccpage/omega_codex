import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.Statement

open scoped NNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

theorem exists_trace_teichmuller_eq_teichmuller_trace_add (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    [PerfectRing L p] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L]
    (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (x : L) (hx : v x ≤ 1) :
    ∃ z : WittVector p L, (∀ k, v (z.coeff k) ≤ 1) ∧
      ∑ g : G, wAct p g (WittVector.teichmuller p x) =
        WittVector.teichmuller p (trG G x) + (p : WittVector p L) * z := by
  classical
  have hgx : ∀ g : G, v (g • x) ≤ 1 := fun g => by rw [hv]; exact hx
  have htrO : trG G x ∈ v.integer :=
    v.integer.sum_mem (fun g _ => (Valuation.mem_integer_iff v _).2 (hgx g))
  let D : WittVector p v.integer :=
    ∑ g : G, WittVector.teichmuller p (⟨g • x, (Valuation.mem_integer_iff v _).2 (hgx g)⟩ : v.integer)
      - WittVector.teichmuller p (⟨trG G x, htrO⟩ : v.integer)
  set d := ∑ g : G, wAct p g (WittVector.teichmuller p x) - WittVector.teichmuller p (trG G x)
    with hd
  have hdD : d = WittVector.map v.integer.subtype D := by
    simp only [hd, D, map_sub, map_sum, WittVector.map_teichmuller, wAct]
    rfl
  have hdint : ∀ n, v (d.coeff n) ≤ 1 := fun n => by
    rw [hdD, WittVector.map_coeff]; exact (Valuation.mem_integer_iff v _).1 (D.coeff n).2
  have hd0 : d.coeff 0 = 0 := by
    rw [← WittVector.constantCoeff_apply, hd, map_sub, map_sum]
    simp only [WittVector.constantCoeff_apply, wAct, WittVector.map_teichmuller,
      WittVector.teichmuller_coeff_zero, trG]
    exact sub_self _
  let d' : WittVector p L := WittVector.mk p (fun n => d.coeff (n + 1))
  have hdV : d = WittVector.verschiebung d' := by
    ext n
    cases n with
    | zero => rw [hd0, WittVector.verschiebung_coeff_zero]
    | succ n => rw [WittVector.verschiebung_coeff_succ]; rfl
  let ψ : L ≃+* L := (frobeniusEquiv L p).symm
  have hψ : ∀ y : L, ψ y ^ p = y := fun y => by
    rw [← frobeniusEquiv_def]; exact RingEquiv.apply_symm_apply _ y
  let z : WittVector p L := WittVector.map (ψ : L →+* L) d'
  have hFz : WittVector.frobenius z = d' := by
    rw [WittVector.frobenius_eq_map_frobenius]
    ext n
    rw [WittVector.map_coeff, WittVector.map_coeff]
    exact hψ _
  refine ⟨z, fun k => ?_, ?_⟩
  · show v (ψ (d.coeff (k + 1))) ≤ 1
    by_contra hgt; push Not at hgt
    have : 1 < v (ψ (d.coeff (k + 1))) ^ p :=
      one_lt_pow₀ hgt (Fact.out : p.Prime).ne_zero
    rw [← map_pow, hψ] at this
    exact absurd (hdint (k + 1)) (not_le.2 this)
  · have hdz : d = z * p := by rw [hdV, ← hFz, WittVector.verschiebung_frobenius]
    rw [mul_comm, ← hdz, hd]; abel

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
