import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.StableFields

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.ReflectionExistence
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem galHom_one {M : Type} [AddCommGroup M] {E : Fld} {lam : AbsGaloisRat → M}
    (hl : ∀ x ∈ Gal E, ∀ y ∈ Gal E, lam (x * y) = lam x + lam y) : lam 1 = 0 := by
  have := hl 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  exact add_eq_left.mp this.symm

theorem additive_on_gal_conj {M : Type} [AddCommGroup M] {E : Fld} {lam : AbsGaloisRat → M}
    (hl : ∀ x ∈ Gal E, ∀ y ∈ Gal E, lam (x * y) = lam x + lam y)
    {u h : AbsGaloisRat} (hu : u ∈ Gal E) (hh : h ∈ Gal E) : lam (u * h * u⁻¹) = lam h := by
  rw [hl _ (mul_mem hu hh) _ (inv_mem hu), hl _ hu _ hh]
  have e := hl _ hu _ (inv_mem hu)
  rw [mul_inv_cancel, galHom_one hl] at e
  rw [add_comm (lam u), add_assoc, ← e, add_zero]

theorem K_conj (d9 : I9 d8) {g h : AbsGaloisRat} (hg : g ∈ Gal d9.F) (hh : h ∈ Gal d9.K) : g * h * g⁻¹ ∈ Gal d9.K := by
  have hb := gal_sup.mp (gal_anti (base_le d9) hg)
  simp only [I9.K, Kf, gal_sup] at hh ⊢
  obtain ⟨⟨⟨hL, hk⟩, hF⟩, hcy⟩ := hh
  exact ⟨⟨⟨conj_of_stab (fun x hx => d1.gal _ (inv_mem hb.2) x hx) hL, k_conj hk⟩,
    mul_mem (mul_mem hg hF) (inv_mem hg)⟩, conj_of_stab (fun x hx => cyc_stab _ _ x hx) hcy⟩

theorem good_of (d9 : I9 d8) {c : AbsGaloisRat} (hcF : c ∈ Gal d9.F) {lam : AbsGaloisRat → ℚ_[p]}
    (hadd : ∀ x ∈ Gal d9.K, ∀ y ∈ Gal d9.K, lam (x * y) = lam x + lam y)
    (hcont : ContinuousOn lam (Gal d9.K : Set AbsGaloisRat)) (hinv : ∀ h ∈ Gal d9.K, lam (c * h * c⁻¹) = -lam h)
    {y : AbsGaloisRat} (hy : y ∈ Gal d9.K) (hne : lam y ≠ 0) : Good (p := p) d9.K c y := by
  have hcomp : IsCompact (Gal d9.K : Set AbsGaloisRat) := (InfiniteGalois.fixingSubgroup_isClosed d9.K).isCompact
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hp1
  set μ : AbsGaloisRat → ℚ_[p] := fun x => (p : ℚ_[p]) ^ n * lam x with hμ
  have hb : ∀ x ∈ Gal d9.K, ‖μ x‖ ≤ 1 := by
    intro x hx
    have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
    simp only [hμ, norm_mul, norm_pow, Padic.norm_p, inv_pow]
    rw [inv_mul_le_iff₀ hpn, mul_one]
    exact (hC x hx).trans hn.le
  let lam' : AbsGaloisRat → ℤ_[p] := fun x => if hx : ‖μ x‖ ≤ 1 then (⟨μ x, hx⟩ : ℤ_[p]) else 0
  have hco : ∀ x ∈ Gal d9.K, (lam' x : ℚ_[p]) = μ x := by
    intro x hx
    have e : lam' x = (⟨μ x, hb x hx⟩ : ℤ_[p]) := dif_pos (hb x hx)
    rw [e]
  refine ⟨hy, lam', fun x hx z hz => ?_, ?_, fun h hh => ?_, ?_⟩
  · apply Subtype.ext
    show (lam' (x * z) : ℚ_[p]) = ((lam' x + lam' z : ℤ_[p]) : ℚ_[p])
    rw [PadicInt.coe_add, hco _ (mul_mem hx hz), hco x hx, hco z hz]
    simp only [hμ, hadd x hx z hz]
    ring
  · refine (Topology.IsInducing.subtypeVal.continuousOn_iff).mpr ?_
    exact (continuousOn_const.mul hcont).congr fun x hx => hco x hx
  · apply Subtype.ext
    show (lam' (c * h * c⁻¹) : ℚ_[p]) = ((-lam' h : ℤ_[p]) : ℚ_[p])
    rw [PadicInt.coe_neg, hco _ (K_conj d9 hcF hh), hco h hh]
    simp only [hμ, hinv h hh]
    ring
  · intro h0
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h0
    simp only [hco y hy, PadicInt.coe_zero, hμ] at this
    rcases mul_eq_zero.mp this with h | h
    · exact (pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℚ_[p]) ≠ 0)) h
    · exact hne h

end ArtinGaloisProofs.ReflectionExistence
