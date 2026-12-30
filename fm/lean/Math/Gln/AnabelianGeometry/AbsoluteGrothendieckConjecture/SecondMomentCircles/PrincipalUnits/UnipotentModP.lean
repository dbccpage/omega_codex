import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PrincipalUnits.Basic

namespace AbsoluteGrothendieck.SecondMomentDistributions.U
open Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem u_prod_eq (S : Finset ℤ_[p]) (hS : ∀ v ∈ S, v ∈ U2 p) :
    ∃ Q : ℤ_[p][X], ∏ v ∈ S, (X - C v) = (X - 1) ^ S.card + (p : ℤ_[p][X]) * Q := by
  classical
  revert hS
  refine Finset.induction_on S (fun _ => ⟨0, by simp⟩) ?_
  intro a S ha ih hS
  obtain ⟨Q, hQ⟩ := ih (fun v hv => hS v (Finset.mem_insert_of_mem hv))
  have haU := hS a (Finset.mem_insert_self a S)
  have hlt : ‖a - 1‖ < 1 := haU.trans_lt (u_p2_lt_inv.trans u_inv_lt_one)
  obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 hlt
  have hCa : C a = 1 + (p : ℤ_[p][X]) * C w := by
    rw [show a = 1 + (p : ℤ_[p]) * w by rw [← hw]; ring, C_add, C_mul, C_1, map_natCast]
  refine ⟨-(C w) * (X - 1) ^ S.card + (X - 1) * Q - (p : ℤ_[p][X]) * C w * Q, ?_⟩
  rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, hQ, hCa]
  ring

theorem exists_pow_prime_pow_sub_one_eq_mul {ι : Type} (Φ : Module.End ℤ_[p] (Lat p ι)) (S : Finset ℤ_[p])
    (hS : ∀ v ∈ S, v ∈ U2 p) (hΦ : aeval Φ (∏ v ∈ S, (X - C v)) = 0) (n : ℕ) :
    ∃ M : Module.End ℤ_[p] (Lat p ι),
      Φ ^ p ^ (S.card + n) - 1 = (p : Module.End ℤ_[p] (Lat p ι)) ^ (n + 1) * M := by
  obtain ⟨Q, hQ⟩ := u_prod_eq S hS
  set F := ∏ v ∈ S, (X - C v) with hF
  set k := S.card with hk'
  set I : Ideal ℤ_[p][X] := Ideal.span {F} with hI
  set π := Ideal.Quotient.mk I with hπ
  have hπF : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self F)
  have h1 : (π X - 1) ^ k = (p : ℤ_[p][X] ⧸ I) * (-(π Q)) := by
    have h := congrArg π hQ
    rw [hπF, map_add, map_mul, map_pow, map_sub, map_one, map_natCast] at h
    linear_combination -h
  have hk : k ≤ p ^ k := (Nat.lt_pow_self hp.out.one_lt).le
  obtain ⟨c, hc⟩ := exists_add_pow_prime_pow_eq (hp := hp.out) (x := π X - 1) (y := 1) (n := k)
  have h2 : (p : ℤ_[p][X] ⧸ I) ∣ π X ^ p ^ k - 1 := by
    have e1 : π X ^ p ^ k = ((π X - 1) + 1) ^ p ^ k := by rw [sub_add_cancel]
    have e2 : (π X - 1) ^ p ^ k = (π X - 1) ^ (p ^ k - k) * (π X - 1) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    refine ⟨(π X - 1) ^ (p ^ k - k) * (-(π Q)) + (π X - 1) * c, ?_⟩
    rw [e1, hc, e2, h1]
    ring
  obtain ⟨d, hd⟩ := dvd_sub_pow_of_dvd_sub h2 n
  rw [one_pow, ← pow_mul, ← pow_add] at hd
  have H : ∀ a ∈ I, (aeval Φ).toRingHom a = 0 := by
    intro a ha
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [hΦ]
  set ψ := Ideal.Quotient.lift I (aeval Φ).toRingHom H with hψdef
  have hψ : ∀ g, ψ (π g) = aeval Φ g := fun g => Ideal.Quotient.lift_mk I _ H
  refine ⟨ψ d, ?_⟩
  have h3 := congrArg ψ hd
  rw [map_sub, map_pow, map_one, hψ, aeval_X, map_mul, map_pow, map_natCast] at h3
  exact h3

theorem u_natCast_pow_apply {ι : Type} (m j : ℕ) (M : Module.End ℤ_[p] (Lat p ι))
    (x : Lat p ι) (i : ι) :
    ((m : Module.End ℤ_[p] (Lat p ι)) ^ j * M) x i = (m : ℤ_[p]) ^ j * M x i := by
  rw [← Nat.cast_pow, Module.End.mul_apply, Module.End.natCast_apply, Pi.smul_apply, nsmul_eq_mul,
    Nat.cast_pow]

theorem exists_norm_pow_prime_pow_apply_sub_le {ι : Type} (Φ : Module.End ℤ_[p] (Lat p ι)) (S : Finset ℤ_[p])
    (hS : ∀ v ∈ S, v ∈ U2 p) (hΦ : aeval Φ (∏ v ∈ S, (X - C v)) = 0) :
    ∃ e : ℕ, ∀ (n : ℕ) (x : Lat p ι) (i : ι), ‖(Φ ^ p ^ (e + n)) x i - x i‖ ≤ InvPrimePow₂ p (n + 1) := by
  refine ⟨S.card, fun n x i => ?_⟩
  obtain ⟨M, hM⟩ := exists_pow_prime_pow_sub_one_eq_mul Φ S hS hΦ n
  have h : (Φ ^ p ^ (S.card + n)) x i - x i = (p : ℤ_[p]) ^ (n + 1) * M x i := by
    rw [← u_natCast_pow_apply, ← hM]
    simp
  rw [h, norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

variable (p) in
theorem formUniqueness_holds₂ : AuxiliaryLinearStatement p := fun _ Φ S hS hΦ => exists_norm_pow_prime_pow_apply_sub_le Φ S hS hΦ

end
end AbsoluteGrothendieck.SecondMomentDistributions.U
