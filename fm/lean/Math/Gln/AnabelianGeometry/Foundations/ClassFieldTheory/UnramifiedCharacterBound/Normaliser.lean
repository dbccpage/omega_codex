import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.NormaliserInclusion
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.PadicApproximation

namespace PadicSections
namespace G

section Nm
variable {p : ℕ} {E A : Type} [Field E] [Field A] [Algebra E A]

theorem appr_coprime {r : ℕ} [hr : Fact r.Prime] {β : ℤ_[r]} (hβ : IsUnit β) (M : ℕ)
    (hM : 1 ≤ M) : Nat.Coprime (PadicInt.appr β M) r := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hr.out]
  intro hd
  have h1 : ((PadicInt.appr β M : ℕ) : ℤ_[r]) ∈ (Ideal.span {(r : ℤ_[r]) ^ 1} : Ideal ℤ_[r]) := by
    rw [Ideal.mem_span_singleton]
    obtain ⟨k, hk⟩ := hd
    exact ⟨k, by rw [hk]; push_cast; ring⟩
  have h2 : β - (PadicInt.appr β M : ℤ_[r]) ∈ (Ideal.span {(r : ℤ_[r]) ^ 1} : Ideal ℤ_[r]) :=
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hM)) (PadicInt.appr_spec M β)
  have h3 : β ∈ (Ideal.span {(r : ℤ_[r]) ^ 1} : Ideal ℤ_[r]) := by
    have := Ideal.add_mem _ h2 h1
    simpa using this
  have h4 := (PadicInt.norm_le_pow_iff_mem_span_pow β 1).mpr h3
  rw [PadicInt.isUnit_iff.mp hβ] at h4
  have h5 : (r : ℝ) ^ (-((1 : ℕ) : ℤ)) < 1 := by
    rw [zpow_neg, Nat.cast_one, zpow_one]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hr.out.one_lt)
  linarith

theorem inv_conj_mem_geometricSpanWith {r : ℕ} [hr : Fact r.Prime] {N : Subgroup (GaloisClosureAutGroup E A)} (hN : IsOpenNormalGalois N)
    {x g : GaloisClosureAutGroup E A} (hx : x ∈ GeometricAutSubgroup p E A) {β : ℤ_[r]} (hβ : IsUnit β)
    (hpr : IsProPrimeElement r x) (hrel : IsConjugateAdicPower r x g β) : g⁻¹ * x * g ∈ GeometricSpanWith p N x := by
  obtain ⟨M0, hM0⟩ := pow_appr_inv_mul_conj_mem_inf hN hx hpr hrel
  set M := max M0 1
  set m := PadicInt.appr β M
  have hz := hM0 M (le_max_left _ _)
  set z := (x ^ m)⁻¹ * (g * x * g⁻¹)
  set u := g⁻¹ * x * g
  have hz' : g⁻¹ * z * g ∈ N ⊓ GeometricAutSubgroup p E A := by
    have := conj_mem_inf_geometricAutSubgroup hN.1 g⁻¹ z hz
    simpa using this
  have hum : u ^ m ∈ GeometricSpanWith p N x := by
    have e : u ^ m = x * (g⁻¹ * z * g)⁻¹ := by
      simp only [u, z]
      rw [show g⁻¹ * x * g = g⁻¹ * x * g⁻¹⁻¹ by rw [inv_inv], conj_pow]
      group
    rw [e]
    exact Subgroup.mul_mem _ (geometricSpanWith_mem p N x)
      (Subgroup.inv_mem _ (mem_geometricSpanWith_of_mem_inf N x hz'))
  obtain ⟨hNn, s, hs⟩ := hN
  choose K hK using hpr
  set k := s.sup K
  have hxk : x ^ (r ^ k) ∈ N ⊓ GeometricAutSubgroup p E A :=
    ⟨hs _ (fun b hb => isProPrimeElement_up (hK b) k (Finset.le_sup hb)), Subgroup.pow_mem _ hx _⟩
  have huk : u ^ (r ^ k) ∈ GeometricSpanWith p N x := by
    have e : u ^ (r ^ k) = g⁻¹ * x ^ (r ^ k) * g⁻¹⁻¹ := by
      simp only [u]
      rw [← conj_pow, inv_inv]
    rw [e]
    have := conj_mem_inf_geometricAutSubgroup hNn g⁻¹ _ hxk
    exact mem_geometricSpanWith_of_mem_inf N x this
  have hcop : IsCoprime (m : ℤ) ((r ^ k : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr
      (Nat.Coprime.pow_right k (appr_coprime hβ M (le_max_right _ _)))
  obtain ⟨α, β', hab⟩ := hcop
  have e : u = (u ^ m) ^ α * (u ^ (r ^ k)) ^ β' := by
    rw [← zpow_natCast, ← zpow_natCast u (r ^ k), ← zpow_mul, ← zpow_mul, ← zpow_add,
      mul_comm (m : ℤ), mul_comm ((r ^ k : ℕ) : ℤ), hab, zpow_one]
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hum _) (Subgroup.zpow_mem _ huk _)

theorem inv_conj_mem_geometricSpanWith₂ {r : ℕ} [Fact r.Prime] {N : Subgroup (GaloisClosureAutGroup E A)} (hN : IsOpenNormalGalois N)
    {x g : GaloisClosureAutGroup E A} (hx : x ∈ GeometricAutSubgroup p E A) {β : ℤ_[r]} (hβ : IsUnit β)
    (hpr : IsProPrimeElement r x) (hrel : IsConjugateAdicPower r x g β) :
    ∀ h ∈ GeometricSpanWith p N x, g⁻¹ * h * g ∈ GeometricSpanWith p N x := by
  have hle : GeometricSpanWith p N x ≤ (GeometricSpanWith p N x).comap (MulAut.conj g⁻¹).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    intro h hh
    rcases hh with hh | hh
    · show (MulAut.conj g⁻¹) h ∈ GeometricSpanWith p N x
      rw [MulAut.conj_apply, hh, inv_inv]
      exact inv_conj_mem_geometricSpanWith hN hx hβ hpr hrel
    · show (MulAut.conj g⁻¹) h ∈ GeometricSpanWith p N x
      rw [MulAut.conj_apply]
      exact mem_geometricSpanWith_of_mem_inf N x (conj_mem_inf_geometricAutSubgroup hN.1 g⁻¹ h hh)
  intro h hh
  have := hle hh
  rw [Subgroup.mem_comap] at this
  simpa [MulAut.conj_apply] using this

theorem mem_geometricSpanWith_iff_conj_mem {r : ℕ} [Fact r.Prime] {N : Subgroup (GaloisClosureAutGroup E A)} (hN : IsOpenNormalGalois N)
    {x g : GaloisClosureAutGroup E A} (hx : x ∈ GeometricAutSubgroup p E A) {β : ℤ_[r]} (hβ : IsUnit β)
    (hpr : IsProPrimeElement r x) (hrel : IsConjugateAdicPower r x g β) :
    ∀ h : GaloisClosureAutGroup E A, h ∈ GeometricSpanWith p N x ↔ g * h * g⁻¹ ∈ GeometricSpanWith p N x := by
  intro h
  constructor
  · exact conj_mem_geometricSpanWith₂ hN hx hpr hrel h
  · intro hh
    have := inv_conj_mem_geometricSpanWith₂ hN hx hβ hpr hrel _ hh
    simpa [mul_assoc] using this

end Nm

end G
end PadicSections
