import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.PowerRelationIterates
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.Statements

namespace PadicSections
namespace G

section Nm
variable {p : ℕ} {E A : Type} [Field E] [Field A] [Algebra E A]

theorem conj_mem_geometricAutSubgroup (s g : GaloisClosureAutGroup E A) (hg : g ∈ GeometricAutSubgroup p E A) :
    s * g * s⁻¹ ∈ GeometricAutSubgroup p E A := by
  intro c hc
  obtain ⟨n, hn, hcn⟩ := hc
  have h1 : IsFrobeniusPeriodicConstant p A (s.symm c) := ⟨n, hn, by rw [← map_pow, hcn]⟩
  show s (g (s.symm c)) = c
  rw [hg _ h1]
  exact s.apply_symm_apply c

theorem conj_mem_inf_geometricAutSubgroup {N : Subgroup (GaloisClosureAutGroup E A)} (hN : N.Normal) (s h : GaloisClosureAutGroup E A)
    (hh : h ∈ N ⊓ GeometricAutSubgroup p E A) : s * h * s⁻¹ ∈ N ⊓ GeometricAutSubgroup p E A :=
  ⟨hN.conj_mem h hh.1 s, conj_mem_geometricAutSubgroup s h hh.2⟩

theorem mem_geometricSpanWith_of_mem_inf (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) {h : GaloisClosureAutGroup E A}
    (hh : h ∈ N ⊓ GeometricAutSubgroup p E A) : h ∈ GeometricSpanWith p N x :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ hh)

theorem eventually_pow_appr_inv_mul_conj_fixes {r : ℕ} [Fact r.Prime] {x g : GaloisClosureAutGroup E A} {β : ℤ_[r]}
    (hpr : IsProPrimeElement r x) (hrel : IsConjugateAdicPower r x g β) (s : Finset A) :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → ∀ b ∈ s,
      ((x ^ PadicInt.appr β M)⁻¹ * (g * x * g⁻¹)) b = b := by
  have hy := actsAsPadicPower_of_isConjugateAdicPower hpr hrel
  choose K hK using hpr
  refine ⟨s.sup K, fun M hM b hb => ?_⟩
  have hb' : (x ^ (r ^ M)) b = b := isProPrimeElement_up (hK b) M (le_trans (Finset.le_sup hb) hM)
  rw [AlgEquiv.mul_apply, hy M b hb']
  exact (x ^ PadicInt.appr β M).symm_apply_apply b

theorem pow_appr_inv_mul_conj_mem_inf {r : ℕ} [Fact r.Prime] {N : Subgroup (GaloisClosureAutGroup E A)} (hN : IsOpenNormalGalois N)
    {x g : GaloisClosureAutGroup E A} (hx : x ∈ GeometricAutSubgroup p E A) {β : ℤ_[r]}
    (hpr : IsProPrimeElement r x) (hrel : IsConjugateAdicPower r x g β) :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      (x ^ PadicInt.appr β M)⁻¹ * (g * x * g⁻¹) ∈ N ⊓ GeometricAutSubgroup p E A := by
  obtain ⟨_, s, hs⟩ := hN
  obtain ⟨M0, hM0⟩ := eventually_pow_appr_inv_mul_conj_fixes hpr hrel s
  refine ⟨M0, fun M hM => ⟨hs _ (hM0 M hM), ?_⟩⟩
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hx _))
    (conj_mem_geometricAutSubgroup g x hx)

theorem conj_mem_geometricSpanWith {r : ℕ} [Fact r.Prime] {N : Subgroup (GaloisClosureAutGroup E A)} (hN : IsOpenNormalGalois N)
    {x g : GaloisClosureAutGroup E A} (hx : x ∈ GeometricAutSubgroup p E A) {β : ℤ_[r]}
    (hpr : IsProPrimeElement r x) (hrel : IsConjugateAdicPower r x g β) : g * x * g⁻¹ ∈ GeometricSpanWith p N x := by
  obtain ⟨M0, hM0⟩ := pow_appr_inv_mul_conj_mem_inf hN hx hpr hrel
  have hz := mem_geometricSpanWith_of_mem_inf N x (hM0 M0 le_rfl)
  have hxm : x ^ PadicInt.appr β M0 ∈ GeometricSpanWith p N x := Subgroup.pow_mem _ (geometricSpanWith_mem p N x) _
  have := Subgroup.mul_mem _ hxm hz
  simpa [mul_assoc] using this

theorem conj_mem_geometricSpanWith₂ {r : ℕ} [Fact r.Prime] {N : Subgroup (GaloisClosureAutGroup E A)} (hN : IsOpenNormalGalois N)
    {x g : GaloisClosureAutGroup E A} (hx : x ∈ GeometricAutSubgroup p E A) {β : ℤ_[r]}
    (hpr : IsProPrimeElement r x) (hrel : IsConjugateAdicPower r x g β) :
    ∀ h ∈ GeometricSpanWith p N x, g * h * g⁻¹ ∈ GeometricSpanWith p N x := by
  have hle : GeometricSpanWith p N x ≤ (GeometricSpanWith p N x).comap (MulAut.conj g).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    intro h hh
    rcases hh with hh | hh
    · show (MulAut.conj g) h ∈ GeometricSpanWith p N x
      rw [MulAut.conj_apply, hh]
      exact conj_mem_geometricSpanWith hN hx hpr hrel
    · show (MulAut.conj g) h ∈ GeometricSpanWith p N x
      rw [MulAut.conj_apply]
      exact mem_geometricSpanWith_of_mem_inf N x (conj_mem_inf_geometricAutSubgroup hN.1 g h hh)
  intro h hh
  have := hle hh
  rw [Subgroup.mem_comap] at this
  simpa [MulAut.conj_apply] using this

end Nm

end G
end PadicSections
