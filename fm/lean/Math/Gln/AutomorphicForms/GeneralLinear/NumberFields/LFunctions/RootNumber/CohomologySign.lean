import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.CohomologySignStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.PointCountsUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.Steps

open Filter MeasureTheory GaussianFoundations GaussianFoundations.Integers QuaternionForms LanglandsGroupTheory
open scoped ComplexConjugate

namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link

theorem hasSign {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (hE : Equipped L) (hA : IsAbsolute N) {a} (h : V.IsRep N a)
    (st : ∀ᶠ p : Nat.Primes in cofinite, (a p).map conj = a p) : HasSign a := by
  obtain ⟨L', _, _, _, S, hE, m, -⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := S.ground.large
  obtain ⟨ι, j, κ, Sp, M, cq, -⟩ := one L' Z S hE
  obtain ⟨d, π, h⟩ := h
  have c : Automorphic.IsChar d fun z => (π z).val.trace := Automorphic.isChar_iff.2 ⟨π, π.continuous, fun _ => rfl⟩
  have c' (p) := c.comp (j p).toMonoidHom (j p).continuous
  obtain ⟨β, μ, ε, n, e, -, l⟩ := cq d _ c
  have b : ∀ᶠ p : Nat.Primes in cofinite, β p = a p := by
    filter_upwards [h, M.large _ π (FiniteCoverTheory.Join.lie_unitary d), m.frobenius π (FiniteCoverTheory.Join.lie_unitary d)] with p h ⟨h0, h1⟩ h2
    rw [← h _ (isFrobenius_frob N p)]
    refine ((s_mass s_codim p d _ _ (c' p) (l p).1).1 _ ⟨fun z hz => ⟨0, by simp [s_uni _ _ z hz]⟩, fun g k hg => ?_⟩).symm
    obtain ⟨θ, hθ⟩ := QuaternionForms.Local.deg_surjective (p := p) 1
    obtain ⟨x, hx⟩ := h2 _ _ (isFrobenius_frob N p) (isFrobenius_frob S.E.toCover p)
    have e := h0 (((θ, 1) ^ (k : ℕ))⁻¹ * g) (by simp [Local.Fields.deg_mul, Local.Fields.deg_inv, Local.Fields.deg_pow, hθ, hg])
    simp only [map_mul, map_inv, map_pow, inv_mul_eq_one] at e
    obtain ⟨y, hy⟩ := isConj_iff.1 (((isConj_iff.2 ⟨π x, by rw [← map_inv, ← map_mul, ← map_mul]; exact hx.symm⟩).trans (h1 (θ, 1) hθ)).pow k)
    have i (τ : WeilGroup.inertia p) : π (j p (g * (τ.1, 1))) = π (j p g) := by rw [map_mul, map_mul, h0 (τ.1, 1) τ.2, mul_one]
    rw [Good.sp_eq (s_uni _ _), FunctorialLifts₂.ps, uni_pow]
    show ⨍ τ : WeilGroup.inertia p, (π (j p (g * (τ.1, 1)))).val.trace ∂Measure.haar = _
    simp only [i, average_const, ← e, ← hy, Submonoid.coe_mul]
    rw [Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
  refine ⟨β, μ, ε, d, n, _, b, mul_self_eq_one_iff.1 ?_, fun p => ⟨c' p, l p⟩, fun β' μ' N ε' b' =>
    ⟨fun e' => eqnApi.uniq e' e ((b'.and b).mono fun _ x => x.1.trans x.2.symm), fun ⟨x, y, z, w⟩ => x ▸ y ▸ z ▸ w ▸ e⟩⟩
  have := (eqnApi.uniq (eqnApi.star e) e ((b.and st).mono fun p x => by beta_reduce; rw [x.1, x.2])).2.2.2
  nth_rw 2 [← this]
  rw [Complex.mul_conj', e.norm]; simp

theorem joinSign_of (C : V.Core) (r : W.St_res) : JoinSign := by
  obtain ⟨L, _, _, Θ, Z, N, hE, hA, h⟩ := C
  suffices s : AllVarieties HasSign from ⟨s, fun K _ _ => W.all r s K⟩
  refine fun d c S s => ⟨(h d c S s).1, fun n α x j l => hasSign hE hA ((h d c S s).2 n α x j l) ?_⟩
  have y : Counts d c S n fun j p => (α j p).map conj := fun p hp pp => ⟨by simpa using (x p hp pp).1, fun K _ _ m hm => by
    simpa [map_multiset_sum] using congrArg conj ((x p hp pp).2 K m hm)⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop n)] with p hp
  conv_rhs => rw [normalised, V.s_uniq d c S n α n _ x y p hp hp p.2 j l]
  simp [normalised]

end GeneralLinearForms.EpsilonFactors₂
