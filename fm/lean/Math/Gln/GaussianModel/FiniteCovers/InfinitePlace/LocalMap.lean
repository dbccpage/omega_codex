import Gln.GaussianModel.FiniteCovers.InfinitePlace.CrossingMeasure
import Gln.GaussianModel.FiniteCovers.InfinitePlace.CrossingMeasureUnique
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.Main
import Gln.GaussianModel.QuaternionForms.LocalFactors.ThetaCodeField

namespace FiniteCoverTheory.Infinity
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Laurent MeasureTheory Set Filter
open QuaternionForms (CField OpsIn Translations Special WeilReal HasValue)
open QuaternionForms.Cone (Arithmetic)
open LanglandsGroupTheory (frob)
open Maass.Legs (CoverPoint)
open scoped ENNReal
variable {L L' Ω : Lin} [World L] [Large L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z}
  {K : Type} [CField K] {α : Translations K Flow.line} {X : α.Extension Z} {ψ : OpsIn X.L L} {κ : Measure Z} (k : ψ.PresentsCover N X.β)
include k

theorem exists_arithmetic : ∃ (L' : Lin) (_ : World L') (R : Realisation N L') (κ : Measure Z), R.curve.square.energy.Crosses κ ∧ Arithmetic X.β κ := by
  obtain ⟨L', _, R, κ, c, G⟩ := k.globalCurve
  obtain ⟨_, S, s, -⟩ := Motives.GaloisCurveConstruction.exists_spectrum (Motives.GaloisCurveConstruction.arithmetic R)
  exact ⟨L', _, R, κ, c, k.algClosed N.act.constants_le, G, S, ⟨_, c, s.gives⟩, s.integral⟩

theorem arithmetic (lie : Z.Lie) (R : Realisation N L') (c : R.curve.square.energy.Crosses κ) : Arithmetic X.β κ :=
  have ⟨_, _, R', _, c', A⟩ := exists_arithmetic k
  crosses_eq lie R' R c' c ▸ A

theorem exists_special (x : CoverPoint N Ω) : ∃ (E : Type) (_ : OpField E) (z : Special X.L E), x.periods ≤ X.β.periods z := by
  let y := x.toPPoint.after ψ.toSitedFieldEmbedding fun _ _ Y => (k.range_eq N.act.constants_le).le ⟨Y, trivial, rfl⟩
  have e (a) : y (toOp X.L a).graph = x (ψ a).graph := congrArg (x ·) (OpsIn.toFEmb_graph a)
  obtain ⟨E, _, z, χ, h, -⟩ := Special.exists_of_point (.of (toOp X.L)) y fun c m => HasValue.exists_iff_top.2 <| by
    rw [OpsIn.coe_of, e, ← x.map_map _ (k.mem_consts.1 m)]; simp
  refine ⟨E, _, z, fun σ m a => ?_⟩
  have same (b) : X.β σ a ∈ z.finite ∧ χ (z (X.β σ a)) = b ↔ a ∈ z.finite ∧ χ (z a) = b := by
    rw [← h, ← h, HasValue, HasValue, OpsIn.coe_of, e, e, k.act, m _ _ (k.mem_range.1 ⟨a, rfl⟩)]
  by_cases f : a ∈ z.finite
  · exact QuaternionForms.SpecialPoints.injective χ ((same _).2 ⟨f, rfl⟩).2
  · exact (z.junk fun g => f ((same _).1 ⟨g, rfl⟩).1).trans (z.junk f).symm

theorem unramified (lie : Z.Lie) : ∀ᶠ p : Nat.Primes in cofinite, ∀ o : X.β.Place, o.IsOver p → ∀ σ ∈ o.D, Z.pos σ = 0 → σ = 1 := by
  obtain ⟨_, _, R, κ, c, A⟩ := exists_arithmetic k
  let f : Z →ₜ* Z.ker := ⟨Z.phase.codRestrict _ Z.pos_phase, Z.continuous_phase.subtype_mk _⟩
  refine (ae_slice R c f (lie_iff.1 lie)).mono fun p h o l σ m z => ?_
  have : Z.phase σ = 1 := congrArg Subtype.val ((A.stabiliser f h l).1 σ m z)
  simpa [Z.phase_apply, z] using this

variable [α.Integral] (H : α.Hypothesis)
include H

theorem isInfinite_of_isLocalMap {ι : WeilReal →ₜ* Z} (h : α.IsLocalMap X.β X.i ⊤ (·.1.1) ι) : IsInfinite N ι := by
  obtain ⟨I, g, e⟩ := AtInfinity.exists_of_isLocalMap h
  obtain ⟨_, _, R, κ, c, A⟩ := exists_arithmetic k
  refine ⟨frob N, LanglandsGroupTheory.isFrobenius_frob N, .of_equation (by simp [e, I.pos_ι]) (fun ρ gamma f => ?_)
    (.of_forall fun p => (LanglandsGroupTheory.isFrobenius_frob N p).pos)⟩
  obtain ⟨a, t⟩ := A.crossing.choose_spec.exists_terms ρ
  obtain ⟨M, r, q, usual, eq⟩ := I.equation A H t (gamma := gamma) (by simpa only [e, ρ.char_comm _ g⁻¹, inv_mul_cancel_left] using f)
  have large := t.large A.full (θ := fun p => if h : p.Prime then frob N ⟨p, h⟩ else 1) <|
    (eventually_prime (ae_slice R c (toUnitary ρ) Motives.Local.noSmall_unitary)).mono fun p h hp j z => (h hp j z).mono fun z c => by
      obtain ⟨u, c⟩ := isConj_iff.1 c
      change (toUnitary ρ z).1.trace = (toUnitary ρ _).1.trace
      rw [← c, Submonoid.coe_mul, Matrix.trace_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]; simp [hp]
  refine ⟨M, r, q, usual, (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ large)).mono fun p h s l => ?_⟩
  refine (eq p s l).trans (congrArg _ (tsum_congr fun j => ?_))
  rw [h p.2 j j.2, dite_eq_left p.2]

end FiniteCoverTheory.Infinity
