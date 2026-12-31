import Gln.GaussianModel.LanglandsGroup.Group.FrobeniusExistence
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Energy

namespace FiniteCoverTheory.Infinity
open GaussianFoundations GaussianFoundations.Integers Filter MeasureTheory Set
open GaussianFoundations.Motives.Conductors (slice)
open LanglandsGroupTheory (frob)
variable {L L' L'' : Lin} [World L] [Large L] [World L'] [Sheaves L'] [Places L'] [World L''] [Sheaves L''] [Places L''] {Θ : Integers.Theta L}
  {Z : Flow} {N : Cover Θ Z} {κ κ' : Measure Z} {H : Type} [Group H] [TopologicalSpace H]

theorem crosses_unique {𝓔 𝓔' : Zeros.Energy Z} (k : 𝓔.Crosses κ) (k' : 𝓔'.Crosses κ') (e : ∀ ψ, 𝓔.Fin ψ → 𝓔'.Fin ψ ∧ 𝓔.E ψ = 𝓔'.E ψ) :
    κ = κ' := by
  refine 𝓔.measure_ext k.radon k'.radon fun B C b c d => ?_
  have z : 𝓔.Tame 0 := ⟨by simpa using (𝓔.smul b.1 le_rfl).1, continuous_const⟩
  have t {A} (a : 𝓔.Tame A) : 𝓔'.Tame A := ⟨(e _ a.1).1, a.2⟩
  refine (k.len z b c d).symm.trans (.trans ?_ (k'.len (t z) (t b) (t c) d))
  simp [Zeros.Energy.len, (e _ z.1).2, (e _ b.1).2, (e _ c.1).2, (e _ (𝓔.add b.1 c.1).1).2]

theorem ae_slice (R : Realisation N L') (k : R.curve.square.energy.Crosses κ) (π : Z →ₜ* H) (lie : Galois.NoSmallSubgroups H) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ j > 0, ∀ᵐ z ∂slice κ p j, IsConj (π (frob N p) ^ j) (π z) := by
  obtain ⟨κ', S, s, h⟩ := Motives.GaloisCurveConstruction.exists_spectrum (Motives.GaloisCurveConstruction.arithmetic R)
  obtain rfl := crosses_unique k s.crosses fun _ f => ⟨f, rfl⟩
  filter_upwards [LanglandsGroupTheory.eventually_periods N π lie] with p per j pos
  obtain ⟨v, l, -⟩ := Maass.Legs.Frozen.exists_place (Motives.GaloisCurveConstruction.arithmetic R) p
  obtain ⟨e, Ω, _, x, m, lx⟩ := LanglandsGroupTheory.isFrobenius_frob N p
  refine (h p v l j pos).mono ?_
  rintro _ ⟨a, u, mem, q, rfl⟩
  obtain ⟨g, c⟩ := per x _ lx (LanglandsGroupTheory.Group.hasLength_point R l) _ (pow_mem m j) u (Motives.GaloisCurveConstruction.stab_val R mem) (by simp [q, e])
  exact isConj_iff.2 ⟨π a * π g, by simp [c, mul_assoc]⟩

theorem crosses_eq (lie : Z.Lie) (R : Realisation N L') (R' : Realisation N L'') (k : R.curve.square.energy.Crosses κ)
    (k' : R'.curve.square.energy.Crosses κ') : κ = κ' := by
  obtain ⟨_, S, s, -⟩ := Motives.GaloisCurveConstruction.exists_spectrum (Motives.GaloisCurveConstruction.arithmetic R)
  obtain ⟨_, S', s', -⟩ := Motives.GaloisCurveConstruction.exists_spectrum (Motives.GaloisCurveConstruction.arithmetic R')
  refine crosses_unique k k' fun ψ f => ?_
  obtain ⟨x, y⟩ := Motives.Conductors.energy_pull ⟨.id Z, Function.surjective_id, fun _ => rfl⟩ k k' s.gives s'.gives s.integral s'.integral
    ((eventually_prime ((ae_slice R k (.id Z) lie).and (ae_slice R' k' (.id Z) lie))).mono
      fun p h hp j z => ⟨_, (h hp).1 j z, (h hp).2 j z⟩) (Zeros.Energy.profile _ f)
  exact ⟨x.1 f, y (x.1 f)⟩

end FiniteCoverTheory.Infinity
