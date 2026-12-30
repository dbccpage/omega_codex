import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Diagonal
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.ScalarsOfSum
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Laurent
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ReferenceFunction
noncomputable section
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Witt)
open scoped MC
open MC (𝕆)
variable {p N M : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] [NeZero M] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {R R' C : Type}
  [CommRing R] [IsCNL R] [PComplete p R] [Algebra (Z2 p) R] [CommRing R'] [IsCNL R'] [PComplete p R'] [Algebra (Z2 p) R']
  [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C]

theorem exists_boundedLaurentSeries_point {A : Type} [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [CompleteSpace A] [IsUltrametricDist A]
    {ι : R →+* A} (h : IsPt p ι) : ∃ (x : BanachAlgebraPoint p R C) (i : A →A[C] x.A) (co : ℤ → x.A →L[C] A), (∀ a, x.baseRingHom₂ a = i (ι a)) ∧
      (∀ k a, co k (x.ι a) = ι (MC.𝕆.coeff k a)) ∧ (∀ k a y, co k (i a * y) = a * co k y) ∧ (∀ y, IsLUB (.range (‖co · y‖)) ‖y‖) ∧
      (NormMulClass A → NormMulClass x.A) := by
  obtain ⟨f, pt, a, b⟩ := ContinuationRules.BoundedLaurentSeries.exists_hom h
  exact ⟨{ A := ContinuationRules.BoundedLaurentSeries A, ι := f, pt }, ContinuationRules.BoundedLaurentSeries.incl A C, fun k => ContinuationRules.BoundedLaurentSeries.coL A C k, a, b, fun k a y => ContinuationRules.BoundedLaurentSeries.const_mul y k a,
    fun y => ⟨Set.forall_mem_range.2 (ContinuationRules.BoundedLaurentSeries.le_norm y), fun _ u => (ContinuationRules.BoundedLaurentSeries.norm_le y).2 fun k => u ⟨k, rfl⟩⟩, fun _ => inferInstanceAs (NormMulClass (ContinuationRules.BoundedLaurentSeries A))⟩

namespace Torus.Continues
variable {𝒯 𝒯' : Torus K} {F : Model 𝔈 K} {s : Bool} {b b' : ℤ} {φ : GL (Fin N) K → R} {ω ω' : Rˣ} {Θ Θ' : MC.𝔸 R 𝒯.G} {x : BanachAlgebraPoint p R C}
  {f f' : Chars 𝒯.G C → x.A} {w : Fin N → ℤ} {w' : Fin M → ℤ}

section
variable (h : 𝒯.Continues F s b φ ω Θ x f)
include h
theorem mono (e : b ≤ b') : 𝒯.Continues F s b' φ ω Θ x f :=
  have ⟨y, α, z, hz, u, a, k⟩ := h
  ⟨y, α, z, hz, u, a.mono e, ContinuationRules.cont_mono k e⟩
theorem unique (h' : 𝒯.Continues F s b φ ω Θ x f') : Set.EqOn f f' (𝒯.dom C s b) := ContinuationRules.continues_unique h h'
theorem add (h' : 𝒯.Continues F s b φ ω Θ' x f') (hφ : EF.Op.IsCont (maximalIdeal R) φ) : 𝒯.Continues F s b φ ω (Θ + Θ') x (f + f') :=
  ContinuationRules.continues_add h h' hφ

theorem smul (m : Two.Maps 𝒯.E R 𝒯.d) (a : MC.𝕀 R 𝒯.G) (c : 𝕆 R) :
    𝒯.Continues F s b φ ω (c • (m.mc (Two.of _ _ a) * Θ)) x fun χ => x.ι c * ev (x.ι.comp (MC.𝕆.of R)) a χ * f χ := ContinuationRules.continues_smul h m a c

theorem of_smul {a : R} (e : Θ = a • Θ') (ext : 𝒯.Ext F s φ Θ') (reg : IsRegular a) (cl : Topology.IsClosedEmbedding (x.baseRingHom₂ a * ·)) :
    ∃ f', 𝒯.Continues F s b φ ω Θ' x f' ∧ ∀ χ ∈ 𝒯.dom C s b, f χ = x.baseRingHom₂ a * f' χ := ContinuationRules.continues_div h e ext reg cl

theorem push (hφ : EF.Op.IsCont (maximalIdeal R) φ) (π : 𝒯.G →ₜ* 𝒯'.G) (e : ∀ z, π (𝒯.S.π z) = 𝒯'.S.π z) (d : ∀ g, 𝒯'.d (π g) = 𝒯.d g) :
    𝒯'.Continues F s b φ ω (Iwasawa.push _ π Θ) x fun χ => f (χ.comp π) := ContinuationRules.continues_push h hφ π e d
end

variable (h : 𝒯.Continues F s b (ref R w) ω Θ x f)
include h

theorem map (anti : StrictAnti w) (hb : ∀ i, 1 ≤ w i + b) (j : R →+* R') [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ R' z)
    {x' : BanachAlgebraPoint p R' C} (r : x.A →A[C] x'.A) (e : ∀ a, r (x.ι a) = x'.ι (MC.𝕆.map j a)) :
    𝒯.Continues F s b (ref R' w) (ω.map j) (MC.measureRingMap j Θ) x' (r ∘ f) := ContinuationRules.continues_reference_map h anti hb j hj r e

theorem mul [Algebra (Witt p) R] [EF.Op.Agree p R] {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p)
    (hW : ∀ y : Witt p, x.baseRingHom₂ (algebraMap _ R y) = algebraMap ℂ_[p] x.A (y : ℂ_[p])) (h' : 𝒯.Continues F s b (ref R w') ω' Θ' x f') (anti : StrictAnti (Fin.append w w'))
    (hb : ∀ i, 1 ≤ w' i + b) (m : Two.Maps 𝒯.E R 𝒯.d) : 𝒯.Continues F s b (ref R (Fin.append w w')) (ω * ω')
      (𝒯.atInf m (EF.Op.kappa F s N M 𝒯.S R) (fun z => ref R w (Vec.cen N F z.1) * ref R w' (Vec.cen M F z.2))
        (fun z => (Vec.cen N F z.1).det * (Vec.cen M F z.2).det) * Θ * Θ') x (f * f') := ContinuationRules.continues_mul h Q root hW h' anti hb m

end Torus.Continues
end ArtinAllFields.EF.An
