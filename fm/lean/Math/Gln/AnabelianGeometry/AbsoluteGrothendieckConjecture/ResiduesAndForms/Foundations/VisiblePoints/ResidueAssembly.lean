import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.LocalResidueStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.PrincipalParts

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

open scoped Classical in
theorem localResidueSumFormula_skel (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k)
    (N : ℕ) (yr : Fin N → Y)
    (hyr : ∀ y, ∃! r, sameVanishingIdeal k (fun j => algebraMap HH Ω (u y j))
      (fun j => algebraMap HH Ω (u (yr r) j)))
    (b i : Fin N → Fin (d + 1)) (hi : ∀ r, D' (i r) (u (yr r) (b r)) ≠ 0)
    (G : Fin N → Type) [∀ r, Field (G r)] [∀ r, Algebra k (G r)] [∀ r, Algebra (RatFunc k) (G r)]
    [∀ r, FiniteDimensional (RatFunc k) (G r)] [∀ r, IsScalarTower k (RatFunc k) (G r)]
    (ι : ∀ r, G r →ₐ[k] Ω)
    (hι : ∀ r, presentsGeometricComponent k (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r))
    (w : Fin (d + 1) → K) (q : Fin (d + 1) → k) (a : Fin (d + 1)) (hqa : q a ≠ 0)
    (n : ℕ) (A B : MvPolynomial (Fin (d + 1)) k) (hA : A.IsHomogeneous n) (hB : B.IsHomogeneous n)
    (hBq : eval q B ≠ 0) (φ : ∀ r, G r)
    (hφ : ∀ r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 →
      ι r (φ r) = eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) A /
          eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B *
        algebraMap HH Ω (M (yr r) * (∑ j, algebraMap K HH (w j) * u (yr r) j) * u (yr r) (i r) /
          D' (i r) (u (yr r) (b r))))
    (ka : Type) [Field ka] [CharZero ka] (ιk : k →+* ka) (tq : ka)
    (F' : Fin N → Type) [∀ r, Field (F' r)] [∀ r, Algebra ka (F' r)]
    [∀ r, Algebra (RatFunc ka) (F' r)] [∀ r, FiniteDimensional (RatFunc ka) (F' r)]
    [∀ r, IsScalarTower ka (RatFunc ka) (F' r)] (hh : ∀ r, F' r)
    (hT4 : ∀ r, ∑ V ∈ (AbsoluteGrothendieck.ResiduesAndForms.C.Res.finite_liesOver_thm (F := F' r) (Polynomial.monic_X_sub_C tq)
        (Polynomial.irreducible_X_sub_C tq)).toFinset, AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V (hh r) =
      AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (Polynomial.X - Polynomial.C tq) (Algebra.trace (RatFunc ka) (F' r) (hh r)))
    (hT56 : ∀ r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 →
      ∑ V ∈ (AbsoluteGrothendieck.ResiduesAndForms.C.Res.finite_liesOver_thm (F := F' r) (Polynomial.monic_X_sub_C tq)
        (Polynomial.irreducible_X_sub_C tq)).toFinset, AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V (hh r) =
      ιk (∑ᶠ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
          placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V},
          AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φ r)))
    (hT0 : ∀ r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B = 0 →
      ∑ V ∈ (AbsoluteGrothendieck.ResiduesAndForms.C.Res.finite_liesOver_thm (F := F' r) (Polynomial.monic_X_sub_C tq)
        (Polynomial.irreducible_X_sub_C tq)).toFinset, AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V (hh r) = 0)
    (hT3 : AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (Polynomial.X - Polynomial.C tq)
        (∑ r, Algebra.trace (RatFunc ka) (F' r) (hh r)) =
      ιk (eval q A / eval q B *
        ∑ c, (if areProportional (fun j => algebraMap K k (x c j)) q then
          ∑ j, algebraMap K k (w j) * algebraMap K k (x c j) else 0))) :
    ∑ r, (if eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 then
        ∑ᶠ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
          placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V},
          AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φ r)
      else 0) =
      eval q A / eval q B *
        ∑ c, (if areProportional (fun j => algebraMap K k (x c j)) q then
          ∑ j, algebraMap K k (w j) * algebraMap K k (x c j) else 0) := by
  apply ιk.injective
  rw [← hT3]
  let ρ : RatFunc ka →+ ka := AddMonoidHom.mk' (AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (Polynomial.X - Polynomial.C tq))
    (AbsoluteGrothendieck.ResiduesAndForms.C.Res.principal_res_add (Polynomial.monic_X_sub_C _) (Polynomial.irreducible_X_sub_C _))
  have e : ∀ g, AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (Polynomial.X - Polynomial.C tq) g = ρ g := fun _ => rfl
  rw [e, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← e, ← hT4 r]
  by_cases hBr : eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B = 0
  · rw [if_neg (not_not.mpr hBr), map_zero, hT0 r hBr]
  · rw [if_pos hBr, hT56 r hBr]

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
