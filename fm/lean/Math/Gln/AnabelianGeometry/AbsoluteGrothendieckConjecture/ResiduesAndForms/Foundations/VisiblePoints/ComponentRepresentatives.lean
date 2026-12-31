import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.GeometricComponentExistence

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

def geometricComponentSetoid (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {n : ℕ} {Y : Type}
    (v : Y → Fin n → Ω) : Setoid Y where
  r y y' := sameVanishingIdeal k (v y) (v y')
  iseqv :=
    { refl := fun _ _ => Iff.rfl
      symm := fun h P => (h P).symm
      trans := fun h1 h2 P => (h1 P).trans (h2 P) }

theorem componentPresentationsExist_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) :
    ∃ (N : ℕ) (yr : Fin N → Y) (b i : Fin N → Fin (d + 1)) (G : Fin N → Type)
      (_ : ∀ r, Field (G r)) (_ : ∀ r, Algebra k (G r)) (_ : ∀ r, Algebra (RatFunc k) (G r))
      (_ : ∀ r, FiniteDimensional (RatFunc k) (G r)) (_ : ∀ r, IsScalarTower k (RatFunc k) (G r))
      (ι : ∀ r, G r →ₐ[k] Ω),
      (∀ y, ∃! r, sameVanishingIdeal k (fun j => algebraMap HH Ω (u y j))
        (fun j => algebraMap HH Ω (u (yr r) j))) ∧
      (∀ r, D' (i r) (u (yr r) (b r)) ≠ 0) ∧
      ∀ r, presentsGeometricComponent k (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r) := by
  classical
  let s := geometricComponentSetoid k (fun y j => algebraMap HH Ω (u y j))
  let Q := Quotient s
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let yr : Fin (Fintype.card Q) → Y := fun r => (e.symm r).out
  have hyr : ∀ y, ∃! r, sameVanishingIdeal k (fun j => algebraMap HH Ω (u y j))
      (fun j => algebraMap HH Ω (u (yr r) j)) := by
    intro y
    refine ⟨e (Quotient.mk s y), ?_, ?_⟩
    · have h1 : s (yr (e (Quotient.mk s y))) y := by
        show s (e.symm (e (Quotient.mk s y))).out y
        rw [Equiv.symm_apply_apply]
        exact Quotient.mk_out (s := s) y
      exact s.symm h1
    · intro r hr
      have h2 : Quotient.mk s y = Quotient.mk s (yr r) := Quotient.sound hr
      have h3 : Quotient.mk s (yr r) = e.symm r := Quotient.out_eq _
      rw [h2, h3, Equiv.apply_symm_apply]
  choose b i G hF hA hR hFD hST ι hh using fun r =>
    geometricComponentExists_thm K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk (yr r)
  exact ⟨Fintype.card Q, yr, b, i, G, hF, hA, hR, hFD, hST, ι, hyr, fun r => (hh r).1,
    fun r => (hh r).2⟩

theorem componentPresentationsExist_check : componentPresentationsExist = type_of% @componentPresentationsExist_thm := rfl

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
