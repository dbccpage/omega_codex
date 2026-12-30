import Gln.AbelianVarieties.UniformBounds.VarietiesToLatticesComplements
import Gln.AbelianVarieties.UniformBounds.Torsion.PairingMatrices

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.InvariantFormPairing
open Matrix ThetaBound CategoryTheory AlgebraicGeometry

theorem frame {K : AbelianVarietyPoints.Fld} {A : AbelianVarietyPoints.AbVar K} {e : AbelianVarietyPoints.Qb →+* ℂ} (F : PeriodFrame A e (AbelianVarietyPoints.dim A))
    {U : A.X.left.Opens} {t : Fin (AbelianVarietyPoints.dim A) → Γ(A.X.left, U)}
    {u : (Fin (AbelianVarietyPoints.dim A) → ℂ) →+ AbelianVarietyPoints.AdditivePoints₂ A (e.comp (algebraMap K _))} (x : AbelianVarietyPoints.IsExp t u) :
    ∃ P, IsBasis u.ker P F.complex ∧ ∀ z, u (P *ᵥ z) = F.exp (F.period *ᵥ z) := by
  have a : ThetaGeometricPoints.IsExp (X := ThetaUniformization.UniformizationLemmas.cv A) t u := ⟨x.1, x.2, x.3, x.4⟩
  have b : ThetaGeometricPoints.IsExp (X := ThetaUniformization.UniformizationLemmas.cv A) F.parameter F.exp := ⟨F.isExp.1, F.isExp.2, F.isExp.3, F.isExp.4⟩
  obtain ⟨T, h⟩ := exists_matrix_of_isExp (A := ThetaUniformization.UniformizationLemmas.cv A) (e := e) a b
  obtain ⟨T', h'⟩ := exists_matrix_of_isExp (A := ThetaUniformization.UniformizationLemmas.cv A) (e := e) b a
  exact ⟨_, bas u F.exp h h' ⟨F.isPeriod.2, F.kernel, F.isPeriod.1⟩, fun z =>
    (congrArg u (mulVec_mulVec _ _ _).symm).trans (h' _).symm⟩

theorem law {K : AbelianVarietyPoints.Fld} {A : AbelianVarietyPoints.AbVar K} {e : AbelianVarietyPoints.Qb →+* ℂ} {g : ℕ} (F : PeriodFrame A e g)
    (s : AbelianVarietyPoints.Gal K) (τ : ℂ →+* ℂ) (h : ∀ x, e (s.1 x) = τ (e x)) (n : ℕ+) (m q : Rank g → ℤ)
    (k : (F.exp (F.period *ᵥ fun i => q i / (n : ℕ))).mor =
      AbelianVarietyPoints.specMap τ ≫ (F.exp (F.period *ᵥ fun i => m i / (n : ℕ))).mor) :
    (F.law s).map (· n) *ᵥ (fun i => (m i : ZMod n)) = fun i => (q i : ZMod n) := by
  have c : ∀ m : Rank g → ℤ, F.exp (F.period *ᵥ fun i => m i / (n : ℕ)) =
      AbelianVarietyPoints.AdditivePoints₂.map A e rfl (F.torsion fun i => m i / n) := fun m => by
    rw [F.map_torsion]
    congr 2
    funext i
    simp
  have inj : Function.Injective (AbelianVarietyPoints.AdditivePoints₂.map A (i := algebraMap K AbelianVarietyPoints.Qb) e rfl) :=
    ThetaGeometricPoints.ptMap_injective (ThetaUniformization.UniformizationLemmas.cv A) e rfl
  refine (F.smul_torsion s n m q).1 (inj (AbelianVarietyPoints.AdditivePoints₂.ext ?_))
  rw [c, c] at k
  refine Eq.trans ?_ k.symm
  generalize F.torsion _ = P
  have o : e.comp (s.1 : AbelianVarietyPoints.Qb →+* AbelianVarietyPoints.Qb) = τ.comp e := RingHom.ext h
  show AbelianVarietyPoints.specMap e ≫ AbelianVarietyPoints.specMap (s.1 : AbelianVarietyPoints.Qb →+* AbelianVarietyPoints.Qb) ≫ P.mor =
    AbelianVarietyPoints.specMap τ ≫ AbelianVarietyPoints.specMap e ≫ P.mor
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, o]

end AbelianUniformBounds.P.InvariantFormPairing

open AbelianUniformBounds.P.InvariantFormPairing Matrix in
theorem AbelianUniformBounds.P.invariantPairingEquivariance_holds (res : AbelianUniformBounds.GaloisRestrictionExistence) : AbelianUniformBounds.InvariantPairingEquivariance := by
  rintro K _ A _ e g Φ χ E u ⟨F, hj, hl, -⟩ cyc inv ⟨U, t, h1, h2, h3, h4⟩
  have d := F.dim_eq
  subst d
  obtain ⟨P, b, p⟩ := frame F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
  refine ⟨P, by rw [hj]; exact b, fun τ fix n n0 m q k => ?_⟩
  obtain ⟨r, hr⟩ := res K e (K.map e.toRatAlgHom) fun x => ⟨x, x.2, rfl⟩
  have mem : τ ∈ AbelianUniformBounds.FixingAutomorphisms (K.map e.toRatAlgHom) := (mem_fixingSubgroup_iff _).2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact fix ⟨x, hx⟩)
  lift n to ℕ+ using Nat.pos_of_ne_zero n0
  refine root e (r ⟨τ, mem⟩) τ (hr ⟨τ, mem⟩) n _ (cyc _ n) (pair (inv.2.2 (r ⟨τ, mem⟩)) n fun l => ?_)
  have := law F (AbelianUniformBounds.gal (r ⟨τ, mem⟩)) τ (hr ⟨τ, mem⟩) n (m l) (q l) (by
    rw [← p, ← p]
    exact k l)
  rw [← hl] at this
  exact this
