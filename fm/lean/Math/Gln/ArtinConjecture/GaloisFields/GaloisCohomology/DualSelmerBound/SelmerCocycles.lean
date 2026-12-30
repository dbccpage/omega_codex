import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualSelmerBound.UnramifiedCocycles
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Sel
noncomputable section
namespace ArtinGaloisProofs.DualModuleBound
open ArtinGaloisProofs.AdjointCocycleLevel (adjointAction_eq_self_of_trivial twistedHom_apply_one gal_mem)

variable {p : ℕ} [Fact p.Prime]

def BoundedDualSelmerCocycles (S : NewtonLiftingData p) (r₀ : Rep p (OE S.E)) {ι : Type} (φ : ι → G) (c m : ℕ) : Set (G → TorsionMatrixDual S.E m) :=
  {y | Z1d p m (Gal S.F) (fun g => am S.E S.δ r₀ m g) y ∧ C1S S.F (fun P => (p : Zb) ∈ P) y ∧
    cut (Gal S.F) y = y ∧ ∀ i e, IsProj (push (Ideal.Quotient.mk _) r₀ (φ i)) e →
      ∀ x : IntegersModPrimePow₃ S.E m, y (φ i) (((p : IntegersModPrimePow₃ S.E m) ^ c * x) • e) = 0}

theorem y_one (S : NewtonLiftingData p) (r₀ : Rep p (OE S.E)) (hl0 : IsLift S.δ S.s S.F r₀) {m : ℕ} {y : G → TorsionMatrixDual S.E m}
    (hy : Z1d p m (Gal S.F) (fun g => am S.E S.δ r₀ m g) y) : ∀ x, y 1 x = 0 := by
  have hl' := ArtinGaloisProofs.LiftingIterationStep.push_isLift (Ideal.Quotient.mk (Ideal.span {(p : OE S.E) ^ m}))
    Ideal.Quotient.mk_surjective hl0
  intro x
  have := hy 1 (Gal S.F).one_mem 1 (Gal S.F).one_mem x
  simp only [mul_one, inv_one, ArtinGaloisProofs.FiniteOrderAnnihilation.one_of_fix (Subgroup.one_mem _), one_mul] at this
  rw [show am S.E S.δ r₀ m 1 x = x from adjointAction_eq_self_of_trivial (twistedHom_apply_one hl'.hom) rfl x] at this
  simpa using this

theorem out_zero (S : NewtonLiftingData p) {m : ℕ} {y : G → TorsionMatrixDual S.E m} (h : cut (Gal S.F) y = y) (g : G) (hg : g ∉ Gal S.F) :
    y g = 0 := by
  rw [← h]; simp [cut, hg]

theorem smooth_and_eq_zero_on_inertia (S : NewtonLiftingData p) (r₀ : Rep p (OE S.E)) (hl0 : IsLift S.δ S.s S.F r₀) {m : ℕ} {y : G → TorsionMatrixDual S.E m}
    (hy : Z1d p m (Gal S.F) (fun g => am S.E S.δ r₀ m g) y) (hc : C1S S.F (fun P => (p : Zb) ∈ P) y) :
    IsLocallyConstantOnSubgroup (Gal S.F) y ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ u ∈ Ine P ⊓ Gal S.F, y u = 0 := by
  obtain ⟨N, hN, hf⟩ := hc
  refine ⟨⟨N, hN.1, hf⟩, fun P hP hp u hu => ?_⟩
  have := hf 1 (Gal S.F).one_mem u ⟨hu.2, hN.2.2 P hP hp hu⟩
  rw [one_mul] at this
  ext x
  rw [this, y_one S r₀ hl0 hy]
  rfl

theorem y_sub_T (S : NewtonLiftingData p) (r₀ : Rep p (OE S.E)) (hl0 : IsLift S.δ S.s S.F r₀) {ι : Type} (φ : ι → G)
    (c m : ℕ) : BoundedDualSelmerCocycles S r₀ φ c m ⊆ UnramifiedDualCocycles S.E S.δ r₀ S.F m := by
  rintro y ⟨hz1, hc, hcut, -⟩
  obtain ⟨hs, hi⟩ := smooth_and_eq_zero_on_inertia S r₀ hl0 hz1 hc
  exact ⟨hz1, hs, hi, out_zero S hcut⟩

theorem T_fin (S : NewtonLiftingData p) (r₀ : Rep p (OE S.E)) (hl0 : IsLift S.δ S.s S.F r₀) (m : ℕ) :
    (UnramifiedDualCocycles S.E S.δ r₀ S.F m).Finite := by
  haveI : Finite (IntegersModPrimePow₃ S.E m) := ArtinGaloisProofs.LiftingIterationStep.finite_integers_quotient_prime_pow S m
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have hz : ∀ a b : ZMod (p ^ 0), a = b := by rw [pow_zero]; exact fun a b => Subsingleton.elim a b
    haveI : Subsingleton (TorsionMatrixDual S.E 0) := ⟨fun f f' => AddMonoidHom.ext fun x => hz _ _⟩
    exact Set.toFinite _
  · exact finite_Tset S.E S.fd r₀ S.mod.ok hl0 h

end ArtinGaloisProofs.DualModuleBound
