import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ModularityOverCMFields.SatakePolynomialIdentity

theorem core {R : Type} [CommRing R] (q : ℕ) (s : ℕ → R) (e f a b u : R) (hu : (q : R) ^ 2 * u = f)
    (s1 : s 1 = f * b + (q : R) ^ 2 * (e * a)) (s2 : s 2 = f ^ 2 + (q : R) * (e * a) * (f * b) + (q : R) ^ 4 * e ^ 2)
    (s3 : s 3 = e * a * f ^ 2 + (q : R) ^ 2 * e ^ 2 * (f * b)) (s4 : s 4 = e ^ 2 * f ^ 2) :
    UnitarySimilitudeShimura.hpoly 4 q (fun i => if i = 0 then 1 else s i) =
      (Polynomial.X ^ 2 - Polynomial.C ((q : R) ^ 2 * e * a) * Polynomial.X +
        Polynomial.C (((q : R) ^ 2 * e) ^ 2 * (q : R))) *
      (Polynomial.X ^ 2 - Polynomial.C ((q : R) ^ 2 * u * b) * Polynomial.X +
        Polynomial.C ((q : R) ^ 5 * u ^ 2)) := by
  subst hu
  simp only [UnitarySimilitudeShimura.hpoly, Finset.sum_range_succ, Finset.sum_range_zero, s1, s2, s3, s4,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  norm_num
  ring

end ModularityOverCMFields.SatakePolynomialIdentity

open MvPolynomial in
theorem ArithmeticGroupCohomology.satAlg : ArithmeticGroupCohomology.SatAlg := by
  intro l _ F _ _ E q N m Λ _ _ U w η' hη hq
  have v0 : Fin.ofNat 3 0 = 0 := rfl
  have v1 : Fin.ofNat 3 1 = 1 := rfl
  have v2 : Fin.ofNat 3 2 = 2 := rfl
  have hw : (η' w (U.ϖ w)).val = ((LocalGlobalTorsion.qw w : ℕ) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) ^ 2 * C (U.eta w (U.ϖ w) : Λ) := by
    rw [hη w (Or.inl rfl)]; simp
  have hc := hη (cP (E := F) w) (Or.inr rfl)
  have hu : ((LocalGlobalTorsion.qw w : ℕ) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) ^ 2 *
      (((η' (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : (MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ)ˣ) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) =
      C (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) := by
    have h1 := (η' (cP (E := F) w) (U.ϖ (cP (E := F) w))).mul_inv
    rw [hc, hq] at h1
    have h2 : C ((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)) : Λ)) *
        C (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) = (1 : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) := by
      rw [← C_mul, Units.mul_inv, C_1]
    simp only [C_mul, C_pow, map_natCast] at h1
    linear_combination (C (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ)) * h1 -
      ((LocalGlobalTorsion.qw w : ℕ) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) ^ 2 *
      (((η' (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : (MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ)ˣ) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) * h2
  rw [ModularityOverCMFields.SatakePolynomialIdentity.core (LocalGlobalTorsion.qw w) (U.sphericalSatakeImage w) (C (U.eta w (U.ϖ w) : Λ))
    (C (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ)) (U.var w) (U.var (cP (E := F) w)) _ hu]
  · simp only [LocalGlobalTorsion.P4, Units.val_pow_eq_pow_val, hw]
  all_goals
    simp only [ArithmeticGroupCohomology.PGLCohomologyData.sphericalSatakeImage, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2]
    simp
    try ring

end
end
section
open MvPolynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SubquotientLocalLevels
theorem ideal_hecke {S G : Type} [CommRing S] [Group G] (L : Level S G) {e} (he : e ∈ L.ideal) : e ∈ L.hecke :=
  fun x hx => L.ideal.mul_mem_left x he
theorem op_poly (hA : ActMk) {S G I : Type} [CommRing S] [Group G] (L : Level S G) (a : L.Act (MvPolynomial I S))
    (o : I → MonoidAlgebra S G) (h : ∀ i, a.op (X i) - o i ∈ L.ideal) (t : MvPolynomial I S) :
    a.op t - polyOp o t ∈ L.ideal := by
  obtain ⟨h1, h2, -, -, -⟩ := hA S G I L
  have hm : ∀ i, o i ∈ L.hecke := fun i => by
    have := L.hecke.sub_mem (a.mem (X i)) (ideal_hecke L (h i))
    simpa using this
  have hc : ∀ i j, o i * o j - o j * o i ∈ L.ideal := fun i j => by
    have e : ∀ i j, a.op (X i) * a.op (X j) - o i * o j ∈ L.ideal := fun i j => by
      have : a.op (X i) * a.op (X j) - o i * o j =
          (a.op (X i) - o i) * a.op (X j) + o i * (a.op (X j) - o j) := by noncomm_ring
      rw [this]
      exact L.ideal.add_mem (a.mem _ _ (h i)) (L.ideal.mul_mem_left _ (h j))
    have e1 := a.mul (X i) (X j)
    have e2 := a.mul (X j) (X i)
    rw [mul_comm (X j : MvPolynomial I S)] at e2
    have : o i * o j - o j * o i = (a.op (X j) * a.op (X i) - o j * o i) - (a.op (X i) * a.op (X j) - o i * o j) +
        ((a.op (X i * X j) - a.op (X j) * a.op (X i)) - (a.op (X i * X j) - a.op (X i) * a.op (X j))) := by
      noncomm_ring
    rw [this]
    exact L.ideal.add_mem (L.ideal.sub_mem (e j i) (e i j)) (L.ideal.sub_mem e2 e1)
  obtain ⟨b, hb, hb'⟩ := h1 o hm hc
  have := h2 a b (fun i => by rw [hb']; exact h i) t
  rwa [hb] at this
theorem tw_all {S Λ T' G G' I : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [CommRing T'] [Algebra Λ T'] [Group G] [Group G']
    {L : Level S G} {L' : Level Λ G'} (a : L.Act (MvPolynomial I S)) (a' : L'.Act T') (tw : (G' → Λ) → G → Λ)
    (σ : MvPolynomial I S →+* T') (hmem : ∀ f ∈ L'.sub Λ, tw f ∈ L.sub Λ) (hadd : ∀ f g, tw (f + g) = tw f + tw g)
    (hsm : ∀ (c : Λ) f, tw (c • f) = c • tw f) (hC : ∀ s, σ (C s) = algebraMap Λ T' (algebraMap S Λ s))
    (hX : ∀ x, ∀ f ∈ L'.sub Λ, transl Λ (a.op (X x)) (tw f) = tw (transl Λ (a'.op (σ (X x))) f)) (t : MvPolynomial I S) :
    ∀ f ∈ L'.sub Λ, transl Λ (a.op t) (tw f) = tw (transl Λ (a'.op (σ t)) f) := by
  have hmul : ∀ p q : MvPolynomial I S, (∀ f ∈ L'.sub Λ, transl Λ (a.op p) (tw f) = tw (transl Λ (a'.op (σ p)) f)) →
      (∀ f ∈ L'.sub Λ, transl Λ (a.op q) (tw f) = tw (transl Λ (a'.op (σ q)) f)) →
      ∀ f ∈ L'.sub Λ, transl Λ (a.op (p * q)) (tw f) = tw (transl Λ (a'.op (σ (p * q))) f) := by
    intro p q hp hq f hf
    rw [Level.Act.congr Λ (a.mul p q) (hmem f hf), map_mul σ, Level.Act.congr Λ (a'.mul _ _) hf, map_mul, map_mul,
      Module.End.mul_apply, Module.End.mul_apply, hq f hf, hp _ (L'.transl_mem (a'.mem _) hf)]
  induction t using MvPolynomial.induction_on with
  | C s =>
    intro f hf
    have h1 : a.op (C s) - algebraMap S _ s ∈ L.ideal := a.alg s
    rw [Level.Act.congr Λ h1 (hmem f hf), hC, Level.Act.congr Λ (a'.alg _) hf, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, hsm]
    funext g
    simp [Algebra.smul_def]
  | add p q hp hq =>
    intro f hf
    rw [Level.Act.congr Λ (a.add p q) (hmem f hf), map_add σ, Level.Act.congr Λ (a'.add _ _) hf, map_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply, hp f hf, hq f hf, hadd]
  | mul_X p i hp => exact hmul p (X i) hp (hX i)
theorem isTorsionSubquotient_of_section {T M A B : Type} [CommRing T] [AddCommGroup M] [Module T M] [AddCommGroup A] [Module T A] [AddCommGroup B]
    [Module T B] (r : T) (g : M →ₗ[T] A) (hg : Function.Injective g) (f : B →ₗ[T] A) (s : A →+ B) (hs : ∀ y, f (s y) = y)
    (c k : ℕ) (hk : r ^ c = (k : T)) (hr : ∀ y : M, r ^ c • y = 0) : IsTorsionSubquotient T r M B := by
  let P : Submodule T B := (LinearMap.range g).comap f ⊓ LinearMap.ker (LinearMap.lsmul T B (r ^ c))
  let e := LinearEquiv.ofInjective g hg
  refine ⟨P, e.symm.toLinearMap ∘ₗ ((f.comp P.subtype).codRestrict (LinearMap.range g) fun x => x.2.1), c, ?_,
    fun x hx => hx.2⟩
  intro y
  have h0 : (r ^ c) • s (g y) = 0 := by
    rw [hk, Nat.cast_smul_eq_nsmul, ← map_nsmul s, ← map_nsmul g, ← Nat.cast_smul_eq_nsmul T, ← hk, hr]
    simp
  have mem : s (g y) ∈ P := ⟨⟨y, (hs _).symm⟩, h0⟩
  refine ⟨⟨_, mem⟩, ?_⟩
  apply e.injective
  show e (e.symm _) = e y
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext (hs (g y))
end SubquotientLocalLevels
end ArithmeticGroupCohomology
end
end
