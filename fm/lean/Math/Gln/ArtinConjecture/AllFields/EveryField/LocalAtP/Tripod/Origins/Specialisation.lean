import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.TripodOrigins
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function PowerSeries
variable {O σ B R : Type} [CommRing O] [CommRing B] [Algebra O B] [CommRing R]

scoped instance completeNoetherianLocal_powerSeries [IsCNL B] : IsCNL B⟦X⟧ := ({} : IsCNL (MvPowerSeries Unit B))
variable (O B) in
def cC : B →ₐ[O] B⟦X⟧ := ⟨C, fun _ => PowerSeries.algebraMap_apply.symm⟩
variable (O B) in
def c0 : B⟦X⟧ →ₐ[O] B := ⟨constantCoeff, by simp [PowerSeries.algebraMap_apply]⟩
@[simp] theorem cC_apply (x) : cC O B x = C x := rfl
@[simp] theorem c0_apply (x) : c0 O B x = constantCoeff x := rfl
scoped instance local_C : IsLocalHom (C (R := B)) := ⟨fun _ u => by simpa using u.map constantCoeff⟩
instance : IsLocalHom (cC O B) := ⟨local_C.1⟩
instance : IsLocalHom (c0 O B) := ⟨fun _ => isUnit_iff_constantCoeff.2⟩
theorem mem_series [IsLocalRing B] {x : B⟦X⟧} : x ∈ maximalIdeal _ ↔ constantCoeff x ∈ maximalIdeal B := isUnit_iff_constantCoeff.not

theorem ker_cone [IsCNL O] [IsCNL B] (F : Ser O σ →ₐ[O] B⟦X⟧) (f : Ser O σ →ₐ[O] B) (x : σ → Polynomial B) (m : ∀ i k, (x i).coeff k ∈ maximalIdeal B)
    (hF : ∀ i, F (Ser.X O i) = x i) (hf : ∀ i, f (Ser.X O i) = (x i).eval 1) : RingHom.ker F ≤ RingHom.ker f := by
  let Φ (I : Ideal B) (r) := ∃ q : Polynomial B, (∀ k, coeff k (F r - (q : B⟦X⟧)) ∈ I) ∧ f r - q.eval 1 ∈ I
  have add {I r s} : Φ I r → Φ I s → Φ I (r + s) := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by
    simp only [map_add, Polynomial.coe_add, Polynomial.eval_add, add_sub_add_comm]
    exact ⟨fun i => I.add_mem (h.1 i) (k.1 i), I.add_mem h.2 k.2⟩⟩
  have key (N : ℕ) (r) : Φ (maximalIdeal B ^ N) r := by
    induction N generalizing r with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      have sp (s) (h : s ∈ Ideal.span (.range (Ser.X O (σ := σ)))) : ∀ c, Φ (maximalIdeal B ^ (N + 1)) (c * s) := by
        induction h using Submodule.span_induction with
        | zero => exact fun _ => ⟨0, by simp⟩
        | add _ _ _ _ a b => intro c; rw [mul_add]; exact add (a c) (b c)
        | smul _ _ _ a => intro c; rw [smul_eq_mul, ← mul_assoc]; exact a _
        | mem _ h =>
          intro c
          obtain ⟨i, rfl⟩ := h
          obtain ⟨q, a, b⟩ := ih c
          refine ⟨q * x i, fun k => ?_, ?_⟩
          · rw [map_mul, hF, Polynomial.coe_mul, ← sub_mul, coeff_mul, pow_succ]
            exact sum_mem fun _ _ => Ideal.mul_mem_mul (a _) (by rw [Polynomial.coeff_coe]; exact m _ _)
          · rw [map_mul, hf, Polynomial.eval_mul, ← sub_mul, pow_succ, Polynomial.eval_eq_sum_range (p := x i)]
            exact Ideal.mul_mem_mul b (sum_mem fun _ _ => Ideal.mul_mem_right _ _ (m _ _))
      rw [← sub_add_cancel r (algebraMap O _ (Ser.const O r)), ← one_mul (r - _)]
      exact add (sp _ (Ser.sub_const_mem r) 1) ⟨.C (algebraMap O B (Ser.const O r)), by simp [PowerSeries.algebraMap_apply]⟩
  intro r (z : F r = 0)
  refine (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal B).ne_top).le (x := f r) (Ideal.mem_iInf.2 fun N => ?_)
  obtain ⟨q, a, b⟩ := key N r
  rw [Polynomial.eval_eq_sum_range] at b
  exact (Submodule.sub_mem_iff_left _ (sum_mem fun k _ => by simpa [z] using a k)).1 b

theorem reg_line' [IsNoetherianRing R] [IsLocalRing R] [IsRegularLocalRing B] (φ : R →+* B⟦X⟧) {l} (e : φ l = X) (s : Surjective (constantCoeff.comp φ))
    (k : ∀ x, constantCoeff (φ x) = 0 → l ∣ x) : IsRegularLocalRing R := by
  have m : l ∈ maximalIdeal R := fun u => by simpa [e] using u.map (constantCoeff.comp φ)
  have inj : Injective φ := (RingHom.injective_iff_ker_eq_bot φ).2 <|
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _ (IsNoetherian.noetherian _) (fun x (z : φ x = 0) => by
      obtain ⟨y, rfl⟩ := k x (by simp [z])
      exact Ideal.mul_mem_mul m (X_mul_cancel (ψ := 0) (by rw [mul_zero, ← z, map_mul, e]))) (maximalIdeal_le_jacobson _)
  have ker : RingHom.ker (constantCoeff.comp φ) = Ideal.ofList [l] := by
    ext x; rw [Ideal.ofList_singleton, Ideal.mem_span_singleton]
    exact ⟨k x, by rintro ⟨y, rfl⟩; simp [e]⟩
  have := IsRegularLocalRing.of_ringEquiv ((RingHom.quotientKerEquivOfSurjective s).symm.trans (Ideal.quotEquivOfEq ker))
  exact RegularLocalRings.of_quotient (l := [l]) ((RingTheory.Sequence.isWeaklyRegular_singleton_iff R l).2 fun x y h =>
    inj (X_mul_cancel (by simpa only [smul_eq_mul, map_mul, e] using congrArg φ h)))

theorem reg_line [IsLocalRing R] [IsRegularLocalRing B] {I : Ideal R} (_ : IsNoetherianRing (R ⧸ I)) (φ : R →+* B⟦X⟧) (le : ∀ x ∈ I, φ x = 0) {l} (e : φ l = X)
    (s : ∀ y, ∃ x, constantCoeff (φ x) = y) (k : ∀ x, constantCoeff (φ x) = 0 → x ∈ I ⊔ .span {l}) : IsRegularLocalRing (R ⧸ I) := by
  have := (Ideal.Quotient.lift I φ le).domain_nontrivial
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  refine reg_line' (Ideal.Quotient.lift I φ le) (l := Ideal.Quotient.mk I l) e (.of_comp (g := Ideal.Quotient.mk I) s) (Ideal.Quotient.mk_surjective.forall.2 fun x z => ?_)
  simpa [Ideal.map_sup, Ideal.map_span, Ideal.mem_span_singleton, -Ideal.mem_quotient_iff_mem_sup] using Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (k x z)

theorem reg_of_regAt [IsLocalRing R] {I : Ideal R} (h : RegAt I (maximalIdeal R)) : IsRegularLocalRing (R ⧸ I) := by
  obtain ⟨_, _⟩ := h
  have e := IsLocalization.atUnits R (maximalIdeal R).primeCompl (S := Localization.AtPrime (maximalIdeal R)) fun x h => not_not.1 h
  exact .of_ringEquiv (Ideal.quotientEquiv I (I.map (algebraMap R _)) e.toRingEquiv (congrArg (I.map ·) (RingHom.ext fun x => (e.commutes x).symm))).symm

theorem exists_regular [IsCNL O] {I : Ideal (Ser O σ)} (h : RegAt I (maximalIdeal _)) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (f : Ser O σ →ₐ[O] B),
    IsRegularLocalRing B ∧ IsLocalHom f ∧ Surjective f ∧ RingHom.ker f = I :=
  have := reg_of_regAt h
  ⟨_, _, _, Ser.isCompleteNoetherianLocal_series_quotient (Ideal.Quotient.nontrivial_iff.1 inferInstance), Ideal.Quotient.mkₐ O I, this,
    ⟨(IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))).1⟩, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩

end ArtinAllFields.EF.LocalAtP.TripodSolutions.TripodOrigins
