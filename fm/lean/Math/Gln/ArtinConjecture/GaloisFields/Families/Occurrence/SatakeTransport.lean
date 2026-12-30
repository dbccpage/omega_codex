import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.Occurrence
import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.RankEquality
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.ParameterUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.Counting.OperatorsCount
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.CoefficientStability
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.Main
import Gln.ArtinConjecture.GaloisFields.Families.Occurrence.CentralEigenvalues
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductLevelOccurrence
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

theorem exists_multiset (N : ℕ) (e : ℕ → ℂ) (h0 : e 0 = 1) :
    ∃ A : Multiset ℂ, A.card = N ∧ ∀ j ≤ N, A.esymm j = e j := by
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range N, Polynomial.C ((-1) ^ (N - j) * e (N - j)) * Polynomial.X ^ j
  let P : Polynomial ℂ := Polynomial.X ^ N + Q
  have hQ : Q.degree < N := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (by simp)).2 fun j hj => ?_)
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast Finset.mem_range.1 hj)
  have hm : P.Monic := Polynomial.monic_X_pow_add hQ
  have hd : P.natDegree = N := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.degree_X_pow]
  have hc : Multiset.card P.roots = P.natDegree :=
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  refine ⟨P.roots, hc.trans hd, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [Multiset.esymm, h0]
  have hk := Polynomial.coeff_eq_esymm_roots_of_card hc (show N - j ≤ P.natDegree by omega)
  rw [hm.leadingCoeff, hd, one_mul, show N - (N - j) = j by omega] at hk
  have hc' : P.coeff (N - j) = (-1) ^ j * e j := by
    show (Polynomial.X ^ N + Q).coeff (N - j) = _
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add]
    show (∑ i ∈ Finset.range N, _ : Polynomial ℂ).coeff (N - j) = _
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega)), show N - (N - j) = j by omega]
  rw [hc'] at hk
  exact (mul_left_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℂ) ≠ 0)) hk).symm

theorem esymm_card (A : Multiset ℂ) : A.esymm A.card = A.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

variable {B : Base} {D : Datum B}

theorem existsUnique_hecke_operator_central {U' : Subgroup (FiniteAdelicGL₁₁ D)} {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) {t : FiniteAdelicGL₁₁ D} (hc : ∀ g, t * g = g * t) :
    ∃ ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ), ArtinGalois.CohomologicalHeckeSystems.IsDoubleCosetHeckeOperator₃ D U' σ t ψ ∧
      ∀ ψ', ArtinGalois.CohomologicalHeckeSystems.IsDoubleCosetHeckeOperator₃ D U' σ t ψ' → ψ' = ψ := by
  let L : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U' →ₗ[ℂ] LevelInvariantFunctions₂ D (R := ℂ) (M := V) U' :=
    { toFun := fun F => ⟨fun g => F.1 (g * t), fun u hu g => by
        show F.1 _ = F.1 _
        rw [mul_assoc, ← hc u, ← mul_assoc]; exact F.2 u hu _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ) :=
    Rep.ofHom (L.intertwiningMap_of_isIntertwiningMap _ _ fun γ F => Subtype.ext (funext fun g => by
      show σ γ (F.1 ((iK D γ)⁻¹ * (g * t))) = σ γ (F.1 ((iK D γ)⁻¹ * g * t))
      rw [mul_assoc]))
  have ho : MulAction.orbit U' (t : FiniteAdelicGL₁₁ D ⧸ U') = {(t : FiniteAdelicGL₁₁ D ⧸ U')} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨v, rfl⟩
    show ((v.1 * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U') = _
    rw [← hc, QuotientGroup.eq]
    simp
  have hev : ∀ (F : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U') (g : FiniteAdelicGL₁₁ D),
      (∑ᶠ h ∈ MulAction.orbit U' (t : FiniteAdelicGL₁₁ D ⧸ U'), (F : FiniteAdelicGL₁₁ D → V) (g * Quotient.out h)) = (F : FiniteAdelicGL₁₁ D → V) (g * t) := by
    intro F g
    rw [ho, finsum_mem_singleton]
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul U' t
    show F.1 (g * Quotient.out (t : FiniteAdelicGL₁₁ D ⧸ U')) = _
    rw [hv, ← mul_assoc]
    exact F.2 _ v.2 _
  refine ⟨ψ, fun F g => (hev F g).symm, fun ψ' h' => ?_⟩
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun F => Subtype.ext (funext fun g => ?_))
  exact (h' F g).trans (hev F g)

theorem hecke_endomorphism_one_eq_one {U' : Subgroup (FiniteAdelicGL₁₁ D)} {V : Type} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)}
    (h : ArtinGalois.CohomologicalHeckeSystems.IsDoubleCosetHeckeOperator₃ D U' σ 1 ψ) (i : ℕ) : ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂ D U' σ ψ i = 1 := by
  obtain ⟨ψ0, h0, hu⟩ := existsUnique_hecke_operator_central (U' := U') σ (t := (1 : FiniteAdelicGL₁₁ D)) fun g => by rw [one_mul, mul_one]
  have h1 : ArtinGalois.CohomologicalHeckeSystems.IsDoubleCosetHeckeOperator₃ D U' σ 1 (𝟙 _) := fun F g => by
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul U' (1 : FiniteAdelicGL₁₁ D)
    have ho : MulAction.orbit U' ((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U') = {((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U')} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
      rintro _ ⟨v, rfl⟩
      show ((v.1 * 1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U') = _
      rw [QuotientGroup.eq]
      simp
    rw [ho, finsum_mem_singleton]
    show F.1 g = F.1 (g * Quotient.out ((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U'))
    rw [hv, one_mul]
    exact (F.2 _ v.2 _).symm
  rw [hu ψ h, ← hu _ h1]
  unfold ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem exists_t (w : RamanujanSelberg.Pl D.K) (ϖ : (w.adicCompletion D.K)ˣ) :
    ∃ t : FiniteAdelicGL₁₁ D, ArtinGalois.CohomologicalHeckeSystems.IsLoc D w D.N ϖ t ∧ ∀ g, t * g = g * t := by
  refine ⟨ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (sc D.N ϖ), fun a b u => ?_, fun g => ArtinGaloisProofs.DoubleCosetLeftReps.adelicGroup_ext_localComponent fun u => ?_⟩
  · by_cases hu : u = w
    · subst hu
      show (atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc u D.N (sc D.N ϖ))).val a b = _
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, sc_val, Matrix.diagonal_apply, dif_pos ⟨rfl, a.isLt⟩]
    · show (atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (sc D.N ϖ))).val a b = _
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu, Units.val_one, Matrix.one_apply, dif_neg fun h => hu h.1]
  · show atW D u (_ * g) = atW D u (g * _)
    rw [map_mul, map_mul]
    by_cases hu : u = w
    · subst hu
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, sc_comm]
    · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu, one_mul, mul_one]

theorem loc_zero {w : RamanujanSelberg.Pl D.K} {ϖ : (w.adicCompletion D.K)ˣ} {t : FiniteAdelicGL₁₁ D} (h : ArtinGalois.CohomologicalHeckeSystems.IsLoc D w 0 ϖ t) : t = 1 := by
  refine ArtinGaloisProofs.DoubleCosetLeftReps.adelicGroup_ext_localComponent fun u => ?_
  show atW D u t = atW D u 1
  rw [map_one]
  refine Units.ext (Matrix.ext fun a b => (h a b u).trans ?_)
  rw [Units.val_one, Matrix.one_apply, dif_neg fun h => Nat.not_lt_zero _ h.2]

theorem pow_transport {H : Type} [AddCommGroup H] [Module (Ql B.p) H] {H' : Type} [AddCommGroup H'] [Module ℂ H']
    (e : H →+ H') (he : ∀ (a : Ql B.p) x, e (a • x) = B.iC a • e x) (T : Module.End (Ql B.p) H)
    (T' : Module.End ℂ H') (hT : ∀ x, T' (e x) = e (T x)) (a : Ql B.p) (k : ℕ) (x : H) :
    ((T' - B.iC a • 1) ^ k) (e x) = e (((T - a • 1) ^ k) x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]
    congr 1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, he, hT]

theorem exists_eigvec {H : Type} [AddCommGroup H] [Module ℂ H] (T : Module.End ℂ H) (a : ℂ) {x : H} (hx : x ≠ 0)
    {k : ℕ} (hk : ((T - a • 1) ^ k) x = 0) : ∃ z, z ≠ 0 ∧ T z = a • z := by
  induction k generalizing x with
  | zero => exact absurd hk hx
  | succ k ih =>
    by_cases h : (T - a • 1 : Module.End ℂ H) x = 0
    · exact ⟨x, hx, sub_eq_zero.1 h⟩
    · exact ih h (by rw [pow_succ, Module.End.mul_apply] at hk; exact hk)

end ArtinGaloisProofs.ProductLevelOccurrence
