import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CuspidalPoints
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.CoefficientStability
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.Dimension
set_option autoImplicit false
set_option linter.unusedSectionVars false
open CategoryTheory NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductLevelGenEigenspace
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B}

theorem exists_sig (W0 : BasicWeightData D) : ∃ (m : ℕ) (σ : Representation ℂ (GL (Fin D.N) D.K) (Fin m → ℂ)),
    ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ := by
  obtain ⟨W, hW⟩ : ∃ W : LowestWeightDataChoice D (basic D), W = WFb W0 := ⟨_, rfl⟩
  haveI : Finite (Fac D) := ArtinGaloisProofs.LatticeIntegralStability.finite_Fac
  haveI := Fintype.ofFinite (Fac D)
  let ρ : GL (Fin D.N) D.K →* Module.End (Ql B.p) (WeylModuleTensorSpan W) :=
    { toFun := fun γ => (weylModuleRationalRepresentation D W γ).restrict (ArtinGalois.Fam.vSStab_holds B D (basic D) W γ)
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp [LinearMap.restrict_apply])
      map_mul' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp [LinearMap.restrict_apply]) }
  haveI : Module.Finite (Ql B.p) (AmbientWeightTensorSpace W) := by
    subst hW
    exact Module.Finite.of_basis (ArtinGaloisProofs.CoefficientLatticeFiniteness.bV W0)
  haveI : Module.Free (Ql B.p) (WeylModuleTensorSpan W) := Module.Free.of_divisionRing (K := Ql B.p) (V := WeylModuleTensorSpan W)
  haveI : Module.Finite (Ql B.p) (WeylModuleTensorSpan W) := FiniteDimensional.finiteDimensional_submodule (WeylModuleTensorSpan W)
  let b := Module.finBasis (Ql B.p) (WeylModuleTensorSpan W)
  let ea : (Fin (Module.finrank (Ql B.p) (WeylModuleTensorSpan W)) → ℂ) ≃+ WeylModuleTensorSpan W :=
    (AddEquiv.piCongrRight fun _ => B.iC.symm.toAddEquiv).trans b.equivFun.symm.toAddEquiv
  have hea : ∀ (z : ℂ) v, ea (z • v) = B.iC.symm z • ea v := by
    intro z v
    show b.equivFun.symm (fun a => B.iC.symm ((z • v) a)) = B.iC.symm z • b.equivFun.symm (fun a => B.iC.symm (v a))
    rw [← map_smul]
    congr 1
    funext a
    simp
  let τ : GL (Fin D.N) D.K → ((Fin (Module.finrank (Ql B.p) (WeylModuleTensorSpan W)) → ℂ) →ₗ[ℂ]
      (Fin (Module.finrank (Ql B.p) (WeylModuleTensorSpan W)) → ℂ)) := fun γ =>
    { toFun := fun v => ea.symm (ρ γ (ea v))
      map_add' := fun u v => by rw [map_add, map_add, map_add]
      map_smul' := fun z v => by
        apply ea.injective
        rw [RingHom.id_apply, ea.apply_symm_apply, hea, hea, ea.apply_symm_apply, map_smul] }
  refine ⟨_, { toFun := τ, map_one' := ?_, map_mul' := ?_ }, W, ea, fun z v => ?_, fun γ v => ?_⟩
  · refine LinearMap.ext fun v => ?_
    show ea.symm (ρ 1 (ea v)) = v
    rw [map_one, Module.End.one_apply, ea.symm_apply_apply]
  · intro a c
    refine LinearMap.ext fun v => ?_
    show ea.symm (ρ (a * c) (ea v)) = ea.symm (ρ a (ea (ea.symm (ρ c (ea v)))))
    rw [ea.apply_symm_apply, map_mul, Module.End.mul_apply]
  · rw [hea]; rfl
  · show ((ea (ea.symm (ρ γ (ea v))) : WeylModuleTensorSpan W) : AmbientWeightTensorSpace W) = _
    rw [ea.apply_symm_apply]
    rfl

theorem multiset_esymm (N : ℕ) (s : ℕ → ℂ) :
    ∃ A : Multiset ℂ, A.card = N ∧ ∀ k, 0 < k → k ≤ N → A.esymm k = s k := by
  let Q : Polynomial ℂ := ∑ i ∈ Finset.range N, Polynomial.C ((-1) ^ (N - i) * s (N - i)) * Polynomial.X ^ i
  have hQ : Q.degree < N := Polynomial.degree_sum_fin_lt (fun i : Fin N => (-1) ^ (N - i.val) * s (N - i.val)) |>
    (fun h => by simpa [Q, Finset.sum_range] using h)
  let P : Polynomial ℂ := Polynomial.X ^ N + Q
  have hm : P.Monic := Polynomial.monic_X_pow_add hQ
  have hd : P.natDegree = N := by
    apply Polynomial.natDegree_eq_of_degree_eq_some
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.degree_X_pow]
  have hr : Multiset.card P.roots = P.natDegree :=
    Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits P)
  refine ⟨P.roots, hr.trans hd, fun k hk hkN => ?_⟩
  have h := Polynomial.coeff_eq_esymm_roots_of_card hr (k := N - k) (by omega)
  rw [hd, hm.leadingCoeff, one_mul, Nat.sub_sub_self hkN] at h
  have hc : P.coeff (N - k) = (-1) ^ k * s k := by
    simp only [P, Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    rw [if_neg (by omega), if_pos (by omega), zero_add, Nat.sub_sub_self hkN]
  rw [hc] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h).symm

variable {c : Coef B} {H : Type}

theorem exists_generalised_eigenclass_of_occurs {C : Cx D c H} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {i : ℕ} (h : C.OccursInDegree i (f.comp (prT D c n))) :
    ∃ x ∈ ArtinGalois.Fam.baseChangeCycles C n (chS f) i, x ∉ ArtinGalois.Fam.baseChangedBoundaries C n (chS f) i ∧ ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N),
      ∃ k, ArtinGaloisProofs.cmpin.ShiftedHeckePowMatrix C f i (T D c n w (j.val + 1)) k *ᵥ x ∈ ArtinGalois.Fam.baseChangedBoundaries C n (chS f) i := by
  have e : prT D c n = evN n := rfl
  rw [e] at h
  obtain ⟨x, hx, hxb⟩ := h
  rw [ArtinGaloisProofs.cmpin.By_iff] at hxb
  rw [ArtinGaloisProofs.cmpin.mem_eigencyclesAtPoint_iff_reindex, ArtinGaloisProofs.cmpin.mem_generalisedCycles_iff_generators] at hx
  have eb : ∀ j, ArtinGalois.Fam.baseChangedBoundaries C n (chS f) j = ArtinGaloisProofs.cmpin.baseChangedBoundaries C n (chS f) j := by
    intro j; cases j <;> rfl
  rw [eb]
  exact ⟨_, hx.1, hxb, hx.2⟩

theorem pow_intertwine {L V W : Type} [Field L] [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (g : V →ₗ[L] W) (Z : Submodule L V) (M : Module.End L V) (T : Module.End L W) (a : L)
    (hZ : ∀ x ∈ Z, M x ∈ Z) (hg : ∀ x ∈ Z, g (M x) = T (g x)) (k : ℕ) {x : V} (hx : x ∈ Z) :
    ((M - a • 1) ^ k) x ∈ Z ∧ g (((M - a • 1) ^ k) x) = ((T - a • 1) ^ k) (g x) := by
  induction k with
  | zero => simp [hx]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact ⟨Z.sub_mem (hZ _ h1) (Z.smul_mem _ h1), by rw [map_sub, map_smul, hg _ h1, h2]⟩

end ArtinGaloisProofs.ProductLevelGenEigenspace
