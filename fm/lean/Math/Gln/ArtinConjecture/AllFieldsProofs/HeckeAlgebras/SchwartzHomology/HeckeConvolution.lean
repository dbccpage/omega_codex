import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationLemmaStatements
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.SchwartzImageLemmas
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.PlacesAbovePrime
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Pointwise TensorProduct Topology
open NumberField
noncomputable section
namespace ArtinAllFieldsLemmas.HeckeInducedModuleConv
open ArtinAllFieldsProofs.P3_11

section gen
variable {G : Type} [Group G] {O : Type} [CommRing O] {W : Type} [AddCommGroup W] [Module O W]

theorem transl_sum (x : MonoidAlgebra O G) (f : G → W) (g : G) :
    ArithmeticGroupCohomology.transl W x f g = ∑ h ∈ x.coeff.support, x.coeff h • f (g * h) := by
  rw [ArithmeticGroupCohomology.transl, MonoidAlgebra.lift_apply]
  simp [Finsupp.sum, Finset.sum_apply, LinearMap.funLeft_apply]

theorem transl_inv (K : Subgroup G) {x : MonoidAlgebra O G} (hx : x ∈ (ArithmeticGroupCohomology.Level.triv O K).hecke) {f : G → W}
    (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) : ∀ k ∈ K, ∀ g, ArithmeticGroupCohomology.transl W x f (g * k) = ArithmeticGroupCohomology.transl W x f g := by
  intro k hk g
  have hy : MonoidAlgebra.single k (1 : O) - MonoidAlgebra.single 1 1 ∈ (ArithmeticGroupCohomology.Level.triv O K).ideal :=
    Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
  have kill : ∀ y ∈ (ArithmeticGroupCohomology.Level.triv O K).ideal, ArithmeticGroupCohomology.transl W y f = 0 := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => ArithmeticGroupCohomology.transl W y f = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩
      funext g
      show ArithmeticGroupCohomology.transl W (MonoidAlgebra.single (j : G) (1 : O) - MonoidAlgebra.single 1 1) f g = 0
      simp [ArithmeticGroupCohomology.transl_single, hf (j : G) j.2]
    · simp
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro z a _ ha
      rw [smul_eq_mul, map_mul, Module.End.mul_apply, ha, map_zero]
  have h := congrFun (kill _ (hx _ hy)) g
  rw [map_mul, Module.End.mul_apply, map_sub] at h
  simpa [ArithmeticGroupCohomology.transl_single, sub_eq_zero] using h

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem transl_cpt (x : MonoidAlgebra O G) {f : G → W} (hf : HasCompactSupport f) :
    HasCompactSupport (ArithmeticGroupCohomology.transl W x f) := by
  classical
  have e : ArithmeticGroupCohomology.transl W x f = fun g => ∑ h ∈ x.coeff.support, x.coeff h • f (g * h) := funext (transl_sum x f)
  rw [e]
  induction x.coeff.support using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hf.comp_homeomorph (Homeomorph.mulRight a)).mono
      (Function.support_const_smul_subset (x.coeff a) (f ∘ Homeomorph.mulRight a))).add ih

variable {V M : Type} [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M]

theorem e_comm {N J : Subgroup G} (hN : IsClosed (N : Set G)) (hJ : IsOpen (J : Set G)) (σ : Representation O J V)
    (t : G) (l : ℕ) (ell : V →ₗ[O] O) (x : MonoidAlgebra O G)
    (hc : ∀ h ∈ x.coeff.support, Commute t h ∧ ∀ n ∈ N, n * h = h * n)
    {F : G → V ⊗[O] M} (hF : F ∈ SchwartzLifting.A M J σ) :
    SchwartzLifting.e N J t l ell (ArithmeticGroupCohomology.transl (V ⊗[O] M) x F) = ArithmeticGroupCohomology.transl M x (SchwartzLifting.e N J t l ell F) := by
  funext g
  rw [transl_sum]
  simp only [SchwartzLifting.e, transl_sum, map_sum, map_smul]
  have fin := fun y : G => ArtinAllFieldsLemmas.ProjectionSchwartzTorsion.finite_terms (ell := ell) (σ := σ) hN hJ hF y
  have fin' : ∀ h ∈ x.coeff.support, (Function.support fun c : N ⧸ J.subgroupOf N =>
      x.coeff h • SchwartzLifting.ellTensorId ell (F (g * t ^ l * ((Quotient.out c : N) : G) * h))).Finite := by
    intro h hh
    refine ((fin (g * h * t ^ l)).subset (Function.support_const_smul_subset (x.coeff h) _)).subset fun c hc' => ?_
    simp only [Function.mem_support, ne_eq, Pi.smul_apply] at hc' ⊢
    rwa [mul_assoc _ _ h, (hc h hh).2 _ (Quotient.out c).2, ← mul_assoc, mul_assoc g,
      ((hc h hh).1.pow_left l).eq, ← mul_assoc g] at hc'
  rw [finsum_sum_comm _ _ fin']
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [smul_finsum' _ (fin (g * h * t ^ l))]
  refine finsum_congr fun c => ?_
  rw [mul_assoc _ _ h, (hc h hh).2 _ (Quotient.out c).2, ← mul_assoc, mul_assoc g,
    ((hc h hh).1.pow_left l).eq, ← mul_assoc g]

end gen

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem act_fix {J : Subgroup (ArithmeticGroupCohomology.GLa E N)} {O V M : Type} [CommRing O] [AddCommGroup V] [Module O V] [AddCommGroup M]
    [Module O M] (σ : Representation O J V) (j : J) (h : σ j = 1) (y : V ⊗[O] M) : SchwartzLifting.tensorCoeffAction J σ j y = y := by
  simp [SchwartzLifting.tensorCoeffAction, h, Module.End.one_eq_id]

theorem main (p b : ℕ) (hp : p ≠ 0) (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w)))
    (J Jt : Subgroup (ArithmeticGroupCohomology.GLa E N)) (hJ : ∀ g, g ∈ J ↔ GLIwahoriLevelData.IsInCongruenceLevel p b Kt g) (hJt : ∀ g, g ∈ Jt ↔ IntegralWeightHeckeData.IsInTameLevel p Kt g)
    {O V M : Type} [CommRing O] [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M] (σ : Representation O J V)
    (hσ : ∀ j : J, (j : ArithmeticGroupCohomology.GLa E N) ∈ Jt → σ j = 1) (x : MonoidAlgebra O (ArithmeticGroupCohomology.GLa E N))
    (hx : ∀ h ∈ x.coeff.support, ∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w h = 1)
    (hxH : x ∈ (ArithmeticGroupCohomology.Level.triv O Jt).hecke) {F : ArithmeticGroupCohomology.GLa E N → V ⊗[O] M} (hF : F ∈ SchwartzLifting.A M J σ) :
    ArithmeticGroupCohomology.transl (V ⊗[O] M) x F ∈ SchwartzLifting.A M J σ := by
  have hle : Jt ≤ J := fun g hg => (hJ g).2 fun w => ⟨fun hw i k => ⟨0, zero_mem _, by
    rw [((hJt g).1 hg w).1 hw]; simp [Matrix.one_apply]⟩, ((hJt g).1 hg w).2⟩
  have inv : ∀ k ∈ Jt, ∀ g, ArithmeticGroupCohomology.transl (V ⊗[O] M) x F (g * k) = ArithmeticGroupCohomology.transl (V ⊗[O] M) x F g :=
    transl_inv Jt hxH fun k hk g => (hF.2 g ⟨k, hle hk⟩).trans (act_fix σ _ (hσ _ (inv_mem hk)) _)
  refine ⟨transl_cpt x hF.1, fun g j => ?_⟩
  obtain ⟨a, ha, ha'⟩ := exists_split p hp (j : ArithmeticGroupCohomology.GLa E N)
  have hj := (hJ j).1 j.2
  have haJ : a ∈ J := (hJ a).2 fun w => ⟨fun hw => by rw [ha w hw]; exact (hj w).1 hw,
    fun hw => by rw [ha' w hw]; exact one_mem _⟩
  have hk : a⁻¹ * (j : ArithmeticGroupCohomology.GLa E N) ∈ Jt := (hJt _).2 fun w => ⟨fun hw => by simp [ha w hw],
    fun hw => by simpa [ha' w hw] using (hj w).2 hw⟩
  have hσj : σ j⁻¹ = σ (⟨a, haJ⟩ : J)⁻¹ := by
    have e : j⁻¹ = (⟨a⁻¹ * (j : ArithmeticGroupCohomology.GLa E N), hle hk⟩ : J)⁻¹ * (⟨a, haJ⟩ : J)⁻¹ :=
      Subtype.ext (by simp)
    rw [e, map_mul, hσ _ (inv_mem hk), one_mul]
  have hact : ∀ y : V ⊗[O] M, SchwartzLifting.tensorCoeffAction J σ j⁻¹ y = SchwartzLifting.tensorCoeffAction J σ (⟨a, haJ⟩ : J)⁻¹ y := fun y => by
    simp [SchwartzLifting.tensorCoeffAction, hσj]
  have e : g * (j : ArithmeticGroupCohomology.GLa E N) = g * a * (a⁻¹ * (j : ArithmeticGroupCohomology.GLa E N)) := by group
  rw [e, inv _ hk, transl_sum, transl_sum, hact, map_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [map_smul, mul_assoc, comm_of p ha' (hx h hh), ← mul_assoc, hF.2 (g * h) ⟨a, haJ⟩]

end ArtinAllFieldsLemmas.HeckeInducedModuleConv

open ArtinAllFieldsLemmas.HeckeInducedModuleConv in
theorem ArtinAllFieldsProofs.P3_11.heckePreservesInducedModule_holds : ArtinAllFieldsProofs.P3_11.HeckePreservesInducedModule := by
  unfold ArtinAllFieldsProofs.P3_11.HeckePreservesInducedModule
  intro E _ N _ p b hp _ Kt hKt Np T₁ J Jt t hNp _ hJ hJt ht O _ V _ _ σ hσ x hx hxH M _ _ F hF
  have hp0 : p ≠ 0 := hp.out.ne_zero
  refine ⟨main p b hp0 Kt J Jt hJ hJt σ hσ x hx hxH hF, fun ell l => ?_⟩
  refine e_comm (isClosed_unipotentAboveP p Np hNp) (J_open p b hp0 Kt hKt J hJ) σ t l ell x (fun h hh => ⟨?_, fun n hn => ?_⟩) hF
  · exact comm_of p (fun w hw => (ht w).2 hw) (hx h hh)
  · exact comm_of p (fun w hw => (((hNp n).1 hn) w).2 hw) (hx h hh)
