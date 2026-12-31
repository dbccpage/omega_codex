import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ScalarProducts.Adjointness
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGaloisProofs.AutomorphicInductionCharacters

section nil
open DworkFamily.St

theorem nil_layer {k' L M : Fld} [NumberField M] [NumberField L] (hM : ArtinGalois.FieldTowers.ALayer k' L M)
    (hG : letI := ArtinGalois.alg hM.2.1; IsGalois M L) : letI := ArtinGalois.alg hM.2.1; Group.IsNilpotent (L ≃ₐ[M] L) := by
  let _ := ArtinGalois.alg hM.2.1
  have := hG
  obtain ⟨m, hm⟩ := hM.2.2
  have : IsScalarTower M L Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Normal M Qb := Normal.tower_top_of_normal ℚ M Qb
  let f : ↥(DworkFamily.St.Gal M) →* (L ≃ₐ[M] L) :=
    (AlgEquiv.restrictNormalHom L).comp (IntermediateField.fixingSubgroupEquiv M).toMonoidHom
  have hf : Function.Surjective f :=
    (AlgEquiv.restrictNormalHom_surjective Qb).comp (IntermediateField.fixingSubgroupEquiv M).surjective
  refine Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨m, ?_⟩
  rw [← Subgroup.map_top_of_surjective f hf, ← Subgroup.map_lowerCentralSeries, eq_bot_iff]
  rintro _ ⟨s, hs, rfl⟩
  have h1 : (s : AbsGaloisRat) ∈ DworkFamily.St.Gal L := hm (Subgroup.top_subtype_lowerCentralSeries (DworkFamily.St.Gal M) m ▸ ⟨s, hs, rfl⟩)
  rw [Subgroup.mem_bot]
  refine AlgEquiv.ext fun x => ?_
  refine (algebraMap L Qb).injective ?_
  show algebraMap L Qb (AlgEquiv.restrictNormal (IntermediateField.fixingSubgroupEquiv M s) L x) = algebraMap L Qb x
  rw [AlgEquiv.restrictNormal_commutes]
  exact h1 ⟨_, x.2⟩

end nil

section emb
variable {F K₁ K₂ L : Type} [Field F] [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] [Field L] [Algebra F K₁]
variable [Algebra F K₂] [Algebra F L] [Algebra K₁ L] [Algebra K₂ L] [IsScalarTower F K₁ L] [IsScalarTower F K₂ L]

omit [NumberField K₂] in
theorem dec_emb [Normal F L] (d : Dec F K₁ K₂) (i : Fin d.r) :
    ∃ σ : d.M i →+* L, σ.comp (letI := d.a₁ i; algebraMap K₁ (d.M i)) = algebraMap K₁ L := by
  let _ := d.a₁ i
  have := d.nf i
  let Ω := AlgebraicClosure L
  let σ₀ : d.M i →ₐ[K₁] Ω := IsAlgClosed.lift
  let E : IntermediateField K₁ (d.M i) := ((IsScalarTower.toAlgHom K₁ L Ω).fieldRange).comap σ₀
  let j₂ : K₂ →+* d.M i := letI := d.a₂ i; algebraMap K₂ (d.M i)
  have h2 : ∀ y, j₂ y ∈ E := by
    intro y
    let τ : K₂ →ₐ[F] Ω := { σ₀.toRingHom.comp j₂ with
      commutes' := fun a => by
        show σ₀ (j₂ (algebraMap F K₂ a)) = _
        rw [show j₂ (algebraMap F K₂ a) = algebraMap K₁ (d.M i) (algebraMap F K₁ a) from (d.comm i a).symm,
          AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
    let ν : K₂ →ₐ[F] Ω := (IsScalarTower.toAlgHom F L Ω).comp (IsScalarTower.toAlgHom F K₂ L)
    show τ y ∈ (IsScalarTower.toAlgHom K₁ L Ω).fieldRange
    have hy : τ y ∈ (minpoly F (algebraMap K₂ L y)).rootSet Ω := by
      rw [minpoly.algebraMap_eq (algebraMap K₂ L).injective, Polynomial.mem_rootSet_of_ne
        (minpoly.ne_zero ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K₂ L).injective).1
          (Normal.isIntegral (F := F) inferInstance (algebraMap K₂ L y)))),
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [← (Normal.splits inferInstance (algebraMap K₂ L y)).image_rootSet (IsScalarTower.toAlgHom F L Ω)] at hy
    obtain ⟨z, -, hz⟩ := hy
    exact ⟨z, hz⟩
  have h1 : E = ⊤ := by
    let _ : Algebra E Ω := (σ₀.toRingHom.comp E.val.toRingHom).toAlgebra
    have hc := AlgHom.card E (d.M i) Ω
    have : Subsingleton (d.M i →ₐ[E] Ω) := by
      refine ⟨fun p q => AlgHom.coe_ringHom_injective ?_⟩
      obtain ⟨P, -, hu⟩ := d.univ Ω (p.toRingHom.comp (algebraMap K₁ (d.M i))) (p.toRingHom.comp j₂)
        (RingHom.ext fun a => congrArg p (d.comm i a))
      have hp := hu ⟨i, p.toRingHom⟩ ⟨rfl, rfl⟩
      have hq := hu ⟨i, q.toRingHom⟩ ⟨RingHom.ext fun x => (q.commutes ⟨_, E.algebraMap_mem x⟩).trans (p.commutes _).symm,
        RingHom.ext fun y => (q.commutes ⟨_, h2 y⟩).trans (p.commutes _).symm⟩
      exact eq_of_heq (Sigma.mk.inj (hp.trans hq.symm)).2
    refine IntermediateField.finrank_eq_one_iff_eq_top.1 (le_antisymm ?_ Module.finrank_pos)
    rw [← hc]
    exact Fintype.card_le_one_iff_subsingleton.2 this
  have hall : ∀ x, ∃ z : L, algebraMap L Ω z = σ₀ x := fun x => (h1 ▸ IntermediateField.mem_top : x ∈ E)
  choose s hs using hall
  refine ⟨{ toFun := s, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, RingHom.ext fun x => ?_⟩
  all_goals intros
  all_goals refine (algebraMap L Ω).injective ?_
  all_goals simp [hs]
  exact (IsScalarTower.algebraMap_apply K₁ L Ω x).symm

end emb

section mid
variable {F K K₁ K₂ : Type} [Field F] [Field K] [Field K₁] [Field K₂] [Algebra F K] [Algebra F K₁] [Algebra F K₂]
variable [Algebra K K₁] [Algebra K K₂] [IsScalarTower F K K₁] [IsScalarTower F K K₂]

def good (K : Type) [Field K] [Algebra K K₁] [Algebra K K₂] (d : Dec F K₁ K₂) : Finset (Fin d.r) :=
  Finset.univ.filter fun i => ∀ x : K,
    (letI := d.a₁ i; algebraMap K₁ (d.M i)) (algebraMap K K₁ x) = (letI := d.a₂ i; algebraMap K₂ (d.M i)) (algebraMap K K₂ x)

def sub (d : Dec F K₁ K₂) : Dec K K₁ K₂ where
  r := (good K d).card
  M j := d.M ((good K d).equivFin.symm j).1
  nf j := d.nf _
  a₁ j := d.a₁ _
  a₂ j := d.a₂ _
  comm j x := (Finset.mem_filter.1 ((good K d).equivFin.symm j).2).2 x
  univ N _ σ₁ σ₂ h := by
    obtain ⟨⟨i, p⟩, ⟨e₁, e₂⟩, hu⟩ := d.univ N σ₁ σ₂ (by
      rw [IsScalarTower.algebraMap_eq F K K₁, IsScalarTower.algebraMap_eq F K K₂, ← RingHom.comp_assoc, h, RingHom.comp_assoc])
    have hi : i ∈ good K d := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x => p.injective
      (((RingHom.congr_fun e₁ _).trans (RingHom.congr_fun h x)).trans (RingHom.congr_fun e₂ _).symm)⟩
    obtain ⟨j, hj⟩ : ∃ j, ((good K d).equivFin.symm j).1 = i := ⟨(good K d).equivFin ⟨i, hi⟩, by simp⟩
    subst hj
    refine ⟨⟨j, p⟩, ⟨e₁, e₂⟩, fun q hq => ?_⟩
    obtain ⟨h1, h2⟩ := Sigma.mk.inj (hu ⟨((good K d).equivFin.symm q.1).1, q.2⟩ hq)
    obtain ⟨j', p'⟩ := q
    obtain rfl : j' = j := (good K d).equivFin.symm.injective (Subtype.ext h1)
    exact congrArg (Sigma.mk j') (eq_of_heq h2)

end mid

section form
variable {F K₁ K₂ : Type} [Field F] [NumberField F] [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
variable [Algebra F K₁] [Algebra F K₂]

def trm (d : Dec F K₁ K₂) (b₁ : Dat K₁) (b₂ : Dat K₂) (i : Fin d.r) : ℂ :=
  letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i; ip (res (d.M i) b₁) (res (d.M i) b₂)

theorem mackey_scalar_product_induction (hI : IsSemidefiniteInnerProduct) (hMk : Mackey) (d : Dec F K₁ K₂) {b₁ : Dat K₁} {b₂ : Dat K₂} (g₁ : G b₁) (g₂ : G b₂) :
    ip (ind F b₁) (ind F b₂) = ∑ i, trm d b₁ b₂ i := by
  have gi : ∀ i, G (letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i; ind K₂ (res (d.M i) b₁)) := fun i => by
    let _ := d.nf i; let _ := d.a₁ i; let _ := d.a₂ i
    exact g_ind hI (g_res hI g₁)
  rw [inner_ind_right_eq_inner_res hI (g_ind hI g₁) g₂,
    ip_congr_ae_left hI (g_sum hI _ _ (g_zero hI g₂) fun i _ => gi i) (g_res hI (g_ind hI g₁)).2
      (ae_symm ((hMk F K₁ K₂).2 d b₁)) g₂, ip_sum_left₂ hI _ _ g₂ fun i _ => gi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  let _ := d.nf i; let _ := d.a₁ i; let _ := d.a₂ i
  exact inner_ind_left_eq_inner_res hI g₂ (g_res hI g₁)

omit [NumberField F] in
theorem sum_sub {K : Type} [Field K] [Algebra F K] [Algebra K K₁] [Algebra K K₂] [IsScalarTower F K K₁]
    [IsScalarTower F K K₂] (d : Dec F K₁ K₂) (b₁ : Dat K₁) (b₂ : Dat K₂) :
    ∑ j, trm (sub (K := K) d) b₁ b₂ j = ∑ i ∈ good K d, trm d b₁ b₂ i := by
  rw [← Finset.sum_attach (good K d)]
  exact Fintype.sum_equiv (good K d).equivFin.symm _ _ fun j => rfl

end form
end ArtinGaloisProofs.e_s1
