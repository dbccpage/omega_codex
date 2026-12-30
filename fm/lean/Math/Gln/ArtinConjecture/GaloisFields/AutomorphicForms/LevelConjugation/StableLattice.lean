import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.LevelConjugation
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeLevelConjugation

section grp
variable {G : Type*} [Group G]

def cj (g : G) (U : Subgroup G) : Subgroup G := U.map (MulAut.conj g).toMonoidHom

theorem mem_conjSubgroup_iff₁₃ {g : G} {U : Subgroup G} {x : G} : x ∈ cj g U ↔ g⁻¹ * x * g ∈ U := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [mul_assoc] using hu
  · intro h
    exact ⟨g⁻¹ * x * g, h, by simp [mul_assoc]⟩

def cq (g : G) (U : Subgroup G) (h : G ⧸ U) : G ⧸ cj g U := ((g * Quotient.out h * g⁻¹ : G) : G ⧸ cj g U)

theorem conjQuotient_mk (g : G) (U : Subgroup G) (a : G) : cq g U (a : G ⧸ U) = ((g * a * g⁻¹ : G) : G ⧸ cj g U) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U a
  rw [cq, hu, QuotientGroup.eq, mem_conjSubgroup_iff₁₃]
  simp [mul_assoc, u.2]

theorem finsum_orbit_conj {M : Type*} [AddCommMonoid M] (U : Subgroup G) (g t : G) (F : G → M)
    (hF : ∀ u ∈ U, ∀ a, F (a * u) = F a) :
    (∑ᶠ h ∈ MulAction.orbit (cj g U) ((g * t * g⁻¹ : G) : G ⧸ cj g U), F (g⁻¹ * Quotient.out h * g)) =
      ∑ᶠ h ∈ MulAction.orbit U (t : G ⧸ U), F (Quotient.out h) := by
  refine (finsum_mem_eq_of_bijOn (cq g U) ⟨?_, ?_, ?_⟩ ?_).symm
  · rintro h ⟨u, rfl⟩
    refine ⟨⟨g * u * g⁻¹, mem_conjSubgroup_iff₁₃.2 (by simp [mul_assoc, u.2])⟩, ?_⟩
    show (((g * u * g⁻¹) * (g * t * g⁻¹) : G) : G ⧸ cj g U) = cq g U (((u : G) * t : G) : G ⧸ U)
    rw [conjQuotient_mk]
    congr 1
    group
  · intro a _ b _ h
    induction a using QuotientGroup.induction_on with
    | _ a =>
      induction b using QuotientGroup.induction_on with
      | _ b =>
        rw [conjQuotient_mk, conjQuotient_mk, QuotientGroup.eq, mem_conjSubgroup_iff₁₃] at h
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using h
  · rintro h ⟨⟨x, hx⟩, rfl⟩
    refine ⟨((g⁻¹ * x * g * t : G) : G ⧸ U), ⟨⟨g⁻¹ * x * g, mem_conjSubgroup_iff₁₃.1 hx⟩, rfl⟩, ?_⟩
    rw [conjQuotient_mk]
    show _ = ((x * (g * t * g⁻¹) : G) : G ⧸ cj g U)
    congr 1
    group
  · intro h _
    induction h using QuotientGroup.induction_on with
    | _ a =>
      rw [conjQuotient_mk]
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U a
      obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (cj g U) (g * a * g⁻¹)
      rw [hu, hv, hF u u.2]
      have : g⁻¹ * (g * a * g⁻¹ * v) * g = a * (g⁻¹ * v * g) := by group
      rw [this, hF _ (mem_conjSubgroup_iff₁₃.1 v.2)]

end grp

section lat
variable {K : Type} [Field K] [NumberField K] (v : RamanujanSelberg.Pl K) (n : ℕ)

theorem mem_integralGL_iff_entries₂ {g : GL (Fin n) (v.adicCompletion K)} : g ∈ RamanujanSelberg.KO v n ↔
    (∀ i j, g.val i j ∈ v.adicCompletionIntegers K) ∧ ∀ i j, (g⁻¹).val i j ∈ v.adicCompletionIntegers K := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨fun i j => (P.val i j).2, fun i j => by rw [← map_inv]; exact ((P⁻¹).val i j).2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i j => ⟨_, h1 i j⟩, fun i j => ⟨_, h2 i j⟩, ?_, ?_⟩, Units.ext (Matrix.ext fun _ _ => rfl)⟩
    · apply Matrix.map_injective (f := (v.adicCompletionIntegers K).subtype) Subtype.val_injective
      exact Matrix.map_mul.trans (g.mul_inv.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
    · apply Matrix.map_injective (f := (v.adicCompletionIntegers K).subtype) Subtype.val_injective
      exact Matrix.map_mul.trans (g.inv_mul.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)

theorem isOpen_integralGL_adicCompletion : IsOpen (RamanujanSelberg.KO v n : Set (GL (Fin n) (v.adicCompletion K))) := by
  have hO : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := Valued.isOpen_valuationSubring _
  have hM : IsOpen {m : Matrix (Fin n) (Fin n) (v.adicCompletion K) | ∀ i j, m i j ∈ v.adicCompletionIntegers K} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hO.preimage ((continuous_apply j).comp (continuous_apply i))
  have := (hM.preimage Units.continuous_val).inter (hM.preimage Units.continuous_coe_inv)
  convert this using 1
  ext g
  exact mem_integralGL_iff_entries₂ v n

theorem exists_conj (H : Subgroup (GL (Fin n) (v.adicCompletion K)))
    (hH : IsCompact (H : Set (GL (Fin n) (v.adicCompletion K)))) :
    ∃ g : GL (Fin n) (v.adicCompletion K), cj g H ≤ RamanujanSelberg.KO v n := by
  have hcov : (H : Set (GL (Fin n) (v.adicCompletion K))) ⊆
      ⋃ h : GL (Fin n) (v.adicCompletion K), {x | h⁻¹ * x ∈ RamanujanSelberg.KO v n} :=
    fun x _ => Set.mem_iUnion.2 ⟨x, by simp [one_mem]⟩
  obtain ⟨T, hT⟩ := hH.elim_finite_subcover _ (fun h => (isOpen_integralGL_adicCompletion v n).preimage (continuous_const_mul h⁻¹)) hcov
  let L : Submodule (v.adicCompletionIntegers K) (Fin n → v.adicCompletion K) :=
    Submodule.span _ {y | ∃ h ∈ H, ∃ j, y = fun a => h.val a j}
  let L' : Submodule (v.adicCompletionIntegers K) (Fin n → v.adicCompletion K) :=
    Submodule.span _ (Set.range fun p : T × Fin n => fun a => (p.1 : GL (Fin n) (v.adicCompletion K)).val a p.2)
  have hle : L ≤ L' := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨h, hh, j, rfl⟩
    obtain ⟨r, hr⟩ := Set.mem_iUnion.1 (hT hh)
    obtain ⟨hrT, hr⟩ := Set.mem_iUnion.1 hr
    have e : (fun a => h.val a j) = ∑ l : Fin n, (⟨_, ((mem_integralGL_iff_entries₂ v n).1 hr).1 l j⟩ : v.adicCompletionIntegers K) •
        fun a => r.val a l := by
      funext a
      conv_lhs => rw [← mul_inv_cancel_left r h, Units.val_mul, Matrix.mul_apply]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    show (fun a => h.val a j) ∈ L'
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨r, hrT⟩, l), rfl⟩)
  haveI : IsNoetherian (v.adicCompletionIntegers K) L' :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range _))
  haveI : Submodule.IsLattice (v.adicCompletion K) L :=
    { fg := by
        haveI : IsNoetherian (v.adicCompletionIntegers K) L := isNoetherian_of_le hle
        exact Module.Finite.iff_fg.1 inferInstance
      span_eq_top := by
        rw [eq_top_iff, ← (Pi.basisFun (v.adicCompletion K) (Fin n)).span_eq]
        refine Submodule.span_mono ?_
        rintro _ ⟨j, rfl⟩
        refine Submodule.subset_span ⟨1, one_mem H, j, ?_⟩
        funext a
        simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply] }
  haveI := Submodule.IsLattice.free (v.adicCompletion K) L
  let b : Module.Basis (Fin n) (v.adicCompletionIntegers K) L := Module.finBasisOfFinrankEq _ _
    (by rw [Submodule.IsLattice.finrank_of_pi (v.adicCompletion K) L, Fintype.card_fin])
  let bK := b.extendOfIsLattice (v.adicCompletion K)
  let P : GL (Fin n) (v.adicCompletion K) :=
    ⟨(Pi.basisFun _ _).toMatrix bK, bK.toMatrix (Pi.basisFun _ _),
      Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have hcol : ∀ c a, P.val a c = (b c).val a := fun c a => by
    show (Pi.basisFun _ _).toMatrix bK a c = _
    simp [Module.Basis.toMatrix_apply, bK]
  have key : ∀ h ∈ H, ∀ i c, (P⁻¹ * h * P).val i c ∈ v.adicCompletionIntegers K := by
    intro h hh i c
    let f : (Fin n → v.adicCompletion K) →ₗ[v.adicCompletionIntegers K] (Fin n → v.adicCompletion K) :=
      (Matrix.mulVecLin h.val).restrictScalars _
    have hst : L ≤ L.comap f := by
      refine Submodule.span_le.2 ?_
      rintro y ⟨k, hk, j, rfl⟩
      refine Submodule.subset_span ⟨h * k, mul_mem hh hk, j, ?_⟩
      funext a
      rfl
    let z : L := ⟨f (b c).val, hst (b c).2⟩
    have hz : (fun a => (h * P).val a c) = fun a => ∑ l, P.val a l * (b.repr z l : v.adicCompletion K) := by
      funext a
      have e1 : (h * P).val a c = z.val a := by
        show ∑ l, h.val a l * P.val l c = ∑ l, h.val a l * (b c).val l
        simp only [hcol]
      rw [e1]
      conv_lhs => rw [← b.sum_repr z]
      rw [Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [hcol]; exact mul_comm _ _
    have : (fun i => (P⁻¹ * h * P).val i c) = fun i => (b.repr z i : v.adicCompletion K) := by
      show (fun i => (P⁻¹ * h * P).val i c) = fun i => _
      rw [mul_assoc]
      show Matrix.mulVec (P⁻¹).val (fun a => (h * P).val a c) = _
      rw [hz]
      show Matrix.mulVec (P⁻¹).val (Matrix.mulVec P.val fun l => (b.repr z l : v.adicCompletion K)) = _
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [congrFun this i]
    exact (b.repr z i).2
  refine ⟨P⁻¹, fun x hx => ?_⟩
  have hx' := mem_conjSubgroup_iff₁₃.1 hx
  rw [inv_inv] at hx'
  have e1 : x = P⁻¹ * (P * x * P⁻¹) * P := by group
  refine (mem_integralGL_iff_entries₂ v n).2 ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [e1]; exact key _ hx' i j
  · rw [e1, show (P⁻¹ * (P * x * P⁻¹) * P)⁻¹ = P⁻¹ * (P * x * P⁻¹)⁻¹ * P by group]
    exact key _ (inv_mem hx') i j

end lat
end ArtinGaloisProofs.HeckeLevelConjugation
