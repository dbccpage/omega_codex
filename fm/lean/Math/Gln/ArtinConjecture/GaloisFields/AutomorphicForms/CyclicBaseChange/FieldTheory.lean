import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.InductionBaseChangeParameters
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.FieldTowers
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.all false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicPrimeBaseChange₂
open ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement
open ArtinGaloisProofs.b1_b91 (pl under_place₂ inc pow_gal finrank_cyc)

variable {K K' : Fld} {l : ℕ}

section galois
variable [NumberField K] [NumberField K']

theorem galois (hc : CycExt l K K') : letI := ArtinGalois.alg hc.1; IsGalois K K' := by
  letI := ArtinGalois.alg hc.1
  haveI : Normal K (IntermediateField.extendScalars hc.1) :=
    IntermediateField.normal_iff_forall_map_le'.2 fun σ => by
      rintro _ ⟨x, hx, rfl⟩
      exact hc.2.2.2.1 (σ.restrictScalars ℚ) (mem_Gal.2 fun y hy => σ.commutes ⟨y, hy⟩) x hx
  haveI : Normal K K' := (inferInstance : Normal K (IntermediateField.extendScalars hc.1))
  exact ⟨⟩

theorem tower (he : l.Prime) (hc : CycExt l K K') : letI := ArtinGalois.alg hc.1; SolubleTowers.IsTower K K' := by
  letI := ArtinGalois.alg hc.1
  haveI := galois hc
  haveI : FiniteDimensional K K' := Module.Finite.of_restrictScalars_finite ℚ K K'
  refine ArtinGaloisProofs.e_towers.tower (L := K') (Or.inr ⟨?_, fun x => ⟨x, rfl⟩⟩)
  haveI : Fact l.Prime := ⟨he⟩
  haveI := isCyclic_of_prime_card (α := K' ≃ₐ[K] K') ((IsGalois.card_aut_eq_finrank K K').trans (finrank_cyc hc))
  exact Group.isSolvable_of_comm fun a b => IsCyclic.commutative.is_comm.comm a b

def Res (hc : CycExt l K K') (g : G) (σ' : letI := ArtinGalois.alg hc.1; K' ≃ₐ[K] K') : Prop :=
  ∀ x : K', g x.1 = (σ' x).1

theorem res_ex (hc : CycExt l K K') {g : G} (hg : g ∈ Gal K) : ∃ σ', Res hc g σ' := by
  letI := ArtinGalois.alg hc.1
  haveI := inc hc.1
  haveI := galois hc
  let gK : Qb ≃ₐ[K] Qb := { g with commutes' := fun x => mem_Gal.1 hg x.1 x.2 }
  exact ⟨gK.restrictNormal K', fun x => (gK.restrictNormal_commutes K' x).symm⟩

theorem res_surj (hc : CycExt l K K') (σ' : letI := ArtinGalois.alg hc.1; K' ≃ₐ[K] K') : ∃ g ∈ Gal K, Res hc g σ' := by
  letI := ArtinGalois.alg hc.1
  haveI := inc hc.1
  refine ⟨((σ'.liftNormal Qb : Qb ≃ₐ[K] Qb)).restrictScalars ℚ, mem_Gal.2 fun y hy => ?_,
    fun x => σ'.liftNormal_commutes Qb x⟩
  exact (σ'.liftNormal Qb : Qb ≃ₐ[K] Qb).commutes ⟨y, hy⟩

theorem res_under (hc : CycExt l K K') {g : G} {σ' : letI := ArtinGalois.alg hc.1; K' ≃ₐ[K] K'} (h : Res hc g σ')
    (P : Ideal Zb) : letI := ArtinGalois.alg hc.1; (g • P).under (𝓞 K') = σ' • P.under (𝓞 K') := by
  letI := ArtinGalois.alg hc.1
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • algebraMap (𝓞 K') Zb x = algebraMap (𝓞 K') Zb (σ'⁻¹ • x) := by
    rw [inv_smul_eq_iff]
    refine RingOfIntegers.ext ?_
    have := h (σ'.symm x.val)
    rw [σ'.apply_symm_apply] at this
    exact this.symm
  rw [this]

theorem zpow_gal (he : l.Prime) (hc : CycExt l K K') {σ : G} (hs : σ ∈ Gal K) (hs' : σ ∉ Gal K') {g : G}
    (hg : g ∈ Gal K) : ∃ m : ℕ, m < l ∧ ∀ x ∈ K', g x = (σ ^ m) x := by
  haveI : NeZero l := ⟨he.ne_zero⟩
  obtain ⟨χ, hχ, hp⟩ := ArtinGaloisProofs.b1_b91.exists_char he hc
  have hz : ((χ ⟨σ, hs⟩ : Circle) : ℂ) ^ l = 1 := by exact_mod_cast congrArg (Subtype.val : Circle → ℂ) (hp ⟨σ, hs⟩)
  have hz1 : ((χ ⟨σ, hs⟩ : Circle) : ℂ) ≠ 1 := fun e => hs' ((hχ ⟨σ, hs⟩).1 (Subtype.ext e))
  have hprim : IsPrimitiveRoot ((χ ⟨σ, hs⟩ : Circle) : ℂ) l := by
    haveI : Fact l.Prime := ⟨he⟩
    rw [← orderOf_eq_prime hz hz1]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨m, hm, e⟩ := hprim.eq_pow_of_pow_eq_one (ξ := ((χ ⟨g, hg⟩ : Circle) : ℂ))
    (by exact_mod_cast congrArg (Subtype.val : Circle → ℂ) (hp ⟨g, hg⟩))
  refine ⟨m, hm, fun x hx => ?_⟩
  have h1 : χ ((⟨σ, hs⟩ : Gal K) ^ m) = χ ⟨g, hg⟩ := Subtype.ext (by rw [map_pow]; exact_mod_cast e)
  have h2 := mem_Gal.1 ((hχ (((⟨σ, hs⟩ : Gal K) ^ m)⁻¹ * ⟨g, hg⟩)).1 (by rw [map_mul, map_inv, h1, inv_mul_cancel])) x hx
  have h3 := congrArg (σ ^ m) h2
  rw [← h3]
  exact ((σ ^ m).apply_symm_apply (g x)).symm

theorem eta_pow (he : l.Prime) (hc : CycExt l K K') (η : Gal K →* ℂˣ) (hη : ∀ g : Gal K, η g = 1 ↔ g.1 ∈ Gal K')
    (g : Gal K) : η g ^ l = 1 := by
  rw [← map_pow]
  exact (hη _).2 (pow_gal he hc _ g.2)

theorem eta_char (he : l.Prime) (hc : CycExt l K K') {σ : G} (hs : σ ∈ Gal K) (hs' : σ ∉ Gal K')
    (η : Gal K →* ℂˣ) (hη : ∀ g : Gal K, η g = 1 ↔ g.1 ∈ Gal K') (χ : Gal K →* Circle)
    (hχ : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal K') (hp : ∀ g, χ g ^ l = 1) :
    ∃ j : ℕ, ∀ g, ((χ g : Circle) : ℂ) = (η g : ℂ) ^ j := by
  haveI : NeZero l := ⟨he.ne_zero⟩
  haveI : Fact l.Prime := ⟨he⟩
  have hz : (η ⟨σ, hs⟩ : ℂ) ^ l = 1 := by rw [← Units.val_pow_eq_pow_val, eta_pow he hc η hη, Units.val_one]
  have hz1 : (η ⟨σ, hs⟩ : ℂ) ≠ 1 := fun e => hs' ((hη ⟨σ, hs⟩).1 (Units.ext e))
  have hprim : IsPrimitiveRoot (η ⟨σ, hs⟩ : ℂ) l := by
    rw [← orderOf_eq_prime hz hz1]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨j, -, e⟩ := hprim.eq_pow_of_pow_eq_one (ξ := ((χ ⟨σ, hs⟩ : Circle) : ℂ))
    (by exact_mod_cast congrArg (Subtype.val : Circle → ℂ) (hp ⟨σ, hs⟩))
  refine ⟨j, fun g => ?_⟩
  obtain ⟨m, -, hm⟩ := zpow_gal he hc hs hs' g.2
  have hk : (((⟨σ, hs⟩ : Gal K) ^ m)⁻¹ * g).1 ∈ Gal K' := mem_Gal.2 fun x hx => by
    show (σ ^ m).symm (g.1 x) = x
    rw [hm x hx, AlgEquiv.symm_apply_apply]
  have a : η g = η ((⟨σ, hs⟩ : Gal K) ^ m) := by
    have := (hη _).2 hk
    rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this
  have b : χ g = χ ((⟨σ, hs⟩ : Gal K) ^ m) := by
    have := (hχ _).2 hk
    rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this
  rw [a, b, map_pow, map_pow, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm m j, pow_mul, e]
  norm_cast

end galois

end ArtinGaloisProofs.CyclicPrimeBaseChange₂
