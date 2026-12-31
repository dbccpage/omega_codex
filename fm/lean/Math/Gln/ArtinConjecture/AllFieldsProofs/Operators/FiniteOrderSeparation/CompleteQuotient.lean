import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical TensorProduct
open Filter Topology Function IsLocalRing

namespace ArtinAllFieldsProofs.FlatBoundarySeparation
open ArtinSoluble (PComplete IsFiniteZpModule)

theorem isAdicComplete_quotient {R : Type} [CommRing R] [IsNoetherianRing R] (J P : Ideal R) [IsAdicComplete J R] :
    IsAdicComplete (J.map (Ideal.Quotient.mk P)) (R ⧸ P) := by
  have hmk : ∀ z : R, Ideal.Quotient.mk P z = z • (1 : R ⧸ P) := fun z => by
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
  refine ArtinSoluble.Iwasawa.Adic.isAdicComplete_of (fun x hx => ?_) (fun f hf => ?_)
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hK := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := R ⧸ P) J (IsAdicComplete.le_jacobson_bot J)
    have : Ideal.Quotient.mk P y ∈ ⨅ i, J ^ i • (⊤ : Submodule R (R ⧸ P)) := by
      refine (Submodule.mem_iInf _).2 fun n => ?_
      have h := hx n
      rw [← Ideal.map_pow] at h
      obtain ⟨z, hz, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h
      rw [← e, hmk]
      exact Submodule.smul_mem_smul hz trivial
    rw [hK] at this
    exact (Submodule.mem_bot _).1 this
  · have hd : ∀ n, ∃ d ∈ J ^ n, Ideal.Quotient.mk P d = f (n + 1) - f n := fun n =>
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (by
        rw [Ideal.map_pow, ← neg_sub]; exact neg_mem (hf n (n + 1) n.le_succ))
    choose d hdJ hdf using hd
    obtain ⟨L, hL⟩ := ArtinSoluble.Iwasawa.Adic.exists_sum (M := R) J d fun n => by
      rw [smul_eq_mul, Ideal.mul_top]; exact hdJ n
    obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective (f 0)
    refine ⟨Ideal.Quotient.mk P (x0 + L), fun n => ?_⟩
    have ef : f n = Ideal.Quotient.mk P (x0 + ∑ i ∈ Finset.range n, d i) := by
      rw [map_add, map_sum, hx0]; simp only [hdf]; rw [Finset.sum_range_sub]; abel
    rw [ef, ← map_sub, ← Ideal.map_pow]
    refine Ideal.mem_map_of_mem _ ?_
    have := hL n
    rw [smul_eq_mul, Ideal.mul_top] at this
    convert this using 1; abel

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (P : Ideal Λ)

theorem quot_isLocalRing (hP : P ≠ ⊤) : IsLocalRing (Λ ⧸ P) :=
  haveI : Nontrivial (Λ ⧸ P) := Submodule.Quotient.nontrivial_iff.mpr hP
  .of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective

theorem quot_maximalIdeal [IsLocalRing (Λ ⧸ P)] :
    maximalIdeal (Λ ⧸ P) = (maximalIdeal Λ).map (Ideal.Quotient.mk P) := by
  have hP : P ≤ maximalIdeal Λ := le_maximalIdeal (Submodule.Quotient.nontrivial_iff.mp inferInstance)
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    exact ⟨a, fun hu => h (hu.map _), rfl⟩
  · rintro ⟨b, hb, e⟩ hu
    rw [← e] at hu
    obtain ⟨c, hc⟩ := hu.exists_right_inv
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, ← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq] at hc
    exact (maximalIdeal.isMaximal Λ).ne_top ((Ideal.eq_top_iff_one _).2 (by
      have := sub_mem (Ideal.mul_mem_right c _ hb) (hP hc); simpa using this))

theorem quot_isLocalHom [IsLocalRing (Λ ⧸ P)] : IsLocalHom (Ideal.Quotient.mk P) := by
  refine ⟨fun a ha => ?_⟩
  by_contra h
  have : Ideal.Quotient.mk P a ∈ maximalIdeal (Λ ⧸ P) := by
    rw [quot_maximalIdeal]; exact Ideal.mem_map_of_mem _ h
  exact this ha

theorem quot_isAdicComplete [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [IsLocalRing (Λ ⧸ P)] :
    IsAdicComplete (maximalIdeal (Λ ⧸ P)) (Λ ⧸ P) := by
  rw [quot_maximalIdeal]; exact isAdicComplete_quotient _ _

theorem quot_pComplete [IsNoetherianRing Λ] (p : ℕ) [PComplete p Λ] : PComplete p (Λ ⧸ P) := by
  have := PComplete.out (p := p) (A := Λ)
  have h := isAdicComplete_quotient (Ideal.span {(p : Λ)}) P
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact ⟨h⟩

end ArtinAllFieldsProofs.FlatBoundarySeparation
