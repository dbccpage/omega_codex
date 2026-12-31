import Mathlib

open Polynomial UniformSpace

namespace ArtinSoluble.P.Bdry.Closure
variable {R S C F : Type} [CommRing R] [CommRing S] [NormedField C] [NormedField F]

def algebraicElements (i : R →+* C) : Set C := {c | ∃ P : R[X], P.map i ≠ 0 ∧ (P.map i).eval c = 0}

theorem algs_subset_of_range_subset {i : R →+* C} {j : S →+* C} (h : ∀ x, ∃ y, j y = i x) : algebraicElements i ⊆ algebraicElements j := fun c ⟨P, hP⟩ => by
  obtain ⟨Q, e⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := j) (P.map i)).2 fun n => by rw [coeff_map]; exact h _)
  exact ⟨Q, e ▸ hP⟩

theorem algs_algebraMap_eq_setOf_isAlgebraic [Algebra R C] (h : Function.Injective (algebraMap R C)) : algebraicElements (algebraMap R C) = {c | IsAlgebraic R c} := by
  simp only [algebraicElements, Polynomial.map_ne_zero_iff h, eval_map_algebraMap, IsAlgebraic]

theorem algs_eq_setOf_isAlgebraic_range (i : R →+* C) : algebraicElements i = {c | IsAlgebraic i.range c} := by
  rw [← algs_algebraMap_eq_setOf_isAlgebraic (R := i.range) Subtype.val_injective]
  exact (algs_subset_of_range_subset fun x => ⟨i.rangeRestrict x, rfl⟩).antisymm (algs_subset_of_range_subset fun x => x.2)

theorem extend_dense {K : Type} [NormedField K] [CompleteSpace F] (i : K →+* C) (f : K →+* F) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (d : DenseRange i) : ∃ g : C →+* F, (∀ c, ‖g c‖ = ‖c‖) ∧ ∀ x, g (i x) = f x := by
  have u := (AddMonoidHomClass.isometry_of_norm i hi).isUniformInducing
  have v := (AddMonoidHomClass.isometry_of_norm f hf).uniformContinuous
  let g := IsDenseInducing.extendRingHom u d v
  have e : ∀ x, g (i x) = f x := uniformly_extend_of_ind u d v
  have c : Continuous g := (uniformContinuous_uniformly_extend u d v).continuous
  exact ⟨g, fun x => d.induction_on x (isClosed_eq c.norm continuous_norm) fun x => by rw [e, hi, hf], e⟩

@[instance_reducible] def normedAlgebraOfIsometry (g : C →+* F) (h : ∀ c, ‖g c‖ = ‖c‖) : NormedAlgebra C F :=
  { g.toAlgebra with norm_smul_le c x := (norm_mul (g c) x).trans_le (by rw [h]) }

theorem exists_completion (K : Type) [NormedField K] (n : ∃ x : K, x ≠ 0 ∧ ‖x‖ ≠ 1) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : CompleteSpace L) (i : K →+* L), (∀ x, ‖i x‖ = ‖x‖) ∧ DenseRange i :=
  let ⟨x, a, b⟩ := n
  ⟨Completion K, .ofNormNeOne ⟨x, by rwa [← norm_ne_zero_iff, Completion.norm_coe, norm_ne_zero_iff], by rwa [Completion.norm_coe]⟩,
    Completion.completeSpace K, Completion.coeRingHom, Completion.norm_coe, Completion.denseRange_coe⟩

theorem extend_complete {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist C] [CompleteSpace F] [IsAlgClosed F]
    (i : K →+* C) (f : K →+* F) (hi : ∀ x, ‖i x‖ = ‖x‖) (hf : ∀ x, ‖f x‖ = ‖x‖) (d : Dense (algebraicElements i)) :
    ∃ g : C →+* F, (∀ c, ‖g c‖ = ‖c‖) ∧ ∀ x, g (i x) = f x := by
  let _ := normedAlgebraOfIsometry i hi
  let _ := normedAlgebraOfIsometry f hf
  have : IsUltrametricDist K := .of_normedAlgebra' C
  let A := algebraicClosure K C
  let a : A →ₐ[K] F := IsAlgClosed.lift
  have sp : ∀ {E : Type} [NormedField E] [NormedAlgebra K E] (a : A →ₐ[K] E) x, ‖a x‖ = spectralNorm K A x := fun {E} _ _ a =>
    spectralNorm_unique_field_norm_ext (f := (NormedField.toAbsoluteValue E).comp a.toRingHom.injective) fun x =>
      show ‖a _‖ = _ by simp
  obtain ⟨g, n, e⟩ := extend_dense A.val.toRingHom a.toRingHom (fun _ => rfl) (fun x => (sp a x).trans (sp A.val x).symm)
    (d.mono fun c hc => ⟨⟨c, mem_algebraicClosure_iff.2 ((algs_algebraMap_eq_setOf_isAlgebraic (R := K) i.injective).le hc)⟩, rfl⟩)
  exact ⟨g, n, fun x => (e (algebraMap K A x)).trans (a.commutes x)⟩

theorem extend [IsUltrametricDist C] [CompleteSpace C] [CompleteSpace F] [IsAlgClosed F] (i : R →+* C) (f : R →+* F)
    (inj : Function.Injective i) (h : ∀ x, ‖f x‖ = ‖i x‖) (r : R) (r0 : i r ≠ 0) (r1 : ‖i r‖ ≠ 1) (d : Dense (algebraicElements i)) :
    ∃ g : C →+* F, (∀ c, ‖g c‖ = ‖c‖) ∧ ∀ x, g (i x) = f x := by
  have := inj.isDomain
  have inj' : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x e => inj (by rw [map_zero, ← norm_eq_zero, ← h, e, norm_zero])
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra R K), IsFractionRing R K := ⟨FractionRing R, inferInstance, inferInstance, inferInstance⟩
  let i' : K →+* C := IsFractionRing.lift inj
  let _ := NormedField.induced K C i' i'.injective
  obtain ⟨L, _, _, c, nc, dc⟩ := exists_completion K ⟨algebraMap R K r, ne_zero_of_map (f := i') (by simpa [i']), show ‖i' _‖ ≠ 1 by simpa [i']⟩
  obtain ⟨I, nI, eI⟩ := extend_dense c i' nc (fun _ => rfl) dc
  obtain ⟨J, nJ, eJ⟩ := extend_dense c (IsFractionRing.lift inj') nc (fun x => show _ = ‖i' x‖ by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    simp [i', h]) dc
  obtain ⟨g, n, e⟩ := extend_complete I J nI nJ (d.mono (algs_subset_of_range_subset fun x => ⟨c (algebraMap R K x), by simp [eI, i']⟩))
  exact ⟨g, n, fun x => by simpa [eI, eJ, i'] using e (c (algebraMap R K x))⟩

theorem surjective [CompleteSpace C] [IsAlgClosed C] (g : C →+* F) (h : ∀ c, ‖g c‖ = ‖c‖) (d : Dense (algebraicElements g)) : Function.Surjective g :=
  fun x => closure_minimal (s := algebraicElements g) (t := Set.range g) (fun _ ⟨P, a, b⟩ => (IsAlgClosed.splits P).mem_range_of_isRoot (by simpa using a) b)
    (AddMonoidHomClass.isometry_of_norm g h).isClosedEmbedding.isClosed_range (d x)

theorem exists_closure (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] (n : ∃ x : K, x ≠ 0 ∧ ‖x‖ ≠ 1) :
    ∃ (F : Type) (_ : NormedField F) (_ : NormedAlgebra K F), CompleteSpace F ∧ IsAlgClosed F ∧ Dense {c : F | IsAlgebraic K c} := by
  obtain ⟨A, _, _, _, _⟩ : ∃ (A : Type) (_ : NormedField A) (_ : NormedAlgebra K A), IsAlgClosed A ∧ Algebra.IsAlgebraic K A := by
    obtain ⟨L, _, _, c, nc, -⟩ := exists_completion K n
    have : IsUltrametricDist L := let _ := normedAlgebraOfIsometry c nc; .of_normedAlgebra K
    obtain ⟨M, _, _, _⟩ : ∃ (M : Type) (_ : NormedField M) (_ : NormedAlgebra L M), IsAlgClosed M :=
      ⟨AlgebraicClosure L, spectralNorm.normedField L _, spectralNorm.normedAlgebra L _, AlgebraicClosure.isAlgClosed L⟩
    let _ := normedAlgebraOfIsometry ((algebraMap L M).comp c) (by simp [nc])
    exact ⟨algebraicClosure K M, inferInstance, { norm_smul_le := fun a x => norm_smul_le a x.1 },
      (algebraicClosure.isAlgClosure K M).1, (algebraicClosure.isAlgClosure K M).2⟩
  obtain ⟨F, _, hF, c, nc, d⟩ := exists_completion A (let ⟨x, h⟩ := n; ⟨algebraMap K A x, by simpa using h⟩)
  let _ := c.toAlgebra
  let a := normedAlgebraOfIsometry (c.comp (algebraMap K A)) (by simp [nc])
  have : IsScalarTower K A F := .of_algebraMap_eq' rfl
  have : IsUltrametricDist F := .of_normedAlgebra K
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  exact ⟨F, _, a, hF, .of_denseRange (K := A) d, d.mono (Set.range_subset_iff.2 fun x => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).algebraMap (A := F))⟩

end ArtinSoluble.P.Bdry.Closure
