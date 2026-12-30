import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.IdempotentSpan
open Matrix
noncomputable section
namespace MumfordTateTateForms.LU

theorem exists_mul_mem_span_frobenius_powers (hR : FiniteAlgebraReductionProperty) {k Λ β : Type} [Field k] [Fintype k] [CommRing Λ] [Algebra k Λ] [Finite Λ]
    [Fintype β] [DecidableEq β] (a : Option β → Matrix β β Λ) (ε : Λ →ₐ[k] k) (K : ℕ) (ha : FAlg a)
    (hε : ∀ r, ε r = 0 → IsNilpotent r) :
    ∃ g : Matrix β β Λ, 2 * ((fT a).map ε).rank ≤ (g.map ε).rank + Fintype.card β ∧ ∀ i : Option β,
      ∃ u : Option β → Λ, g * i.elim 1 (fun i => a (some i)) =
        ∑ c, u c • c.elim 1 (fun c => a (some c)) ^ Fintype.card k ^ K := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · refine ⟨0, ?_, fun i => ⟨0, by simp⟩⟩
    have h1 := Matrix.rank_le_card_width ((fT a).map ε)
    have h0 : Fintype.card β = 0 := Fintype.card_eq_zero
    omega
  obtain ⟨p, hpc⟩ := CharP.exists k
  haveI := hpc
  obtain ⟨n, hp, hq⟩ := FiniteField.card k p
  haveI := Fact.mk hp
  haveI : Nontrivial Λ := ε.toRingHom.domain_nontrivial
  haveI : CharP Λ p := charP_of_injective_algebraMap (algebraMap k Λ).injective p
  haveI : Finite (Matrix β β Λ) := inferInstanceAs (Finite (β → β → Λ))
  obtain ⟨N, hKN, hN⟩ := exists_pow_pow_idempotent_of_finite_monoid (M := Matrix β β Λ) K (Fintype.card k)
  let P := MatrixSubalgebraCharP a hq ha N
  letI : CommRing P := MatrixSubringCommRing a hq ha N
  haveI : IsReduced P := isReduced_frobeniusImage a hq ha N hN (by omega)
  haveI : Finite P := Finite.of_injective (Subtype.val : P → Matrix β β Λ) Subtype.val_injective
  haveI : IsScalarTower k P (Matrix β β Λ) := ⟨fun c y m => smul_mul_assoc c (y : Matrix β β Λ) m⟩
  let L := Submodule.span Λ (IndexedMatrixSet a (Fintype.card k) N)
  let Nm := RingHom.ker ε • MatrixSubmoduleOne a ⊔ L
  let V1P : Submodule P (Matrix β β Λ) :=
    { carrier := MatrixSubmoduleOne a
      add_mem' := (MatrixSubmoduleOne a).add_mem
      zero_mem' := (MatrixSubmoduleOne a).zero_mem
      smul_mem' := fun y v hv => unitalSpan_mul_mem_basisSpan a ha (mem_unitalSpan_of_mem_frobeniusImage a hq ha N y.2) hv }
  let NP : Submodule P (Matrix β β Λ) :=
    { carrier := Nm
      add_mem' := Nm.add_mem
      zero_mem' := Nm.zero_mem
      smul_mem' := fun y z hz => frobeniusImage_mul_mem_smul_sup_span_powers a hq ha N (RingHom.ker ε) y.2 hz }
  let Q := V1P ⧸ NP.comap V1P.subtype
  obtain ⟨e, he, heQ, hrk⟩ := hR k P Q
  have hEV : ∀ v ∈ MatrixSubmoduleOne a, (e : Matrix β β Λ) * v ∈ Nm := by
    intro v hv
    have h0 := heQ (Submodule.Quotient.mk ⟨v, hv⟩)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  have heL : ∀ v ∈ MatrixSubmoduleOne a, (e : Matrix β β Λ) * v ∈ L :=
    nakayama_idempotent_mul_mem (RingHom.ker ε) (fun r hr => hε r hr) (MatrixSubmoduleOne a) L (Submodule.fg_span (Set.finite_range _))
      (e : Matrix β β Λ) (congrArg Subtype.val he) (fun z hz => frobeniusImage_mul_mem_span_powers a hq ha N e.2 hz) hEV
  have hLS : L ≤ Submodule.span Λ (Set.range fun c => AssociatedMatrixFamily a c ^ Fintype.card k ^ K) :=
    Submodule.span_le.mpr fun z hz => frobeniusImage_mem_span_generator_powers a hq ha N hKN.le (powerSet_subset_frobeniusImage a hq ha N hz)
  refine ⟨(e : Matrix β β Λ), ?_, fun i => ?_⟩
  swap
  · have hS : (e : Matrix β β Λ) * i.elim 1 (fun i => a (some i)) ∈
        Submodule.span Λ (Set.range fun c => AssociatedMatrixFamily a c ^ Fintype.card k ^ K) := by
      cases i with
      | none => simpa using frobeniusImage_mem_span_generator_powers a hq ha N hKN.le e.2
      | some i => exact hLS (heL _ (Submodule.subset_span ⟨i, rfl⟩))
    obtain ⟨u, hu⟩ := exists_sum_smul_eq_of_mem_span_range hS
    exact ⟨u, hu.symm⟩
  let π := (ε.mapMatrix : Matrix β β Λ →ₐ[k] Matrix β β k)
  let ab : β → Matrix β β k := fun x => (a (some x)).map ε
  let W := (Submodule.span k (IndexedMatrixSet a (Fintype.card k) N)).map π.toLinearMap
  let Z := (LinearMap.ker (LinearMap.mulLeft k e)).map (π.toLinearMap ∘ₗ P.val.toLinearMap)
  have hdiff : ∀ l : β → Λ, ∑ i, ε (l i) • a (some i) - ∑ i, l i • a (some i) ∈ Nm := by
    intro l
    apply Submodule.mem_sup_left
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← algebraMap_smul Λ (ε (l i)), ← sub_smul]
    exact Submodule.smul_mem_smul (by simp) (Submodule.subset_span ⟨i, rfl⟩)
  let ι : (β → k) →ₗ[k] V1P :=
    { toFun := fun u => ⟨∑ i, u i • a (some i), Submodule.sum_mem _ fun i _ =>
        Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
      map_add' := fun u v => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun c u => Subtype.ext (by simp [smul_smul, Finset.smul_sum]) }
  let φ : (β → k) →ₗ[k] Q :=
    { toFun := fun u => Submodule.Quotient.mk (ι u)
      map_add' := fun u v => by simp only [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun c u => by simp only [map_smul, Submodule.Quotient.mk_smul, RingHom.id_apply] }
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨l, rfl⟩ := exists_sum_smul_eq_of_mem_span_range (show v ∈ MatrixSubmoduleOne a from hv)
    refine ⟨fun i => ε (l i), ?_⟩
    show Submodule.Quotient.mk (ι _) = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    exact hdiff l
  have hWk : W ≤ (LinearMap.ker φ).map (MatrixFamilyCombination ab) := by
    rintro _ ⟨f, hf, rfl⟩
    have hf1 : f ∈ MatrixSubmoduleOne a := (Submodule.span_le (p := (MatrixSubmoduleOne a).restrictScalars k)).mpr
      (powerSet_subset_basisSpan a ha Fintype.card_pos N) hf
    have hf2 : f ∈ L := (Submodule.span_le (p := L.restrictScalars k)).mpr Submodule.subset_span hf
    obtain ⟨l, rfl⟩ := exists_sum_smul_eq_of_mem_span_range hf1
    refine ⟨fun i => ε (l i), ?_, (mapMatrix_sum_smul_eq_combination a ε l).symm⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    show Submodule.Quotient.mk (ι _) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    show ∑ i, ε (l i) • a (some i) ∈ Nm
    simpa using Submodule.add_mem _ (hdiff l) (Submodule.mem_sup_right hf2 : _ ∈ Nm)
  have hT : ((fT a).map ε).rank ≤ Module.finrank k W := by
    refine rank_traceForm_le_finrank _ ((a none).map ε ^ Fintype.card k ^ N) (fun x => ab x ^ Fintype.card k ^ N) W
      (fun x => ⟨a (some x) ^ Fintype.card k ^ N, Submodule.subset_span ⟨a (some x), Submodule.subset_span ⟨x, rfl⟩, rfl⟩,
        by show π _ = _; rw [map_pow]; rfl⟩) fun x x' => ?_
    have hc0 := commute_matrix_map_ringHomClass ε (ha.comm none (some x))
    have hc1 := commute_matrix_map_ringHomClass ε (ha.comm none (some x'))
    have hc2 := commute_matrix_map_ringHomClass ε (ha.comm (some x) (some x'))
    show ε (trace (a none * a (some x) * a (some x'))) = _
    rw [AddMonoidHom.map_trace ε, matrix_map_mul_ringHomClass, matrix_map_mul_ringHomClass, ← hc0.mul_pow, ← (hc1.mul_left hc2).mul_pow,
      trace_pow_card_pow, FiniteField.pow_card_pow]
  have hQW := finrank_add_finrank_le_card φ hφ (MatrixFamilyCombination ab) W hWk
  have hZ : ∀ w ∈ W, π (e : Matrix β β Λ) * w = 0 → w ∈ Z := by
    rintro _ ⟨f, hf, rfl⟩ h0
    have hfP : f ∈ P := (Submodule.span_le (p := Subalgebra.toSubmodule P)).mpr (powerSet_subset_frobeniusImage a hq ha N) hf
    refine ⟨(1 - e) * ⟨f, hfP⟩, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulLeft_apply, ← mul_assoc, mul_sub, mul_one, he, sub_self, zero_mul]
    · have hco : (((1 - e) * ⟨f, hfP⟩ : P) : Matrix β β Λ) = (1 - (e : Matrix β β Λ)) * f := rfl
      change π (((1 - e) * ⟨f, hfP⟩ : P) : Matrix β β Λ) = π f
      change π (e : Matrix β β Λ) * π f = 0 at h0
      rw [hco, map_mul, map_sub, map_one, sub_mul, one_mul, h0, sub_zero]
  have hWZ := finrank_le_rank_add_finrank ab (π (e : Matrix β β Λ)) (fun u => matrixFamilyCombination_mulVec a ha ε (mem_unitalSpan_of_mem_frobeniusImage a hq ha N e.2) u)
    W Z (hWk.trans (LinearMap.map_le_range)) hZ
  have hZQ : Module.finrank k Z ≤ Module.finrank k Q := (Submodule.finrank_map_le _ _).trans hrk
  change 2 * _ ≤ (π (e : Matrix β β Λ)).rank + _
  omega

theorem map_sum_smul_pow_matrix {β : Type} [Fintype β] [DecidableEq β] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {ι : Type} [Fintype ι] (u : ι → R) (X : ι → Matrix β β R) (m : ℕ) :
    (∑ c, u c • X c ^ m).map f = ∑ c, f (u c) • (X c).map f ^ m := by
  change f.mapMatrix _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (u c • X c ^ m).map f = _
  rw [matrix_map_smul_ringHomClass]
  congr 1
  exact map_pow f.mapMatrix (X c) m

theorem finiteAlgebraIdempotent_of_reduction (hR : FiniteAlgebraReductionProperty) : FiniteAlgebraIdempotentStatement := by
  intro k R β ν _ _ _ _ _ _ _ _ _ a ε ψ K ha hψ
  have hker : ∀ r, ψ r = 0 → ε r = 0 := by
    intro r hr
    have h1 := hψ (r - algebraMap k R (ε r)) (by simp)
    rw [map_sub, hr, zero_sub, AlgHom.commutes] at h1
    obtain ⟨m, hm⟩ := h1.neg
    rw [neg_neg, ← map_pow] at hm
    have h2 : ε r ^ m = 0 := (algebraMap k (Matrix ν ν k)).injective (by rw [hm, map_zero])
    exact IsNilpotent.eq_zero ⟨m, h2⟩
  let I := RingHom.ker ψ
  haveI : Finite (Matrix ν ν k) := inferInstanceAs (Finite (ν → ν → k))
  haveI : Finite (R ⧸ I) := Finite.of_injective _ (Ideal.kerLiftAlg_injective ψ)
  let mk := Ideal.Quotient.mk I
  let ε' : R ⧸ I →ₐ[k] k := Ideal.Quotient.liftₐ I ε (fun r hr => hker r hr)
  have hε' : ∀ r, ε' (mk r) = ε r := fun r => rfl
  have hnil : ∀ x, ε' x = 0 → IsNilpotent x := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hε'] at hx
    obtain ⟨m, hm⟩ := hψ r hx
    refine ⟨m, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [RingHom.mem_ker, map_pow, hm])
  obtain ⟨g', hg', hu'⟩ := exists_mul_mem_span_frobenius_powers hR (fun c => (a c).map mk) ε' K (finiteAlgebra_map mk ha) hnil
  beta_reduce at hu'
  have lift : ∀ M : Matrix β β (R ⧸ I), ∃ M0 : Matrix β β R, M0.map mk = M := fun M =>
    ⟨fun x y => (Ideal.Quotient.mk_surjective (M x y)).choose,
      by ext x y; exact (Ideal.Quotient.mk_surjective (M x y)).choose_spec⟩
  obtain ⟨g, rfl⟩ := lift g'
  have hmapε : ∀ M : Matrix β β R, (M.map mk).map ε' = M.map ε := fun M => by rw [Matrix.map_map]; rfl
  have hmapψ : ∀ M : Matrix β β R, (M.map mk).map (Ideal.kerLiftAlg ψ) = M.map ψ := fun M => by
    rw [Matrix.map_map]; rfl
  have hA : ∀ c : Option β, (c.elim 1 (fun c => a (some c))).map mk = c.elim 1 (fun c => (a (some c)).map mk) := by
    intro c; cases c <;> simp
  refine ⟨g, ?_, fun i => ?_⟩
  · rw [← hmapε, ← hmapε, ← traceForm_map_eq_map_traceForm]; exact hg'
  · obtain ⟨u', hu⟩ := hu' i
    refine ⟨fun c => (Ideal.Quotient.mk_surjective (u' c)).choose, ?_⟩
    rw [← hmapψ, ← hmapψ]
    congr 1
    rw [matrix_map_mul_ringHomClass, hA, hu, map_sum_smul_pow_matrix]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [(Ideal.Quotient.mk_surjective (u' c)).choose_spec, hA]

end MumfordTateTateForms.LU
