import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.GoodPlaces
open Matrix Filter Topology MeasureTheory
open scoped Pointwise

variable {G k : Type} [Group G] [TopologicalSpace G] [NormedField k] {N : ℕ}
  (ρ : G →ₜ* GL (Fin N) k)

def polynomials : Subalgebra k (G → k) :=
  Algebra.adjoin k (Set.range fun (i : Fin N × Fin N) g => (ρ g).val i.1 i.2)

variable {ρ} {f : G → k}

theorem continuous_of_mem_polynomials (hf : f ∈ polynomials ρ) : Continuous f := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    exact (Units.continuous_val.comp (map_continuous ρ)).matrix_elem i.1 i.2
  | algebraMap c => exact continuous_const
  | add _ _ _ _ h h' => exact h.add h'
  | mul _ _ _ _ h h' => exact h.mul h'

theorem translate_mem_polynomials (hf : f ∈ polynomials ρ) (a : G) :
    (fun g => f (a * g)) ∈ polynomials ρ := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    convert (polynomials ρ).sum_mem (t := .univ) fun j _ =>
      (polynomials ρ).smul_mem (Algebra.subset_adjoin ⟨(j, i.2), rfl⟩) ((ρ a).val i.1 j)
    simp [Matrix.mul_apply]
  | algebraMap c => exact (polynomials ρ).algebraMap_mem c
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem h h'

variable (ρ)

theorem det_mem_polynomials (n m : ℕ) (P : Matrix (Fin N) (Fin N) k) :
    (fun g => (((ρ g).val ^ n - 1) ^ m + P).det) ∈ polynomials ρ := by
  let A : Matrix (Fin N) (Fin N) (polynomials ρ) :=
    .of fun i j => ⟨_, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩
  convert ((A ^ n - 1) ^ m + P.map (algebraMap _ _)).det.2 with g
  let ev := (Pi.evalRingHom _ g).comp (polynomials ρ).val.toRingHom
  refine Eq.trans ?_ (ev.map_det _).symm
  simp only [map_add, map_pow, map_sub, map_one]
  rfl

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

theorem exists_nhds_irreducible : ∃ U ∈ 𝓝 (1 : G), ∀ f ∈ polynomials ρ,
    (∃ g ∈ U, f g ≠ 0) → ∀ᵐ g ∂μ, g ∈ U → f g ≠ 0 := by
  have : IsNoetherianRing (polynomials ρ) :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  let Z (I : Ideal (polynomials ρ)) : Set G := {g | ∀ f ∈ I, f.1 g = 0}
  obtain ⟨I, hI, hmax⟩ := set_has_maximal_iff_noetherian.2 this {I | μ (Z I) ≠ 0}
    ⟨⊥, by simpa [Z, -Subtype.forall] using NeZero.ne μ⟩
  have closed : IsClosed (Z I) := by
    simp only [Z, Set.ofPred_forall]
    exact isClosed_biInter fun f _ =>
      isClosed_eq (continuous_of_mem_polynomials f.2) continuous_const
  have null (f) (hf : f ∈ polynomials ρ) (z) (hz : z ∈ Z I) (h : f z ≠ 0) :
      ∀ᵐ g ∂μ, g ∈ Z I → f g ≠ 0 := by
    have : μ (Z (I ⊔ .span {⟨f, hf⟩})) = 0 := by_contra fun h0 =>
      hmax _ h0 (left_lt_sup.2 fun le => h (hz _ (le (Ideal.mem_span_singleton_self _))))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with g hg hgI h0
    refine hg fun a ha => ?_
    obtain ⟨c, b, hb, rfl⟩ := Ideal.mem_span_singleton_sup.1 (sup_comm I _ ▸ ha)
    simp [h0, hgI b hb]
  have stable : ∀ᶠ a in 𝓝 (1 : G), ∀ z ∈ Z I, a * z ∈ Z I := by
    filter_upwards [eventually_nhds_one_measure_smul_sdiff_lt (μ := μ) closed.isCompact closed hI]
      with a ha z hz f hf
    by_contra h
    refine ha.not_ge (le_of_le_of_eq (measure_mono_ae ?_) (measure_preimage_mul μ a _))
    filter_upwards [null _ (translate_mem_polynomials f.2 a) z hz h] with g hg hgI
    exact ⟨Set.smul_mem_smul_set hgI, fun h => hg hgI (h f hf)⟩
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hI
  refine ⟨{g | z * g ∈ Z I}, ?_, fun f hf ⟨g, hg, h⟩ => ?_⟩
  · filter_upwards [((IsTopologicalGroup.continuous_conj z).tendsto' 1 1 (by simp)).eventually
      stable] with g hg
    simpa using hg z hz
  · simpa using (eventually_mul_left_iff μ z).2
      (null _ (translate_mem_polynomials hf z⁻¹) _ hg (by simpa))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.GoodPlaces
