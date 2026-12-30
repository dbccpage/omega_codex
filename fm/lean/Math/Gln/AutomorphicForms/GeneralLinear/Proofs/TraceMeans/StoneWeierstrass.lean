import Gln.AutomorphicForms.GeneralLinear.Proofs.TraceMeans.SpanOfLimits

open Filter Topology Complex
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.TraceMeansStoneWeierstrass

variable {r : ℕ} {K : Set (Fin r → ℂ)}

def co (K : Set (Fin r → ℂ)) (i : Fin r) : C(K, ℂ) := ⟨fun p => p.1 i, (continuous_apply i).comp continuous_subtype_val⟩

def mono (K : Set (Fin r → ℂ)) (e e' : Fin r → ℕ) : C(K, ℂ) :=
  ∏ i, co K i ^ e i * star (co K i) ^ e' i

lemma mono_apply (e e' : Fin r → ℕ) (p : K) :
    mono K e e' p = ∏ i, p.1 i ^ e i * conj (p.1 i) ^ e' i := by
  simp [mono, co, ContinuousMap.prod_apply]

lemma mono_mul (e e' d d' : Fin r → ℕ) :
    mono K e e' * mono K d d' = mono K (e + d) (e' + d') := by
  simp only [mono, ← Finset.prod_mul_distrib, Pi.add_apply, pow_add]
  exact Finset.prod_congr rfl fun i _ => by ring

lemma mono_co (i : Fin r) : co K i = mono K (Pi.single i 1) 0 := by
  ext p
  rw [mono_apply, Finset.prod_eq_single i]
  · simp [co]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

lemma star_co_eq_mono_single (i : Fin r) : star (co K i) = mono K 0 (Pi.single i 1) := by
  ext p
  rw [mono_apply, Finset.prod_eq_single i]
  · simp [co]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

lemma clo (f : C(K, ℂ))
    (hf : f ∈ Submonoid.closure (Set.range (co K) ∪ star (Set.range (co K)))) :
    ∃ e e', f = mono K e e' := by
  induction hf using Submonoid.closure_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩ | hg
    · exact ⟨_, _, mono_co i⟩
    · obtain ⟨i, hi⟩ := hg
      refine ⟨0, Pi.single i 1, ?_⟩
      rw [← star_co_eq_mono_single i, hi, star_star]
  | one => exact ⟨0, 0, by simp [mono]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨e, e', rfl⟩ := hf
    obtain ⟨d, d', rfl⟩ := hg
    exact ⟨_, _, mono_mul e e' d d'⟩

lemma dense [CompactSpace K] (f : C(K, ℂ)) :
    f ∈ closure ((Submodule.span ℂ (Set.range fun q : (Fin r → ℕ) × (Fin r → ℕ) => mono K q.1 q.2) :
      Submodule ℂ C(K, ℂ)) : Set C(K, ℂ)) := by
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (StarAlgebra.adjoin ℂ (Set.range (co K))) (by
      intro p q hpq
      have : ∃ i, p.1 i ≠ q.1 i := by
        by_contra hh
        push Not at hh
        exact hpq (Subtype.ext (funext hh))
      obtain ⟨i, hi⟩ := this
      exact ⟨_, ⟨co K i, StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩, rfl⟩, hi⟩)
  have hf : f ∈ (StarAlgebra.adjoin ℂ (Set.range (co K))).topologicalClosure := by
    rw [h]; trivial
  have hf' : f ∈ closure ((StarAlgebra.adjoin ℂ (Set.range (co K)) : StarSubalgebra ℂ C(K, ℂ)) :
      Set C(K, ℂ)) := hf
  refine closure_mono ?_ hf'
  intro g hg
  have hg' : g ∈ Algebra.adjoin ℂ (Set.range (co K) ∪ star (Set.range (co K))) := by
    rw [← StarAlgebra.adjoin_toSubalgebra]; exact hg
  have hg2 : g ∈ Subalgebra.toSubmodule
      (Algebra.adjoin ℂ (Set.range (co K) ∪ star (Set.range (co K)))) := hg'
  rw [Algebra.adjoin_eq_span] at hg2
  refine Submodule.span_mono ?_ hg2
  intro m hm
  obtain ⟨e, e', rfl⟩ := clo m hm
  exact ⟨(e, e'), rfl⟩

theorem main : GeneralLinearForms.TraceMeans.WeightedSumsLimitCriterion := by
  intro ι α l r x w R hx hw hm φ hφ
  have : CompactSpace (Metric.closedBall (0 : Fin r → ℂ) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  let y : ι → Metric.closedBall (0 : Fin r → ℂ) R :=
    fun v => ⟨x v, by simpa using hx v⟩
  have hmono : ∀ e e', P y w l (mono _ e e') := by
    intro e e'
    obtain ⟨c, hc⟩ := hm e e'
    refine ⟨c, hc.congr fun σ => ?_⟩
    unfold L
    exact tsum_congr fun v => by rw [mono_apply]
  have h1 : P y w l 1 := by
    have := hmono 0 0
    simpa [mono] using this
  obtain ⟨c, hc⟩ := core y w l hw _ h1 (fun g hg => P_span y w l hw _ (by
    rintro _ ⟨q, rfl⟩; exact hmono q.1 q.2) g hg)
    (⟨fun p => φ p.1, hφ.comp continuous_subtype_val⟩ : C(Metric.closedBall (0 : Fin r → ℂ) R, ℂ)) (dense _)
  exact ⟨c, hc⟩

end GeneralLinearForms.Proofs₂.TraceMeansStoneWeierstrass
