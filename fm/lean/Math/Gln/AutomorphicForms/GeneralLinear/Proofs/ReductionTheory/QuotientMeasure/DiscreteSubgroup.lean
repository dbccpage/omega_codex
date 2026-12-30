import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicQuotientMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem count (k : Type) [Field k] [NumberField k] (n p : ℕ) : Countable {γ : GL (Fin n) k // IsUnipotentFromRow p γ} := by
  have : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  have : Countable (Matrix (Fin n) (Fin n) k) := (inferInstance : Countable (Fin n → Fin n → k))
  have : Countable (GL (Fin n) k) := Units.val_injective.countable
  infer_instance

def subgroupQs (R : Type) [CommRing R] (n p : ℕ) (hM : MatApi R n) : Subgroup (GL (Fin n) R) where
  carrier := {γ | IsUnipotentFromRow p γ}
  one_mem' := (hM.qs p).1
  mul_mem' := fun ha hb => (hM.qs p).2.1 _ _ ha hb
  inv_mem' := fun ha => (hM.qs p).2.2 _ ha

theorem mem_map_closure_mirabolic_iff {k : Type} [Field k] [NumberField k] {n : ℕ} (p : ℕ) (hM : MatApi k n) (x : G k n) :
    x ∈ (Subgroup.closure {γ : GL (Fin n) k | IsUnipotentFromRow p γ}).map rat ↔ ∃ γ : GL (Fin n) k, IsUnipotentFromRow p γ ∧ (rat γ : G k n) = x := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, (Subgroup.closure_le (subgroupQs k n p hM)).2 (fun _ h => h) hγ, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, Subgroup.subset_closure hγ, rfl⟩

theorem rat_val {k : Type} [Field k] [NumberField k] {n : ℕ} (γ : GL (Fin n) k) (a b : Fin n) :
    (rat γ : G k n).val a b = algebraMap k (Ad k) (γ.val a b) := rfl

theorem alg_inj (hsa : St_sa) (k : Type) [Field k] [NumberField k] : Function.Injective (algebraMap k (Ad k)) := by
  intro x y h
  obtain ⟨ξ, h1, h2⟩ := (hsa k).1 0
  have := h2 (ξ + x - y) (by show algebraMap k (Ad k) (ξ + x - y) + 0 ∈ D0 k; rw [map_sub, map_add, h]; simpa using h1)
  linear_combination this

theorem rat_inj (hsa : St_sa) {k : Type} [Field k] [NumberField k] {n : ℕ} : Function.Injective (rat : GL (Fin n) k → G k n) := by
  intro x y h
  apply Units.ext
  ext a b
  have := congrArg (fun g : G k n => g.val a b) h
  simp only [rat_val] at this
  exact alg_inj hsa k this

theorem disc (hsa : St_sa) (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] :
    ∃ V ∈ 𝓝 (0 : Ad k), ∀ ξ : k, algebraMap k (Ad k) ξ ∈ V → algebraMap k (Ad k) ξ = 0 := by
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (0 : Ad k)
  have hfin := (hsa k).2.2.2.2.2 K hKc
  let F : Set (Ad k) := (algebraMap k (Ad k)) '' {ξ | algebraMap k _ ξ ∈ K} \ {0}
  have hF : F.Finite := (hfin.image _).subset Set.sdiff_subset
  refine ⟨K ∩ Fᶜ, Filter.inter_mem hK (hF.isClosed.isOpen_compl.mem_nhds ?_), ?_⟩
  · simp [F]
  · rintro ξ ⟨h1, h2⟩
    by_contra hne
    exact h2 ⟨⟨ξ, h1, rfl⟩, hne⟩

theorem nbhd (hsa : St_sa) (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n p : ℕ) (hM : MatApi k n) :
    ∃ U ∈ 𝓝 (1 : G k n), ∀ γ ∈ (Subgroup.closure {γ : GL (Fin n) k | IsUnipotentFromRow p γ}).map rat, γ ∈ U → γ = 1 := by
  obtain ⟨V, hV, hVk⟩ := disc hsa k
  refine ⟨{g : G k n | ∀ a b, g.val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b ∈ V}, ?_, ?_⟩
  · refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    have hc : Continuous fun g : G k n => g.val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b :=
      (Units.continuous_val.matrix_elem a b).sub continuous_const
    have h0 : (1 : G k n).val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b = 0 := by
      simp only [Units.val_one, sub_self]
    exact hc.continuousAt.preimage_mem_nhds (h0 ▸ hV)
  · intro x hx hU
    obtain ⟨γ, -, rfl⟩ := (mem_map_closure_mirabolic_iff p hM x).1 hx
    apply Units.ext
    ext a b
    have h := hU a b
    have e : (rat γ : G k n).val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b =
        algebraMap k (Ad k) (γ.val a b - (1 : Matrix (Fin n) (Fin n) k) a b) := by
      rw [rat_val, map_sub, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [e] at h
    have := hVk _ h
    rw [← e, sub_eq_zero] at this
    simpa using this
