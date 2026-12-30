import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.AdditiveCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open ArtinSoluble.Z.K
open scoped Classical
namespace ArtinAllFieldsLemmas.AdditiveCharacterOnIntegers

variable {K : Type} [Field K] [NumberField K]

theorem psi_eq_one_on_integralAdeles : (Ad.integralFiniteAdeles₈ K : Set (Af K)) ⊆ {x | psi K x = 1} :=
  Ad.of_dense Ad.denseRange_algebraMap Ad.isOpen_integral_finiteAdeles₂ (isClosed_eq Ad.continuous_psi continuous_const)
    fun a m => by
      obtain ⟨a, rfl⟩ := Ad.of_alg_mem m
      exact (Ad.psi_spec.2 _).trans (Ad.eQ_eq_one.2 ⟨_, Algebra.coe_trace_int a⟩)

theorem idem_mem (w : Pl K) (y : K) (h : Valued.v (algebraMap K (w.adicCompletion K) y) ≤ 1) :
    idem {w} * algebraMap K (Af K) y ∈ Ad.integralFiniteAdeles₈ K := fun v => by
  rw [Ad.val_eq, map_mul, Ad.ev_idem]
  split_ifs with m
  · obtain rfl := Set.mem_singleton_iff.1 m
    rw [one_mul, ← Ad.val_eq, Ad.val_alg, ← Ad.v_alg]
    exact h
  · simp

theorem eventually_one (w : Pl K) {x : w.adicCompletion K} (hx : x ∈ w.adicCompletionIntegers K) :
    ∀ᶠ y in (𝓝 x).comap (algebraMap K (w.adicCompletion K)),
      psi K (idem {w} * algebraMap K (Af K) y) = 1 := by
  have o : IsOpen {z : w.adicCompletion K | Valued.v z ≤ 1} := by
    have := (Ad.isClopen_v w (m := (1 : K)) one_ne_zero).2
    simpa using this
  filter_upwards [preimage_mem_comap (o.mem_nhds hx)] with y hy
  exact psi_eq_one_on_integralAdeles (idem_mem w y hy)

end ArtinAllFieldsLemmas.AdditiveCharacterOnIntegers

open ArtinAllFieldsLemmas.AdditiveCharacterOnIntegers in
theorem ArtinAllFieldsProofs.Z.X.headPsiCheck_holds : ArtinAllFieldsProofs.Z.X.HeadPsiCheck := by
  unfold ArtinAllFieldsProofs.Z.X.HeadPsiCheck
  intro K _ _ w x hx
  have : NeBot ((𝓝 x).comap (algebraMap K (w.adicCompletion K))) :=
    comap_neBot fun t ht => by
      obtain ⟨y, hy⟩ := (w.denseRange_algebraMap K).mem_nhds ht
      exact ⟨y, hy⟩
  exact (tendsto_const_nhds.congr' ((eventually_one w hx).mono fun _ h => h.symm)).limUnder_eq
