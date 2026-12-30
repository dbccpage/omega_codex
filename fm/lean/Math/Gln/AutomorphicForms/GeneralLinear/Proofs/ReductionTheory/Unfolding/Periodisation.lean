import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι]

theorem rationalVector_add₆ (ξ η : ι → k) : ra (ξ + η) = ra ξ + ra η := by
  funext i; simp [ra]

theorem ra_injective : Function.Injective (ra : (ι → k) → ι → Ad k) := by
  intro a b h
  funext i
  have : Nontrivial (Ad k) := (pinf (k := k)).domain_nontrivial
  exact (algebraMap k (Ad k)).injective (congrFun h i)

theorem rationalVector_dotProduct₂ (ξ η : ι → k) : ra ξ ⬝ᵥ ra η = algebraMap k (Ad k) (ξ ⬝ᵥ η) := by
  simp [ra, dotProduct, map_sum]

instance cnt : Countable k := (Module.finBasis ℚ k).equivFun.toEquiv.countable_iff.mpr inferInstance

theorem finite_rationalVector_mem_compact (hsa : St_sa) (K : Set (ι → Ad k)) (hK : IsCompact K) : {ξ : ι → k | ra ξ ∈ K}.Finite := by
  have h1 : ∀ i : ι, {x : k | algebraMap k (Ad k) x ∈ (fun y : ι → Ad k => y i) '' K}.Finite := fun i =>
    (hsa k).2.2.2.2.2 _ (hK.image (continuous_apply i))
  refine (Set.Finite.pi' h1).subset ?_
  intro ξ hξ i
  exact ⟨ra ξ, hξ, rfl⟩

theorem exists_finset_translates_eq_zero_on_compact (hsa : St_sa) (H : (ι → Ad k) → ℂ) (hc : HasCompactSupport H) (V : Set (ι → Ad k)) (hV : IsCompact V) :
    ∃ T : Finset (ι → k), ∀ x ∈ V, ∀ ξ ∉ T, H (ra ξ + x) = 0 := by
  have hf := finite_rationalVector_mem_compact hsa (tsupport H + -V) (IsCompact.add (show IsCompact (tsupport H) from hc) hV.neg)
  refine ⟨hf.toFinset, fun x hx ξ hξ => ?_⟩
  by_contra h0
  apply hξ
  rw [Set.Finite.mem_toFinset]
  refine ⟨ra ξ + x, subset_tsupport _ h0, -x, Set.neg_mem_neg.mpr hx, ?_⟩
  simp

def Periodisation (H : (ι → Ad k) → ℂ) (x : ι → Ad k) : ℂ := ∑' ξ : ι → k, H (ra ξ + x)

theorem Ps_per (H : (ι → Ad k) → ℂ) : Per (Periodisation H) := by
  intro η x
  unfold Periodisation
  rw [← (Equiv.addRight η).tsum_eq fun ζ => H (ra ζ + x)]
  refine tsum_congr fun ξ => ?_
  simp [rationalVector_add₆, add_assoc]

theorem Ps_cont [AdeleTopologyProperties k] (hsa : St_sa) (H : (ι → Ad k) → ℂ) (h : Continuous H) (hc : HasCompactSupport H) : Continuous (Periodisation H) := by
  rw [continuous_iff_continuousAt]
  intro x0
  obtain ⟨V, hV, hx0⟩ := exists_compact_mem_nhds x0
  obtain ⟨T, hT⟩ := exists_finset_translates_eq_zero_on_compact hsa H hc V hV
  have e : Periodisation H =ᶠ[𝓝 x0] fun x => ∑ ξ ∈ T, H (ra ξ + x) := by
    filter_upwards [hx0] with x hx
    exact tsum_eq_sum fun ξ hξ => hT x hx ξ hξ
  refine ContinuousAt.congr ?_ e.symm
  exact (continuous_finsetSum _ fun ξ _ => h.comp (continuous_const.add continuous_id)).continuousAt

def eqv : (ι → k) ≃ (AddSubgroup.pi Set.univ fun _ : ι => AdeleRing.principalSubgroup (𝓞 k) k) :=
  Equiv.ofBijective (fun ξ => ⟨ra ξ, (AddSubgroup.mem_pi Set.univ).mpr fun i _ => ⟨ξ i, rfl⟩⟩) (by
    constructor
    · intro a b hab
      exact ra_injective (congrArg Subtype.val hab)
    · rintro ⟨y, hy⟩
      have := fun i => (AddSubgroup.mem_pi Set.univ).mp hy i (Set.mem_univ _)
      choose ξ hξ using this
      exact ⟨ξ, Subtype.ext (funext hξ)⟩)

theorem unfold [AdeleTopologyProperties k] (ha : St_avg) (H : (ι → Ad k) → ℂ) (h : Continuous H) (hc : HasCompactSupport H) :
    ∫ x, H x ∂muP k ι = ∑' ξ : ι → k, ∫ x in Set.univ.pi fun _ => D0 k, H (ra ξ + x) ∂muP k ι := by
  have A := ha k ι
  have := A.haar
  have : Countable (AddSubgroup.pi Set.univ fun _ : ι => AdeleRing.principalSubgroup (𝓞 k) k) := eqv.symm.countable_iff.mpr inferInstance
  rw [A.dom.integral_eq_tsum'' H (h.integrable_of_hasCompactSupport hc), ← eqv.tsum_eq]
  rfl

end GeneralLinearForms.Proofs₂.PoissonUnfolding
