import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.LatticeCosets
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6pull
open ArtinGalois.Z

theorem per_nhds {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] (ψ : G → ℂ)
    (h1 : IsLocallyConstant ψ) (h2 : HasCompactSupport ψ) : {v : G | ∀ y, ψ (y + v) = ψ y} ∈ 𝓝 (0 : G) := by
  set C := tsupport ψ
  have hP : ∀ y ∈ C, ∀ᶠ z : G × G in 𝓝 ((0 : G), y), ψ (z.2 + z.1) = ψ z.2 := by
    intro y _
    have hy : {x | ψ x = ψ y} ∈ 𝓝 y := (h1.isOpen_fiber _).mem_nhds rfl
    have t1 : Tendsto (fun z : G × G => z.2 + z.1) (𝓝 ((0 : G), y)) (𝓝 (y + 0)) :=
      (continuous_snd.add continuous_fst).tendsto ((0 : G), y)
    rw [add_zero] at t1
    have t2 : Tendsto (fun z : G × G => z.2) (𝓝 ((0 : G), y)) (𝓝 y) := continuous_snd.tendsto _
    filter_upwards [t1 hy, t2 hy] with z hz1 hz2
    exact hz1.trans hz2.symm
  have e1 := IsCompact.eventually_forall_of_forall_eventually (P := fun v y => ψ (y + v) = ψ y) h2 hP
  have e2 : ∀ᶠ v in 𝓝 (0 : G), ∀ y ∈ C, ψ (y + -v) = ψ y := by
    have : Tendsto (fun v : G => -v) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0 : G))
    exact this.eventually e1
  filter_upwards [e1, e2] with v hv1 hv2 y
  by_cases hy : y ∈ C
  · exact hv1 y hy
  · by_cases hyv : y + v ∈ C
    · have := hv2 (y + v) hyv
      rw [add_neg_cancel_right] at this
      exact this.symm
    · rw [image_eq_zero_of_notMem_tsupport hyv, image_eq_zero_of_notMem_tsupport hy]

variable {K : Type} [Field K] [NumberField K]

def IntegralFiniteAdeles₆ : AddSubgroup (FiniteAdeles₈ K) where
  carrier := {x | ∀ v : HeightOneSpectrum (𝓞 K), x v ∈ v.adicCompletionIntegers K}
  zero_mem' := fun v => (v.adicCompletionIntegers K).zero_mem
  add_mem' := fun hx hy v => add_mem (hx v) (hy v)
  neg_mem' := fun hx v => neg_mem (hx v)

theorem alg_int (x : 𝓞 K) : algebraMap (𝓞 K) (FiniteAdeles₈ K) x ∈ (IntegralFiniteAdeles₆ : AddSubgroup (FiniteAdeles₈ K)) := by
  intro v
  show ((algebraMap (𝓞 K) K x : K) : v.adicCompletion K) ∈ v.adicCompletionIntegers K
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact v.valuation_le_one x

theorem int_of (x : K) (h : algebraMap K (FiniteAdeles₈ K) x ∈ (IntegralFiniteAdeles₆ : AddSubgroup (FiniteAdeles₈ K))) : ∃ y : 𝓞 K, algebraMap (𝓞 K) K y = x := by
  have := HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun v => by
    have hv := h v
    rw [FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hv
    exact hv
  exact this

variable (K) in
def OhM (N : ℕ) : AddSubgroup (Matrix (Fin N) (Fin N) (FiniteAdeles₈ K)) where
  carrier := {m | ∀ i j, m i j ∈ (IntegralFiniteAdeles₆ : AddSubgroup (FiniteAdeles₈ K))}
  zero_mem' := fun _ _ => (IntegralFiniteAdeles₆ : AddSubgroup (FiniteAdeles₈ K)).zero_mem
  add_mem' := fun hx hy i j => (IntegralFiniteAdeles₆ : AddSubgroup (FiniteAdeles₈ K)).add_mem (hx i j) (hy i j)
  neg_mem' := fun hx i j => (IntegralFiniteAdeles₆ : AddSubgroup (FiniteAdeles₈ K)).neg_mem (hx i j)

theorem isOpen_and_isCompact_ohM (N : ℕ) : IsOpen (OhM K N : Set (Matrix (Fin N) (Fin N) (FiniteAdeles₈ K))) ∧
    IsCompact (OhM K N : Set (Matrix (Fin N) (Fin N) (FiniteAdeles₈ K))) := by
  have h := ArtinGaloisProofs.LevelSubgroupCompactOpen.mat_pi (N := Fin N) (A := FiniteAdeles₈ K)
    (fun _ _ => {x : FiniteAdeles₈ K | ∀ v : HeightOneSpectrum (𝓞 K), x v ∈ v.adicCompletionIntegers K})
    (fun _ _ => ArtinGaloisProofs.LevelSubgroupCompactOpen.integralFiniteAdeles_isOpen_and_isCompact.1) (fun _ _ => ArtinGaloisProofs.LevelSubgroupCompactOpen.integralFiniteAdeles_isOpen_and_isCompact.2)
  exact h

end ArtinGaloisProofs.z6pull
