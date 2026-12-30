import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.JointEigenvectorsBasic
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport

theorem joint {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {ι κ : Type} [Fintype ι] [Finite κ]
    (V : κ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)] [∀ n, FiniteDimensional K (V n)]
    (T : ∀ n, ι → Module.End K (V n)) (comm : ∀ n a b, Commute (T n a) (T n b)) (t : ι → K) :
    (∃ n, ∃ v : V n, v ≠ 0 ∧ ∀ a, T n a v = t a • v) ↔
      ∀ c : ι → ℤ, ∃ n, ¬ Function.Bijective (∑ a, (c a : K) • (T n a - t a • (1 : Module.End K (V n)))) := by
  classical
  constructor
  · rintro ⟨n, v, hv, hT⟩ c
    refine ⟨n, fun hb => hv (hb.1 ?_)⟩
    simp [hT]
  · intro h
    by_contra hne
    push Not at hne
    have hfin : ∀ n, Set.Finite (Set.pi Set.univ fun a => {μ : K | Module.End.HasEigenvalue (T n a) μ}) :=
      fun n => Set.Finite.pi fun a => Module.End.finite_hasEigenvalue (T n a)
    let S : Finset (ι → K) :=
      ((Set.finite_iUnion hfin).toFinset.image fun μ a => μ a - t a).filter (· ≠ 0)
    obtain ⟨c, hc⟩ := Joint.exists_int S fun μ hμ => (Finset.mem_filter.mp hμ).2
    obtain ⟨n, hn⟩ := h c
    let L : Module.End K (V n) := ∑ a, (c a : K) • (T n a - t a • (1 : Module.End K (V n)))
    have hn' : ¬ Function.Bijective L := by
      simpa only [L, LinearMap.coe_sum] using hn
    have hker : LinearMap.ker L ≠ ⊥ := fun hbot => hn'
      ⟨LinearMap.ker_eq_bot.mp hbot, LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hbot)⟩
    have hL : ∀ b, Commute (T n b) L := fun b =>
      Commute.sum_right _ _ _ fun a _ =>
        (((comm n b a).sub_right ((Commute.one_right _).smul_right _))).smul_right _
    obtain ⟨W, hWL, hW, -, hev⟩ := Joint.exists_eig (T n) (comm n) (LinearMap.ker L) hker
      (fun b v hv => by
        have h' := LinearMap.congr_fun (hL b).eq v
        simp only [Module.End.mul_apply] at h'
        rw [LinearMap.mem_ker] at hv ⊢
        rw [← h', hv, map_zero]) Finset.univ
    choose μ hμ using fun a => hev a (Finset.mem_univ a)
    obtain ⟨v, hvW, hv⟩ := (Submodule.ne_bot_iff W).mp hW
    obtain ⟨a, ha⟩ := hne n v hv
    have hmem : (fun a => μ a - t a) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨μ, ?_, rfl⟩, fun h0 => ha ?_⟩
      · rw [Set.Finite.mem_toFinset]
        exact Set.mem_iUnion.mpr ⟨n, fun b _ => Module.End.hasEigenvalue_of_hasEigenvector
          (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hμ b v hvW), hv⟩)⟩
      · rw [hμ a v hvW, sub_eq_zero.mp (congrFun h0 a)]
    refine hc _ hmem ((smul_eq_zero.mp ?_).resolve_right hv)
    have h0 : L v = 0 := hWL hvW
    rw [← h0, Finset.sum_smul]
    simp [L, LinearMap.sum_apply, hμ _ v hvW, mul_smul, sub_smul, smul_sub]

end ArtinAllFieldsProofs.InducedTowerSupport
