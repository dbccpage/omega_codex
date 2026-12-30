import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.OpenSubgroup

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime]

theorem mem_padicInertiaSubgroup_of_fixes_primeToPRootsOfUnity (σ : padicAbsGaloisGroup p) (h : ∀ a ∈ padicPrimeToPRootsOfUnity p, σ a = a) : σ ∈ padicInertiaSubgroup p := by
  have : Subgroup.zpowers σ ≤ (maxUnramified p).fixingSubgroup := by
    rw [← IntermediateField.le_iff_le, maxUnramified, IntermediateField.adjoin_le_iff]
    intro a ha
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro τ hτ
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
    have hs : σ ∈ MulAction.stabilizer (padicAbsGaloisGroup p) a := h a ha
    exact Subgroup.zpow_mem _ hs n
  exact this (Subgroup.mem_zpowers σ)

theorem isOpen_stabilizer_padicAlgCl (a : PadicAlgCl p) :
    IsOpen (MulAction.stabilizer (padicAbsGaloisGroup p) a : Set (padicAbsGaloisGroup p)) :=
  stabilizer_isOpen_of_isIntegral a

theorem exists_primeToP_primitiveRoot_stabilizer_subset {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K] (j : K →* padicAbsGaloisGroup p)
    (hj : Continuous j) (B : Set K) (hB : IsOpen B) (hI : ((padicInertiaSubgroup p).comap j : Set K) ⊆ B) :
    ∃ (M : ℕ) (ξ : PadicAlgCl p), 0 < M ∧ ¬ p ∣ M ∧ IsPrimitiveRoot ξ M ∧ ∀ σ : K, j σ ξ = ξ → σ ∈ B := by
  have hC : IsCompact Bᶜ := hB.isClosed_compl.isCompact
  let O : padicPrimeToPRootsOfUnity p → Set K := fun ζ => j ⁻¹' (MulAction.stabilizer (padicAbsGaloisGroup p) (ζ : PadicAlgCl p) : Set _)ᶜ
  have hO : ∀ ζ, IsOpen (O ζ) := fun ζ =>
    (Subgroup.isClosed_of_isOpen _ (isOpen_stabilizer_padicAlgCl (ζ : PadicAlgCl p))).isOpen_compl.preimage hj
  have hcov : Bᶜ ⊆ ⋃ ζ, O ζ := by
    intro σ hσ
    have hn : j σ ∉ padicInertiaSubgroup p := fun h => hσ (hI h)
    by_contra hc
    simp only [Set.mem_iUnion, not_exists] at hc
    refine hn (mem_padicInertiaSubgroup_of_fixes_primeToPRootsOfUnity _ fun a ha => ?_)
    have := hc ⟨a, ha⟩
    simpa [O] using this
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover O hO hcov
  choose m hm using fun ζ : padicPrimeToPRootsOfUnity p => ζ.2
  let M := ∏ ζ ∈ t, m ζ
  have hM0 : 0 < M := Finset.prod_pos fun ζ _ => (hm ζ).1
  have hpM : ¬ p ∣ M := by
    intro h
    obtain ⟨ζ, -, hζ⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (Fact.out : p.Prime)) _).mp h
    exact (hm ζ).2.1 hζ
  have : NeZero (M : ℚ_[p]) := ⟨by exact_mod_cast hM0.ne'⟩
  haveI : NeZero M := ⟨hM0.ne'⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) M
  refine ⟨M, ξ, hM0, hpM, hξ, fun σ hσ => ?_⟩
  by_contra hB'
  obtain ⟨ζ, hζt, hζ⟩ := Set.mem_iUnion₂.mp (ht hB')
  have h1 : (ζ : PadicAlgCl p) ^ M = 1 := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m hζt
    show (ζ : PadicAlgCl p) ^ (∏ ζ ∈ t, m ζ) = 1
    rw [hc, pow_mul, (hm ζ).2.2, one_pow]
  obtain ⟨i, -, hi⟩ := hξ.eq_pow_of_pow_eq_one h1
  apply hζ
  show j σ (ζ : PadicAlgCl p) = ζ
  rw [← hi, map_pow, hσ]

end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
