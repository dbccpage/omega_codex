import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open Subgroup Function
section
variable {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] [CompactSpace Γ'] {A : Set ℕ} {J' : Set Γ'}
theorem mem_primeSetResidualKernel_of_surjective₂ (ρ : Γ' →* Γ) (c : Continuous ρ) (s : Surjective ρ) (k : ∀ U : Subgroup Γ', U.Normal → IsOpen (U : Set Γ') → J' ⊆ U → ρ.ker ≤ U) {t : Γ'} (m : ρ t ∈ primeSetResidualKernel A ({1} : Set Γ)) : t ∈ primeSetResidualKernel A J' :=
  mem_sInf.2 fun U ⟨n, o, b, d⟩ => by
    have kU := k U n o d
    have := U.quotient_finite_of_isOpen o
    have fi : U.FiniteIndex := finiteIndex_of_finite_quotient
    have : (U.map ρ).FiniteIndex := ⟨by rw [index_map_eq _ s kU]; exact fi.index_ne_zero⟩
    have cl : IsClosed ((U.map ρ : Subgroup Γ) : Set Γ) := by
      rw [coe_map]
      exact ((U.isClosed_of_isOpen o).isCompact.image c).isClosed
    obtain ⟨u, hu, e⟩ := mem_sInf.1 m (U.map ρ) ⟨n.map ρ s, isOpen_of_isClosed_of_finiteIndex _ cl, fun q a v => b q a (by rwa [index_map_eq _ s kU] at v), Set.singleton_subset_iff.2 (one_mem _)⟩
    have : u⁻¹ * t ∈ U := kU (by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel])
    simpa using U.mul_mem hu this
end
theorem eq_one_of_mem_primeSetResidualKernel₂ {l : ℕ} (hl : l.Prime) {Y : Type} [Group Y] [TopologicalSpace Y] [Pf Y] (pro : ∀ U : OpenSubgroup Y, ∃ e, U.toSubgroup.index = l ^ e) {y : Y} (m : y ∈ primeSetResidualKernel {l} ({1} : Set Y)) : y = 1 := by
  by_contra n
  obtain ⟨O, oo, no, le⟩ := SO.V.exists_open_normal_subset₂ (W := {y}ᶜ) isOpen_compl_singleton (by simpa [eq_comm] using n)
  obtain ⟨e, he⟩ := pro ⟨O, oo⟩
  exact le (mem_sInf.1 m O ⟨no, oo, fun q a v => (Nat.prime_dvd_prime_iff_eq a hl).1 (a.dvd_of_dvd_pow (he ▸ v)), Set.singleton_subset_iff.2 (one_mem _)⟩) rfl
theorem exists_algHom_eq_of_isAlgebraic {k κ Ω : Type} [Field k] [Field κ] [Field Ω] [Algebra k κ] [Algebra k Ω] [IsAlgClosed κ] (θ : κ →ₐ[k] Ω) {x : Ω} (h : IsAlgebraic k x) : ∃ y, θ y = x := by
  have : IsAlgClosed θ.fieldRange := IsAlgClosed.of_ringEquiv κ _ (AlgEquiv.ofInjectiveField θ).toRingEquiv
  have hi : IsIntegral θ.fieldRange x := (h.tower_top _).isIntegral
  obtain ⟨⟨_, y, rfl⟩, e⟩ := minpoly.mem_range_of_degree_eq_one θ.fieldRange x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hi))
  exact ⟨y, e⟩
theorem exists_quotient_extension_of_surjective {k κ P' E' Y : Type} [Field k] [Field κ] [Algebra k κ] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] [Group Y] [TopologicalSpace Y] [Pf Y] {j' : P' →* E'} {π' : E' →* (κ ≃ₐ[k] κ)}
    (xt : IsGaloisExtensionByGroup j' π') (q : P' →* Y) (qc : Continuous q) (qs : Surjective q) (nm : (q.ker.map j').Normal) :
    ∃ (E'' : Type) (_ : Group E'') (_ : TopologicalSpace E'') (_ : Pf E'') (j'' : Y →* E'') (π'' : E'' →* (κ ≃ₐ[k] κ)) (φ : E' →* E''), IsGaloisExtensionByGroup j'' π'' ∧ Continuous φ ∧ Surjective φ ∧ (∀ y, φ (j' y) = j'' (q y)) ∧
      (∀ e, π'' (φ e) = π' e) ∧ φ.ker = q.ker.map j' := by
  have cK : IsClosed (q.ker : Set P') := isClosed_singleton.preimage qc
  have cM : IsClosed ((q.ker.map j' : Subgroup E') : Set E') := by
    rw [coe_map]
    exact (cK.isCompact.image xt.1).isClosed
  have pE : Pf (E' ⧸ q.ker.map j') := SO.V.profinite_quo _ cM
  let φ : E' →* E' ⧸ q.ker.map j' := QuotientGroup.mk' _
  let ε := QuotientGroup.quotientKerEquivOfSurjective q qs
  let jq : P' ⧸ q.ker →* E' ⧸ q.ker.map j' := QuotientGroup.map _ _ j' fun x hx => ⟨x, hx, rfl⟩
  let j'' : Y →* E' ⧸ q.ker.map j' := jq.comp ε.symm.toMonoidHom
  have h1 : ∀ y, φ (j' y) = j'' (q y) := fun y => by
    have : ε.symm (q y) = (y : P' ⧸ q.ker) := ε.symm_apply_eq.2 rfl
    show _ = jq (ε.symm (q y))
    rw [this]
    rfl
  have jc : Continuous j'' := (qc.isClosedMap.isQuotientMap qc qs).continuous_iff.2 ((continuous_quot_mk.comp xt.1).congr h1)
  have ji : Injective j'' := (injective_iff_map_eq_one j'').2 fun y hy => by
    obtain ⟨x, rfl⟩ := qs y
    rw [← h1] at hy
    obtain ⟨n, hn, e⟩ := (QuotientGroup.eq_one_iff (j' x)).1 hy
    exact xt.2.1 e ▸ hn
  let π'' : E' ⧸ q.ker.map j' →* (κ ≃ₐ[k] κ) := QuotientGroup.lift _ π' (by
    rintro _ ⟨x, -, rfl⟩
    exact xt.2.2.2.2.ge ⟨x, rfl⟩)
  have πc : Continuous π'' := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 xt.2.2.1
  refine ⟨_, inferInstance, inferInstance, pE, j'', π'', φ, ⟨jc, ji, πc, fun s => ?_, ?_⟩, continuous_quot_mk, QuotientGroup.mk_surjective, h1, fun _ => rfl, QuotientGroup.ker_mk' _⟩
  · obtain ⟨e, rfl⟩ := xt.2.2.2.1 s
    exact ⟨φ e, rfl⟩
  · ext e'
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective e'
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := xt.2.2.2.2.le (show π' e = 1 from h)
      exact ⟨q x, (h1 x).symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := qs y
      rw [MonoidHom.mem_ker, ← hy, ← h1]
      exact xt.2.2.2.2.ge ⟨x, rfl⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
