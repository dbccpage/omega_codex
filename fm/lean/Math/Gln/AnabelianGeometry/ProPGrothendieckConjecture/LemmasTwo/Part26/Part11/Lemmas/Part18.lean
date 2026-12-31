import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open Subgroup Function
theorem exists_lift_ker_eq_primeSetResidualKernel {l : ℕ} (hl : l.Prime) {O P' Y : Type} [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O] [Group P'] [TopologicalSpace P'] [Pf P'] [Group Y] [TopologicalSpace Y] [Pf Y]
    (pro : ∀ U : OpenSubgroup Y, ∃ e, U.toSubgroup.index = l ^ e) {J : Set O} (r : O →* P') (rc : Continuous r) (rs : Surjective r) (rk : (r.ker : Set O) = _root_.closure (Subgroup.closure J : Set O)) (q : O →* Y) (qc : Continuous q)
    (qs : Surjective q) (qk : q.ker = primeSetResidualKernel {l} J) : ∃ q' : P' →* Y, Continuous q' ∧ Surjective q' ∧ (∀ u, q' (r u) = q u) ∧ q'.ker = primeSetResidualKernel {l} ({1} : Set P') := by
  have JK : J ⊆ q.ker := fun u hu => by
    rw [qk]
    exact mem_sInf.2 fun U h => h.2.2.2 hu
  have le : r.ker ≤ q.ker := SetLike.coe_subset_coe.1 (by
    rw [rk]
    exact closure_minimal (SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 JK)) (isClosed_singleton.preimage qc))
  let ε := QuotientGroup.quotientKerEquivOfSurjective r rs
  let q' : P' →* Y := (QuotientGroup.lift r.ker q fun x hx => le hx).comp ε.symm.toMonoidHom
  have h : ∀ u, q' (r u) = q u := fun u => by
    have : ε.symm (r u) = (u : O ⧸ r.ker) := ε.symm_apply_eq.2 rfl
    exact (congrArg (QuotientGroup.lift r.ker q fun x hx => le hx) this).trans rfl
  have c' : Continuous q' := (rc.isClosedMap.isQuotientMap rc rs).continuous_iff.2 (qc.congr fun u => (h u).symm)
  refine ⟨q', c', fun y => let ⟨u, e⟩ := qs y; ⟨r u, (h u).trans e⟩, h, ?_⟩
  ext x
  obtain ⟨u, rfl⟩ := rs x
  rw [MonoidHom.mem_ker, h]
  constructor
  · intro e
    refine klA r rc (fun w hw => ?_) (by rw [← qk]; exact e)
    have : w ∈ (r.ker : Set O) := by
      rw [rk]
      exact subset_closure (Subgroup.subset_closure hw)
    exact this
  · intro m
    rw [← h]
    exact eq_one_of_mem_primeSetResidualKernel₂ hl pro (klA q' c' (fun w hw => by simp [Set.mem_singleton_iff.1 hw]) m)
theorem complete_curve_group_quotient {l p₀ : ℕ} [Fact l.Prime] {k κ P' E' Y E'' : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosed κ] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Group Y] [Group E'']
    [TopologicalSpace E''] {j' : P' →* E'} {π' : E' →* (κ ≃ₐ[k] κ)} (xt : IsGaloisExtensionByGroup j' π') (gm : SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p₀ Set.univ {{1}} j' π') (q : P' →* Y) (kq : q.ker = primeSetResidualKernel {l} ({1} : Set P')) {j'' : Y →* E''} {π'' : E'' →* (κ ≃ₐ[k] κ)}
    {φ : E' →* E''} (φc : Continuous φ) (φs : Surjective φ) (h1 : ∀ y, φ (j' y) = j'' (q y)) (h2 : ∀ e, π'' (φ e) = π' e) (h3 : φ.ker = q.ker.map j') : SurfaceActionLimitTower.IsCompleteCurveGroup₂ l π'' := by
  obtain ⟨Ω, _, _, _, M, C, θ, h, i, ⟨cv, hc, hs, hk, -, hI⟩, ic, is, ij, iθ⟩ := gm
  have : Algebra.IsAlgebraic M Ω := cv.2.2.2.1
  have := compactSpace_Ge M
  have in1 : klJ M ∅ ⊆ h ⁻¹' {1} := fun s ⟨V, a, _, c⟩ => by
    have : h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} ∈ ({{1}} : Set (Set P')) := by
      rw [hI]
      exact ⟨V, a, rfl⟩
    rw [Set.mem_singleton_iff] at this
    exact this ▸ Set.mem_image_of_mem h c
  have kU : ∀ U : Subgroup (Ge M), U.Normal → IsOpen (U : Set (Ge M)) → klJ M ∅ ⊆ U → h.ker ≤ U := fun U n o d => by
    rw [hk]
    exact sInf_le ⟨n, o, fun _ _ _ => trivial, fun V a _ s c => d ⟨V, a, Set.notMem_empty _, c⟩⟩
  have key : ∀ s : Ge M, q (h s) = 1 ↔ s ∈ MaxProPUnramifiedKernel M ∅ l := fun s => by
    rw [klP, ← MonoidHom.mem_ker, kq]
    exact ⟨mem_primeSetResidualKernel_of_surjective₂ h hc hs kU, klA h hc in1⟩
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, M, θ, φ.comp i, ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, Set.finite_empty⟩, φc.comp ic, φs.comp is, ?_, fun s y => by rw [MonoidHom.comp_apply, h2, iθ]⟩
  ext s
  constructor
  · intro hs'
    obtain ⟨x, hx, e⟩ := h3.le (show i s ∈ φ.ker from hs')
    have p1 : π' (i s) = 1 := e ▸ xt.2.2.2.2.ge ⟨x, rfl⟩
    have mG : s ∈ Ge M := (mem_fixingSubgroup_iff _).2 fun z hz => by
      obtain ⟨y, rfl⟩ := exists_algHom_eq_of_isAlgebraic θ hz
      have := iθ s y
      rw [p1] at this
      exact this.symm
    refine ⟨⟨s, mG⟩, (key _).1 ?_, rfl⟩
    rw [xt.2.1 ((ij ⟨s, mG⟩).trans e.symm)]
    exact hx
  · rintro ⟨s', m, rfl⟩
    show φ (i s'.1) = 1
    rw [← ij, h1, (key s').2 m, map_one]
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
