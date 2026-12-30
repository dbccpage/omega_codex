import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FreeProPActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.ProductDecomposition

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open ProPGrothendieck.SurfaceGroupOuterActions.B (iteratedDifference_add₄ iteratedDifference_zero₅ iteratedDifference_smul₂ iteratedDifference_mul_right₃ iteratedDifference_mul_left₂ iteratedDifference_comp_inv_eq_zero)
def stableCore {p : ℕ} [Fact p.Prime] (X : Fr p) (O : Subgroup X.Q) : Subgroup X.Q :=
  ⨅ e : X.E, O.comap (X.κ e).toMonoidHom
theorem mem_stableCore {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q} {q : X.Q} :
    q ∈ stableCore X O ↔ ∀ e, X.κ e q ∈ O := by
  simp [stableCore]
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem unipotent_add₂ {N : Subgroup X.Q} {c : ℕ} {g h : X.F} (hg : IsKilledByIteratedDifferences N c g) (hh : IsKilledByIteratedDifferences N c h) :
    IsKilledByIteratedDifferences N c (g + h) :=
  ⟨hg.1.add hh.1, fun l hl hm => by rw [iteratedDifference_add₄, hg.2 l hl hm, hh.2 l hl hm, add_zero]⟩
theorem unipotent_smul {N : Subgroup X.Q} {c : ℕ} (r : ℚ_[p]) {g : X.F} (hg : IsKilledByIteratedDifferences N c g) :
    IsKilledByIteratedDifferences N c (r • g) :=
  ⟨hg.1.const_smul r, fun l hl hm => by rw [iteratedDifference_smul₂, hg.2 l hl hm, smul_zero]⟩
theorem unipotent_sum {N : Subgroup X.Q} {c : ℕ} {ι : Type} (s : Finset ι) (g : ι → X.F)
    (h : ∀ i ∈ s, IsKilledByIteratedDifferences N c (g i)) : IsKilledByIteratedDifferences N c (∑ i ∈ s, g i) :=
  Finset.sum_induction g (IsKilledByIteratedDifferences N c) (fun _ _ => unipotent_add₂) ⟨continuous_zero, fun l _ _ => iteratedDifference_zero₅ l⟩ h
end
theorem dc_of_an : LogarithmConvergenceBounds₂ → StableNormalLevels := by
  intro hAN p _ X O' hO'
  have := O'.quotient_finite_of_isOpen hO'
  have := O'.finiteIndex_of_finite_quotient
  obtain ⟨O, hO, nO, le, tp⟩ : ∃ O : Subgroup X.Q, IsOpen (O : Set X.Q) ∧ O.Normal ∧ O ≤ O' ∧ (O' = ⊤ → O = ⊤) :=
    ⟨O'.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (O'.normalCore_isClosed (O'.isClosed_of_isOpen hO')), inferInstance,
      O'.normalCore_le, by rintro rfl; exact Subgroup.normalCore_eq_self _⟩
  have hmem : ∀ q, q ∈ stableCore X O ↔ ∀ e, X.κ e q ∈ O := fun q => mem_stableCore
  have hN : (stableCore X O).Normal := ⟨fun n hn y => (hmem _).2 fun e => by
    rw [map_mul, map_mul, map_inv]
    exact nO.conj_mem _ ((hmem n).1 hn e) _⟩
  have hst : ∀ e, ∀ q ∈ stableCore X O, X.κ e q ∈ stableCore X O := fun e q hq => (hmem _).2 fun e' => by
    have := (hmem q).1 hq (e' * e)
    rwa [map_mul, MulAut.mul_apply] at this
  have hP : ∀ e ∈ (Set.univ : Set X.E), ∀ᶠ z : X.Q × X.E in nhds ((1 : X.Q), e),
      X.κ z.2 z.1 ∈ (O : Set X.Q) :=
    fun e _ => ((X.con.2.2.comp continuous_swap).continuousAt (x := ((1 : X.Q), e))).eventually_mem
      (hO.mem_nhds (by simp))
  have hev := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun q e => X.κ e q ∈ (O : Set X.Q)) hP
  have hNo : IsOpen (stableCore X O : Set X.Q) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1)
      (Filter.mem_of_superset hev fun q hq => (hmem q).2 fun e => hq e (Set.mem_univ e))
  refine ⟨stableCore X O, fun q hq => le ?_, hNo, hN, hst, fun h => ?_, fun c f hf => ?_⟩
  · have := (hmem q).1 hq 1
    rwa [map_one, MulAut.one_apply] at this
  · obtain rfl := tp h
    exact eq_top_iff.2 fun q _ => (hmem q).2 fun e => Subgroup.mem_top _
  have hl : ∀ q, IsKilledByIteratedDifferences (stableCore X O) c fun y => f (q * y) := fun q =>
    ⟨hf.1.comp (continuous_const.mul continuous_id), fun l hl hm => by
      have h0 : IteratedDifference₂ (l.map fun x => q * x * q⁻¹) f = 0 :=
        hf.2 _ (by rw [List.length_map, hl]) fun z hz => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
          exact hN.conj_mem x (hm x hx) q
      rw [iteratedDifference_mul_left₂, h0]
      rfl⟩
  have hr : ∀ q, IsKilledByIteratedDifferences (stableCore X O) c fun y => f (y * q) := fun q =>
    ⟨hf.1.comp (continuous_id.mul continuous_const), fun l hl hm => by
      rw [iteratedDifference_mul_right₃, hf.2 l hl hm]
      rfl⟩
  have hi : IsKilledByIteratedDifferences (stableCore X O) c fun y => f y⁻¹ :=
    ⟨hf.1.comp continuous_inv, fun l hl hm => iteratedDifference_comp_inv_eq_zero _ hN l f hm fun m hm' hmN => hf.2 m (hm'.trans hl) hmN⟩
  obtain ⟨d, ρ, φ, _, hli, hsp, hcb⟩ := ((hAN p X).2 (stableCore X O) c hNo).2.2
  have hspan : Submodule.span ℚ_[p] (Set.range fun x : X.Q => fun i => φ i x) = ⊤ := by
    by_contra hne
    obtain ⟨F, hF0, hFle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hF0
    have hsum : ∑ i, (F fun j => if i = j then (1 : ℚ_[p]) else 0) • φ i = 0 := by
      funext x
      have hx : F (fun i => φ i x) = 0 := LinearMap.mem_ker.1 (hFle (Submodule.subset_span ⟨x, rfl⟩))
      rw [LinearMap.pi_apply_eq_sum_univ] at hx
      simp only [smul_eq_mul] at hx
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans hx
    have hz := Fintype.linearIndependent_iff.1 hli _ hsum
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      simp only [show (F fun j => if i = j then (1 : ℚ_[p]) else 0) = 0 from hz i, smul_zero]
  have ha : ∀ k : Fin d, ∃ a : X.Q →₀ ℚ_[p], ∀ i,
      (a.sum fun x r => r * φ i x) = if i = k then 1 else 0 := by
    intro k
    have hk : (Pi.single k 1 : Fin d → ℚ_[p]) ∈
        Submodule.span ℚ_[p] (Set.range fun x : X.Q => fun i => φ i x) := by
      rw [hspan]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hk
    refine ⟨a, fun i => ?_⟩
    have := congrFun ha i
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at this
    simpa only [Finsupp.sum] using this
  choose a ha using ha
  refine ⟨fun q => ⟨hl q, hr q⟩, hi, d, fun k => cb φ (Pi.single k 1),
    fun k => (a k).sum fun x r => r • fun y => f (x * y), fun k => ⟨hcb hst _, ?_⟩, fun x y => ?_⟩
  · simp only [Finsupp.sum]
    exact unipotent_sum _ _ fun x _ => unipotent_smul _ (hl x)
  · obtain ⟨w, hw⟩ := hsp _ (hr y)
    have hw' : ∀ x, f (x * y) = ∑ i, φ i x • w i := fun x => congrFun hw x
    have hv : ∀ k, ((a k).sum fun x r => r • fun y => f (x * y)) y = w k := fun k => by
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, hw']
      calc _ = ∑ i, ((a k).sum fun x r => r * φ i x) • w i := by
            simp only [Finsupp.sum, Finset.smul_sum, smul_smul, Finset.sum_smul]
            exact Finset.sum_comm
        _ = w k := by
            simp only [ha, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hv, cb]
    rw [hw' x]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [smul_mul_assoc, one_mul]
end ProPGrothendieck.SurfaceGroupOuterActions.K
