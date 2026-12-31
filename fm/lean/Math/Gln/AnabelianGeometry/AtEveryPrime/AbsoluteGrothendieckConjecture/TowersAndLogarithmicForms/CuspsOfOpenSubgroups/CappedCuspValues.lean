import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.CappedCuspValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.PrescribedValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_isHom_apply_eq_of_distinct_cusps_atEveryPrime {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (V : Subgroup F)
    [Finite (F ⧸ V)] (hp : 2 ≤ p) (hP : ProP p F) (hFr : IsFreeProP p (⊤ : Subgroup F)) (hM : MarkSys p α β x)
    (hV : IsOpen (V : Set F)) {m : ℕ} (z v : Fin m → F) (j : Fin m → subgroupCusps V x) (hv : ∀ k, v k ∈ V)
    (hz : ∀ k, Cyc (z k) = Cyc (v k * subgroupCuspGenerator V x (j k) * (v k)⁻¹)) (hj : Function.Injective j)
    (i0 : subgroupCusps V x) (hi0 : ∀ k, j k ≠ i0) (r : Fin m → ℤ_[p]) : ∃ l, IsHom p V l ∧ ∀ k, l (z k) = r k := by
  classical
  have h1 : ∀ γ : Fin m → ℤ_[p], ∃ l, IsHom p V l ∧ ∀ k, l (subgroupCuspGenerator V x (j k)) = γ k := fun γ => by
    obtain ⟨l, hl, hlr⟩ := exists_isHom_subgroupCuspGenerator_eq_of_sum_zero_atEveryPrime p V hp hP hFr hM hV
      (fun i => (∑ k, if j k = i then γ k else 0) - if i = i0 then ∑ k, γ k else 0) (by
        rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp)
    refine ⟨l, hl, fun k => ?_⟩
    rw [hlr]
    simp [hi0 k, hj.eq_iff]
  choose a b hab using fun k => exists_isHom_apply_eq_mul_and_of_cyc_eq_conj p hP V hV (subgroupCuspGenerator_mem x V hV (j k)) (hv k) (hz k)
  obtain ⟨l1, hl1, e1⟩ := h1 fun _ => 1
  obtain ⟨l, hl, e⟩ := h1 fun k => b k * r k
  refine ⟨l, hl, fun k => ?_⟩
  have h2 := (hab k l1 hl1).2
  rw [(hab k l1 hl1).1, e1] at h2
  rw [(hab k l hl).1, e]
  linear_combination (-r k) * h2
variable {p} {X Y : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime Y} {U : Subgroup X.F} {y0 : X.F} {π : X.F → Y.F}

def capProjectionHomAtEveryPrime (h : CapAtEveryPrime A A' U y0 π) : U →* Y.F :=
  MonoidHom.mk' (fun u => π u) fun u u' => h.2.2.2.1 u u.2 u' u'.2

theorem mem_and_apply_eq_one_of_mem_cyc_conj_atEveryPrime (h : CapAtEveryPrime A A' U y0 π) {f z : X.F} (hf : f ∈ U) (hz : z ∈ Cyc (f * y0 * f⁻¹)) :
    z ∈ U ∧ π z = 1 := by
  have hm : f * y0 * f⁻¹ ∈ U := U.mul_mem (U.mul_mem hf h.2.1) (U.inv_mem hf)
  have hzU := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.cyc_le_of_isClosed₂ (U.isClosed_of_isOpen h.1) hm hz
  refine ⟨hzU, (h.2.2.2.2.2.1 z hzU).2 (Subgroup.topologicalClosure_mono ?_ hz)⟩
  rw [Subgroup.zpowers_le]
  exact Subgroup.subset_closure ⟨f, hf, rfl⟩

theorem exists_isHom_apply_conj_eq_of_distinct_cosets_atEveryPrime {c : Fin X.n} {t : X.F} (hy : Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U) (h : CapAtEveryPrime A A' U y0 π)
    {V' : Subgroup Y.F} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hVV : ∀ v, v ∈ V ↔ v ∈ U ∧ π v ∈ V')
    {m : ℕ} (f : Fin m → X.F) (hf : ∀ k, f k ∈ U) (hu : ∀ k k', f k * (f k')⁻¹ ∈ V → k = k')
    (r : Fin m → ℤ_[p]) : ∃ l, IsHom p V l ∧ ∀ k, l (f k * y0 * (f k)⁻¹) = r k := by
  have : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : Finite (X.F ⧸ U) := Subgroup.quotient_finite_of_isOpen U h.1
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hp := X.hyp.1.1
  have hP := X.hyp.1.2.2.1
  have hFr := X.hyp.1.2.2.2.1
  have hM := X.hyp.2.1
  have hVU : V ≤ U := fun v hv => ((hVV v).1 hv).1
  have hc : ∀ k, Cyc (f k * y0 * (f k)⁻¹) = Cyc (f k * t * X.x c * (f k * t)⁻¹) ⊓ V := fun k => by
    have e : f k * t * X.x c * (f k * t)⁻¹ = f k * (t * X.x c * t⁻¹) * (f k)⁻¹ := by group
    ext z
    rw [e, Subgroup.mem_inf, mem_cyc_conj_iff_conj_mem_cyc (f k) (t * X.x c * t⁻¹)]
    constructor
    · intro hz
      obtain ⟨h1, h2⟩ := mem_and_apply_eq_one_of_mem_cyc_conj_atEveryPrime h (hf k) hz
      rw [mem_cyc_conj_iff_conj_mem_cyc, hy] at hz
      exact ⟨hz.1, (hVV z).2 ⟨h1, h2 ▸ V'.one_mem⟩⟩
    · rintro ⟨h1, h2⟩
      rw [mem_cyc_conj_iff_conj_mem_cyc, hy]
      exact ⟨h1, U.mul_mem (U.mul_mem (U.inv_mem (hf k)) (hVU h2)) (hf k)⟩
  choose j v hv hz using fun k => exists_cyc_eq_cyc_conj_subgroupCuspGenerator V hV _ c (f k * t) (hc k)
  have hyj : ∀ k (w : X.F), w ∈ Cyc (subgroupCuspGenerator V X.x (j k)) → v k * w * (v k)⁻¹ ∈ Cyc (f k * y0 * (f k)⁻¹) :=
    fun k w hw => by rw [hz]; exact AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.conj_mem_cyc_conj₄ _ hw
  obtain ⟨u, huU, ⟨c', s, hus⟩, hπu⟩ := (h.2.2.2.2.2.2.1 (Y.x ⟨0, Y.hyp.2.1.1⟩)).1
    ⟨⟨0, Y.hyp.2.1.1⟩, 1, by simpa using AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.mem_cyc_self₃ _⟩
  obtain ⟨i0, v0, hv0, hi0⟩ := exists_cyc_eq_cyc_conj_subgroupCuspGenerator (x := X.x) V hV _ c' s (cyc_pow_relIndex_eq_cyc_inf V hV _)
  refine exists_isHom_apply_eq_of_distinct_cusps_atEveryPrime p V hp hP hFr hM hV _ v j hv hz (fun k k' e => ?_) i0 (fun k e => ?_) r
  · have hd := subgroupCuspGenerator_ne_one_atEveryPrime p X.x V hp hP hFr hM (j k)
    have hs := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.mem_cyc_self₃ (subgroupCuspGenerator V X.x (j k))
    have h1 := hyj k _ hs
    have h2 := hyj k' (subgroupCuspGenerator V X.x (j k)) (by rw [← e]; exact hs)
    rw [hc] at h1 h2
    have h3 := (cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups_atEveryPrime p hp hP hM c c ((v k)⁻¹ * (f k * t)) ((v k')⁻¹ * (f k' * t)) _ hd
      (by rw [mem_cyc_conj_iff_conj_mem_cyc]; convert (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 h1.1 using 1; group)
      (by rw [mem_cyc_conj_iff_conj_mem_cyc]; convert (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 h2.1 using 1; group)).2
    have hw : v k * (v k')⁻¹ ∈ V := V.mul_mem (hv k) (V.inv_mem (hv k'))
    have h4 : (f k)⁻¹ * (v k * (v k')⁻¹) * f k' ∈ Cyc y0 := by
      rw [hy, Subgroup.mem_inf, mem_cyc_conj_iff_conj_mem_cyc]
      exact ⟨by convert h3 using 1; group, U.mul_mem (U.mul_mem (U.inv_mem (hf k)) (hVU hw)) (hf k')⟩
    obtain ⟨h5, h6⟩ := mem_and_apply_eq_one_of_mem_cyc_conj_atEveryPrime h (hf k) (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.conj_mem_cyc_conj₄ (f k) h4)
    have h7 := V.mul_mem (V.inv_mem hw) ((hVV _).2 ⟨h5, h6 ▸ V'.one_mem⟩)
    exact (hu k' k (by convert h7 using 1; group)).symm
  · obtain ⟨M, hM0, -, hMV⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := V)) u
    have h1 : u ^ M ∈ Cyc (s * X.x c' * s⁻¹) ⊓ V := ⟨Subgroup.pow_mem _ hus M, hMV⟩
    rw [← cyc_pow_relIndex_eq_cyc_inf V hV, hi0, mem_cyc_conj_iff_conj_mem_cyc, ← e] at h1
    have hw : v0 * (v k)⁻¹ ∈ V := V.mul_mem hv0 (V.inv_mem (hv k))
    have h2 := (mem_and_apply_eq_one_of_mem_cyc_conj_atEveryPrime h (U.mul_mem (hVU hw) (hf k)) (z := u ^ M) (by
      rw [mem_cyc_conj_iff_conj_mem_cyc]; convert (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 (hyj k _ h1) using 1; group)).2
    have h3 : capProjectionHomAtEveryPrime h (⟨u, huU⟩ ^ M) = 1 := h2
    rw [map_pow] at h3
    have h4 : π u = 1 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts.sc_tors p Y.hyp.1.2.2.1 Y.hyp.1.2.2.2.1 _ M hM0 h3
    exact (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max_atEveryPrime p hp Y.hyp.1.2.2.1 Y.hyp.2.1 _).1 (hπu.symm.trans h4)

end

end AbsoluteGrothendieck.CrossedProductTowers.CP
