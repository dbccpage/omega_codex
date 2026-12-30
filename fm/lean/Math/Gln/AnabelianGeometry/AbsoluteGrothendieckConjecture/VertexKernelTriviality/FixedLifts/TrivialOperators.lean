import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.OperatorLemmas

namespace AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {S : Sys F 0} {a : Act S}
  {e e' : a.E} {M M0 A B B' : OpenSubgroup F}

theorem trivialOperator_mono (h : a.Tr B M e) (hB : B' ≤ B) : a.Tr B' M e :=
  ⟨h.1, h.2.1, h.2.2.1, fun f hf => h.2.2.2 f (hB hf)⟩
theorem trivialOperator_of_top (h : a.Tr ⊤ M e) (B : OpenSubgroup F) : a.Tr B M e := trivialOperator_mono h le_top
theorem trivialOperator_one (ok : a.Ok) (B M : OpenSubgroup F) : a.Tr B M 1 :=
  ⟨operator_one_preserves _, vertexOperator_one ok, dartOperator_one ok, fun f _ => by
    rw [map_one, MulAut.one_apply, mul_inv_cancel]; exact M.one_mem⟩
theorem trivialOperator_mul (ok : a.Ok) (h : a.Tr B M e) (h' : a.Tr B M e') : a.Tr B M (e * e') := by
  refine ⟨operator_mul_preserves h.1 h'.1, fun v => by rw [ok.ev_mul M _ _ h.1 h'.1, h'.2.1, h.2.1],
    fun d => by rw [ok.dartAction_mul M _ _ h.1 h'.1, h'.2.2.1, h.2.2.1], fun f hf => ?_⟩
  have := M.mul_mem ((h.1 _).2 (h'.2.2.2 f hf)) (h.2.2.2 f hf)
  rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] at this
  rw [map_mul, MulAut.mul_apply]
  exact this
theorem trivialOperator_inv (ok : a.Ok) (h : a.Tr B M e) : a.Tr B M e⁻¹ := by
  refine ⟨operator_inv_preserves h.1, fun v => ?_, fun d => ?_, fun f hf => ?_⟩
  · have := vertexOperator_inv_apply_apply ok h.1 v
    rwa [h.2.1] at this
  · have := dartOperator_inv_apply_apply ok h.1 d
    rwa [h.2.2.1] at this
  · refine (h.1 _).1 ?_
    have := M.inv_mem (h.2.2.2 f hf)
    rw [map_mul, map_inv, map_inv, MulAut.apply_inv_self]
    rwa [mul_inv_rev, inv_inv] at this
theorem trivialOperator_pow (ok : a.Ok) (h : a.Tr B M e) (i : ℕ) : a.Tr B M (e ^ i) := by
  induction i with
  | zero => rw [pow_zero]; exact trivialOperator_one ok B M
  | succ i ih => rw [pow_succ]; exact trivialOperator_mul ok ih h
theorem trivialOperator_conj (ok : a.Ok) (h : a.Tr B M e) (hM : PreservesSubgroup (a.κ e') M) (hB : PreservesSubgroup (a.κ e') B) :
    a.Tr B M (e'⁻¹ * e * e') := by
  have hi := operator_inv_preserves hM
  refine ⟨operator_mul_preserves (operator_mul_preserves hi h.1) hM, fun v => ?_, fun d => ?_, fun f hf => ?_⟩
  · rw [ok.ev_mul M _ _ (operator_mul_preserves hi h.1) hM, ok.ev_mul M _ _ hi h.1, h.2.1, vertexOperator_inv_apply_apply ok hM]
  · rw [ok.dartAction_mul M _ _ (operator_mul_preserves hi h.1) hM, ok.dartAction_mul M _ _ hi h.1, h.2.2.1, dartOperator_inv_apply_apply ok hM]
  · refine (hM _).1 ?_
    have := h.2.2.2 _ ((hB f).2 hf)
    rw [map_mul, map_inv, map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.mul_apply, MulAut.apply_inv_self]
    exact this
theorem trivialOperator_inclusion (ok : a.Ok) (hB : (B : Subgroup F) ≤ SubgroupNormaliser (M : Subgroup F)) {m : F} (hm : m ∈ M) :
    a.Tr B M (a.ι m) := by
  have h1 : m ∈ SubgroupNormaliser (M : Subgroup F) := le_normaliser_self _ hm
  refine ⟨inner_operator_preserves_of_mem_normalizer ok h1, fun v => by rw [ok.ev_ι M m h1, (S.X M).vertexAction_trivial m hm],
    fun d => by rw [ok.dartAction_inner M m h1, (S.X M).ad_N m hm], fun f hf => ?_⟩
  have := M.mul_mem hm (conj_mem_of_mem_normaliser₃ (hB hf) (M.inv_mem hm))
  rw [← mul_assoc, ← mul_assoc] at this
  rw [ok.inn]
  exact this

theorem preserves_vertexKernel_of_fixed (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) {v : (S.X M).V} (hv : a.ev M e v = v) :
    PreservesSubgroup (a.κ e) ((S.X M).K v) := by
  refine fun f : F => ⟨fun hf => ?_, fun hf => ?_⟩
  · have h1 := ok.kk M e⁻¹ (operator_inv_preserves h) v _ hf
    have h2 := vertexOperator_inv_apply_apply ok h v
    rw [hv] at h2
    rwa [h2, map_inv, MulAut.inv_apply_self] at h1
  · have h1 := ok.kk M e h v _ hf
    rwa [hv] at h1
theorem preserves_vertexKernel_inf_of_fixed (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) (h' : PreservesSubgroup (a.κ e) A) {v : (S.X M).V} (hv : a.ev M e v = v) :
    PreservesSubgroup (a.κ e) ((S.X M).K v ⊓ (A : Subgroup F)) := fun f : F => and_congr (preserves_vertexKernel_of_fixed ok h hv f) (h' f)
theorem commutator_le_vertexKernel_of_fixed (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) {v : (S.X M).V} (hv : a.ev M e v = v) {L : Subgroup F}
    (hL : L ≤ (S.X M).K v) : CmA L (a.κ e) ≤ (S.X M).K v := autCommutator_le_of_forall_mem fun k hk =>
  Subgroup.mul_mem _ (hL hk) (Subgroup.inv_mem _ ((preserves_vertexKernel_of_fixed ok h hv k).2 (hL hk)))
theorem kernelCommutator_le_vertexKernel_inf {p g : ℕ} (hX : (S.X M).IsAdmissibleLevelGraph p (nil F) g) (ok : a.Ok) (hA : M ≤ A) (h : PreservesSubgroup (a.κ e) M)
    (h' : PreservesSubgroup (a.κ e) A) {v : (S.X M).V} (hv : a.ev M e v = v) :
    Cv a A M e v ≤ (S.X M).K v ⊓ (A : Subgroup F) :=
  sup_le (autCommutator_le_of_forall_mem fun k hk => Subgroup.mul_mem _ hk (Subgroup.inv_mem _ ((preserves_vertexKernel_inf_of_fixed ok h h' hv k).2 hk)))
    (le_inf (hX.2.2.2.2.2.1 v).1 hA)
theorem operator_fixes_vertex_below {p g : ℕ} (hS : S.Cmp p (nil F) g) (ok : a.Ok) (h0 : Nle M M0) (h : PreservesSubgroup (a.κ e) M)
    (h' : PreservesSubgroup (a.κ e) M0) {v : (S.X M).V} {v0 : (S.X M0).V} (ho : S.ov M M0 v v0) (hv : a.ev M e v = v) :
    a.ev M0 e v0 = v0 := by
  have := ok.ov M M0 e h0 h h' v v0 ho
  rw [hv] at this
  exact (hS.2.1 M M0 h0).1 v _ _ this ho
theorem kernelCommutator_sup_eq_of_over {p g : ℕ} (hS : S.Cmp p (nil F) g) (h0 : Nle M M0) (h1 : Nle M A) (h2 : Nle M0 A)
    (h' : PreservesSubgroup (a.κ e) M0) {v : (S.X M).V} {v0 : (S.X M0).V} (ho : S.ov M M0 v v0) :
    Cv a A M e v ⊔ (M0 : Subgroup F) = Cv a A M0 e v0 := by
  have hk := (hS.2.1 M M0 h0).2.2.2.2.1 v v0 ho
  refine le_antisymm (sup_le (sup_le (autCommutator_le_of_forall_mem fun k hk1 => Subgroup.mem_sup_left (mul_apply_inv_mem_autCommutator ⟨?_, hk1.2⟩))
    (h0.1.trans le_sup_right)) le_sup_right) (sup_le (autCommutator_le_of_forall_mem fun k hk1 => ?_) le_sup_right)
  · exact (hk k ⟨h1.2 hk1.2, h2.2 hk1.2⟩).2 ⟨1, Subgroup.one_mem _, by rw [one_mul]; exact hk1.1⟩
  · obtain ⟨u, hu, h3⟩ := (hk k ⟨h1.2 hk1.2, h2.2 hk1.2⟩).1 hk1.1
    have h4 : u * k * (a.κ e (u * k))⁻¹ ∈ Cv a A M e v :=
      Subgroup.mem_sup_left (mul_apply_inv_mem_autCommutator ⟨h3, Subgroup.mul_mem _ (h2.1 hu) hk1.2⟩)
    have h5 : k * (a.κ e k)⁻¹ = u⁻¹ * (u * k * (a.κ e (u * k))⁻¹) * a.κ e u := by
      rw [map_mul]; group
    rw [h5]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.inv_mem _ hu))
      (Subgroup.mem_sup_left h4)) (Subgroup.mem_sup_right ((h' u).2 hu))
theorem exists_mul_operator_pow_eq_mul_pow (ok : a.Ok) {N : Subgroup F} (h : PreservesSubgroup (a.κ e) N) {y : F} (hy : y ∈ N) (i : ℕ) :
    ∃ z ∈ N, (a.ι y * e) ^ i = a.ι z * e ^ i := by
  induction i with
  | zero => exact ⟨1, N.one_mem, by simp⟩
  | succ i ih =>
    obtain ⟨z, hz, ih⟩ := ih
    refine ⟨z * a.κ (e ^ i) y, N.mul_mem hz ((operator_pow_preserves h i y).2 hy), ?_⟩
    rw [pow_succ, ih, map_mul, ok.eqv]
    group
theorem small_aut_of_small_operator {p : ℕ} (ok : a.Ok) (h : a.Small p e) : IsTopologicallyUnipotentAut p (a.κ e) :=
  ⟨ok.cont e, fun N => by
    obtain ⟨j, hj⟩ := h N
    exact ⟨j, fun f => by rw [← map_pow]; exact hj.2.2.2 f trivial⟩⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
