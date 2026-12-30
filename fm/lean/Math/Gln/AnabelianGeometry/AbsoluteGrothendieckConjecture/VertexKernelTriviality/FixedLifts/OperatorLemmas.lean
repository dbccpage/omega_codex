import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.FixedLifts

namespace AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality
noncomputable section
section
variable {F : Type} [Group F] {φ ψ : MulAut F} {N : Subgroup F}

theorem mulAut_one_preserves (N : Subgroup F) : PreservesSubgroup (1 : MulAut F) N := fun _ : F => Iff.rfl
theorem mulAut_mul_preserves (h : PreservesSubgroup φ N) (h' : PreservesSubgroup ψ N) : PreservesSubgroup (φ * ψ) N := fun f : F => (h (ψ f)).trans (h' f)
theorem mulAut_inv_preserves (h : PreservesSubgroup φ N) : PreservesSubgroup φ⁻¹ N := fun f : F => by
  have := h (φ⁻¹ f)
  rw [MulAut.apply_inv_self] at this
  exact this.symm
theorem mulAut_pow_preserves (h : PreservesSubgroup φ N) (i : ℕ) : PreservesSubgroup (φ ^ i) N := by
  induction i with
  | zero => rw [pow_zero]; exact mulAut_one_preserves N
  | succ i ih => rw [pow_succ]; exact mulAut_mul_preserves ih h
theorem mulAut_zpow_preserves (h : PreservesSubgroup φ N) (i : ℤ) : PreservesSubgroup (φ ^ i) N := by
  rcases i with i | i
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact mulAut_pow_preserves h i
  · rw [zpow_negSucc]; exact mulAut_inv_preserves (mulAut_pow_preserves h _)
theorem apply_mem_normalizer_of_preserves (h : PreservesSubgroup φ N) {m : F} (hm : m ∈ Subgroup.normalizer (N : Set F)) :
    φ m ∈ Subgroup.normalizer (N : Set F) := by
  refine Subgroup.mem_normalizer_iff.2 fun u : F => ?_
  obtain ⟨u, rfl⟩ := φ.surjective u
  rw [h u, Subgroup.mem_normalizer_iff.1 hm u, ← h (m * u * m⁻¹), map_mul, map_mul, map_inv]
theorem mul_apply_inv_mem_autCommutator {K : Subgroup F} {k : F} (hk : k ∈ K) : k * (φ k)⁻¹ ∈ CmA K φ :=
  Subgroup.subset_closure ⟨k, hk, rfl⟩
theorem autCommutator_le_of_forall_mem {K L : Subgroup F} (h : ∀ k ∈ K, k * (φ k)⁻¹ ∈ L) : CmA K φ ≤ L := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk
theorem mem_of_coprime_pow_mem₂ {A : Subgroup F} {k : F} {a b : ℕ} (h : Nat.Coprime a b) (ha : k ^ a ∈ A) (hb : k ^ b ∈ A) :
    k ∈ A := by
  have h1 : k = (k ^ a) ^ (Nat.gcdA a b) * (k ^ b) ^ (Nat.gcdB a b) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab, h.gcd_eq_one]
    simp
  rw [h1]
  exact A.mul_mem (A.zpow_mem ha _) (A.zpow_mem hb _)
end

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {S : Sys F 0} {a : Act S}
  {N : Subgroup F} {e e' : a.E} {M A B : OpenSubgroup F}

theorem operator_one_preserves (N : Subgroup F) : PreservesSubgroup (a.κ 1) N := by rw [map_one]; exact mulAut_one_preserves N
theorem operator_mul_preserves (h : PreservesSubgroup (a.κ e) N) (h' : PreservesSubgroup (a.κ e') N) : PreservesSubgroup (a.κ (e * e')) N := by
  rw [map_mul]; exact mulAut_mul_preserves h h'
theorem operator_inv_preserves (h : PreservesSubgroup (a.κ e) N) : PreservesSubgroup (a.κ e⁻¹) N := by rw [map_inv]; exact mulAut_inv_preserves h
theorem operator_pow_preserves (h : PreservesSubgroup (a.κ e) N) (i : ℕ) : PreservesSubgroup (a.κ (e ^ i)) N := by rw [map_pow]; exact mulAut_pow_preserves h i
theorem operator_zpow_preserves (h : PreservesSubgroup (a.κ e) N) (i : ℤ) : PreservesSubgroup (a.κ (e ^ i)) N := by rw [map_zpow]; exact mulAut_zpow_preserves h i
theorem inner_operator_preserves_of_mem_normalizer (ok : a.Ok) {f : F} (hf : f ∈ SubgroupNormaliser N) : PreservesSubgroup (a.κ (a.ι f)) N := fun u : F => by
  rw [ok.inn]; exact (Subgroup.mem_normalizer_iff.1 hf u).symm

theorem vertexOperator_one (ok : a.Ok) (v : (S.X M).V) : a.ev M 1 v = v := by
  rw [← map_one a.ι, ok.ev_ι M 1 (Subgroup.one_mem _), (S.X M).vertexAction_trivial 1 (Subgroup.one_mem _)]
theorem dartOperator_one (ok : a.Ok) (d : (S.X M).Dt) : a.ed M 1 d = d := by
  rw [← map_one a.ι, ok.dartAction_inner M 1 (Subgroup.one_mem _), (S.X M).ad_N 1 (Subgroup.one_mem _)]
theorem vertexOperator_inv_apply_apply (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) (v : (S.X M).V) : a.ev M e⁻¹ (a.ev M e v) = v := by
  rw [← ok.ev_mul M _ _ (operator_inv_preserves h) h, inv_mul_cancel, vertexOperator_one ok]
theorem dartOperator_inv_apply_apply (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) (d : (S.X M).Dt) : a.ed M e⁻¹ (a.ed M e d) = d := by
  rw [← ok.dartAction_mul M _ _ (operator_inv_preserves h) h, inv_mul_cancel, dartOperator_one ok]
theorem vertexOperator_apply_inv_apply (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) (v : (S.X M).V) : a.ev M e (a.ev M e⁻¹ v) = v := by
  rw [← ok.ev_mul M _ _ h (operator_inv_preserves h), mul_inv_cancel, vertexOperator_one ok]
theorem dartOperator_apply_inv_apply (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) (d : (S.X M).Dt) : a.ed M e (a.ed M e⁻¹ d) = d := by
  rw [← ok.dartAction_mul M _ _ h (operator_inv_preserves h), mul_inv_cancel, dartOperator_one ok]
theorem vertexOperator_iterate_eq_pow (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) (i : ℕ) (v : (S.X M).V) :
    (a.ev M e)^[i] v = a.ev M (e ^ i) v := by
  induction i generalizing v with
  | zero => rw [pow_zero, vertexOperator_one ok]; rfl
  | succ i ih => rw [Function.iterate_succ_apply, ih, pow_succ, ok.ev_mul M _ _ (operator_pow_preserves h i) h]
theorem dartOperator_iterate_eq_pow (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) (i : ℕ) (d : (S.X M).Dt) :
    (a.ed M e)^[i] d = a.ed M (e ^ i) d := by
  induction i generalizing d with
  | zero => rw [pow_zero, dartOperator_one ok]; rfl
  | succ i ih => rw [Function.iterate_succ_apply, ih, pow_succ, ok.dartAction_mul M _ _ (operator_pow_preserves h i) h]
theorem vertexOperator_pow_fixed (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) {v : (S.X M).V} (hv : a.ev M e v = v) (i : ℕ) :
    a.ev M (e ^ i) v = v := by rw [← vertexOperator_iterate_eq_pow ok h]; exact Function.iterate_fixed hv i
theorem dartOperator_pow_fixed (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) {d : (S.X M).Dt} (hd : a.ed M e d = d) (i : ℕ) :
    a.ed M (e ^ i) d = d := by rw [← dartOperator_iterate_eq_pow ok h]; exact Function.iterate_fixed hd i
theorem vertexOperator_vertexAction (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) {m : F} (hm : m ∈ SubgroupNormaliser (M : Subgroup F)) (v : (S.X M).V) :
    a.ev M e ((S.X M).av m v) = (S.X M).av (a.κ e m) (a.ev M e v) := by
  have h1 := apply_mem_normalizer_of_preserves h hm
  rw [← ok.ev_ι M m hm, ← ok.ev_ι M _ h1, ← ok.ev_mul M _ _ h (inner_operator_preserves_of_mem_normalizer ok hm),
    ← ok.ev_mul M _ _ (inner_operator_preserves_of_mem_normalizer ok h1) h, ok.eqv, inv_mul_cancel_right]
theorem dartOperator_dartAction (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) {m : F} (hm : m ∈ SubgroupNormaliser (M : Subgroup F)) (d : (S.X M).Dt) :
    a.ed M e ((S.X M).ad m d) = (S.X M).ad (a.κ e m) (a.ed M e d) := by
  have h1 := apply_mem_normalizer_of_preserves h hm
  rw [← ok.dartAction_inner M m hm, ← ok.dartAction_inner M _ h1, ← ok.dartAction_mul M _ _ h (inner_operator_preserves_of_mem_normalizer ok hm),
    ← ok.dartAction_mul M _ _ (inner_operator_preserves_of_mem_normalizer ok h1) h, ok.eqv, inv_mul_cancel_right]
theorem vertexOperator_src (ok : a.Ok) (h : PreservesSubgroup (a.κ e) M) (d : (S.X M).Dt) :
    a.ev M e ((S.X M).src d) = (S.X M).src (a.ed M e d) := by
  unfold LevelGraphWithLegs.src
  rw [(ok.gr M e h _).2, (ok.gr M e h _).1]
theorem vertexOperator_pow_mem_orbit (ok : a.Ok) (hA : Nle M A) (h : PreservesSubgroup (a.κ e) M) (h' : PreservesSubgroup (a.κ e) A) {v : (S.X M).V}
    (hv : ∃ m ∈ A, a.ev M e v = (S.X M).av m v) (i : ℕ) : ∃ m ∈ A, a.ev M (e ^ i) v = (S.X M).av m v := by
  obtain ⟨m0, h0, hv⟩ := hv
  induction i with
  | zero => exact ⟨1, A.one_mem, by rw [pow_zero, vertexOperator_one ok, (S.X M).vertexAction_trivial 1 (Subgroup.one_mem _)]⟩
  | succ i ih =>
    obtain ⟨m, hm, ih⟩ := ih
    have h2 : a.κ e m ∈ (A : Subgroup F) := (h' m).2 hm
    refine ⟨a.κ e m * m0, A.mul_mem h2 h0, ?_⟩
    rw [pow_succ', ok.ev_mul M _ _ h (operator_pow_preserves h i), ih, vertexOperator_vertexAction ok h (hA.2 hm), hv,
      (S.X M).vertexActionMul _ (hA.2 h2) _ (hA.2 h0)]
theorem dartOperator_pow_mem_orbit (ok : a.Ok) (hA : Nle M A) (h : PreservesSubgroup (a.κ e) M) (h' : PreservesSubgroup (a.κ e) A) {d : (S.X M).Dt}
    (hd : ∃ m ∈ A, a.ed M e d = (S.X M).ad m d) (i : ℕ) : ∃ m ∈ A, a.ed M (e ^ i) d = (S.X M).ad m d := by
  obtain ⟨m0, h0, hd⟩ := hd
  induction i with
  | zero => exact ⟨1, A.one_mem, by rw [pow_zero, dartOperator_one ok, (S.X M).ad_N 1 (Subgroup.one_mem _)]⟩
  | succ i ih =>
    obtain ⟨m, hm, ih⟩ := ih
    have h2 : a.κ e m ∈ (A : Subgroup F) := (h' m).2 hm
    refine ⟨a.κ e m * m0, A.mul_mem h2 h0, ?_⟩
    rw [pow_succ', ok.dartAction_mul M _ _ h (operator_pow_preserves h i), ih, dartOperator_dartAction ok h (hA.2 hm), hd,
      (S.X M).ad_mul _ (hA.2 h2) _ (hA.2 h0)]
theorem leglessChains_pow (ok : a.Ok) (hA : Nle M A) (h : PreservesSubgroup (a.κ e) M) (h' : PreservesSubgroup (a.κ e) A) {v v' : (S.X M).V}
    (hc : a.JoinedByInvariantDarts M A e v v') (i : ℕ) : a.JoinedByInvariantDarts M A (e ^ i) v v' := by
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ s ih =>
    obtain ⟨d, e1, e2, e3⟩ := s
    exact Relation.ReflTransGen.tail ih ⟨d, e1, e2, dartOperator_pow_mem_orbit ok hA h h' e3 i⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
