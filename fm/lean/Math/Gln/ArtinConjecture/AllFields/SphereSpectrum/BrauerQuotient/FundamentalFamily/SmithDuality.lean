import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.Basic
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F.SmithCochainDuality
open ArtinSoluble.Z.K Ch.Fn MulAction
variable {Γ G I k : Type} [Group Γ] [MulAction Γ I] [Field k] {𝔉 : Ch.Fib G I} {s t u : List I}

scoped instance listAct : MulAction Γ (List I) where
  smul γ := List.map (γ • ·)
  one_smul s := show List.map _ s = s by simp
  mul_smul a b s := show List.map _ s = List.map _ (List.map _ s) by simp [mul_smul]
theorem smul_def (γ : Γ) : γ • s = s.map (γ • ·) := rfl
theorem smul_eq {γ : Γ} : γ • s = s ↔ ∀ v ∈ s, γ • v = v := by rw [smul_def]; induction s <;> simp [*]

theorem cob_sublist {c c' : List I → k} (h : ∀ t : List I, t.Sublist s → c t = c' t) : cob c s = cob c' s := by
  induction s generalizing c c' with
  | nil => rfl
  | cons x s ih => rw [cob_cons, cob_cons, h s (by simp), ih fun t m => h (x :: t) (by simpa)]

variable (Γ 𝔉) in
def Bad (t : List I) : Prop := t = [] ∨ 𝔉.bd t ∨ ∃ γ : Γ, γ ≠ 1 ∧ γ • t = t
variable (Γ 𝔉 k) in
def Inv : Submodule k (List I → k) where
  carrier := {f | (∀ (γ : Γ) t, f (γ • t) = f t) ∧ ∀ t, Bad Γ 𝔉 t → f t = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual
variable (Γ 𝔉 k) in
def ν (u t : List I) : k := if ¬ Bad Γ 𝔉 u ∧ orbit Γ t = orbit Γ u then 1 else 0
theorem ν_bad (h : Bad Γ 𝔉 u) : ν Γ k 𝔉 u = 0 := by ext; simp [ν, h]
theorem ν_ne (h : ν Γ k 𝔉 u t ≠ 0) : ∃ γ : Γ, γ • u = t := orbit_eq_iff.1 (ite_ne_right_iff.1 h).1.2

variable (Γ 𝔉 k) in
structure Setup : Prop where
  sub : ∀ {t s}, t ⊆ s → 𝔉.bd s → 𝔉.bd t
  mv : ∀ (γ : Γ) {t}, 𝔉.bd t → 𝔉.bd (γ • t)
  fin : ∀ v w : I, {γ : Γ | γ • v = w}.Finite
  char : ∀ H : Subgroup Γ, H ≠ ⊥ → (Nat.card H : k) = 0

namespace Setup
variable (h : Setup Γ k 𝔉)
include h
theorem bad_sub (m : t ⊆ s) : Bad Γ 𝔉 s → Bad Γ 𝔉 t :=
  Or.imp (by rintro rfl; simpa using m) (Or.imp (h.sub m) fun ⟨γ, a, b⟩ => ⟨γ, a, smul_eq.2 fun v l => smul_eq.1 b v (m l)⟩)
theorem bad_mv (γ : Γ) : Bad Γ 𝔉 (γ • t) ↔ Bad Γ 𝔉 t := by
  have (γ : Γ) (t) : Bad Γ 𝔉 t → Bad Γ 𝔉 (γ • t) :=
    Or.imp (by rintro rfl; rfl) (Or.imp (h.mv γ) fun ⟨δ, a, b⟩ => ⟨γ * δ * γ⁻¹, by simpa, by simp [mul_smul, b]⟩)
  exact ⟨fun b => by simpa using this γ⁻¹ _ b, this γ t⟩
theorem symm (u t) : ν Γ k 𝔉 u t = ν Γ k 𝔉 t u := by
  refine if_congr ?_ rfl rfl
  rw [eq_comm]; refine and_congr_left fun e => ?_
  obtain ⟨γ, rfl⟩ := orbit_eq_iff.1 e
  exact (h.bad_mv γ).not
theorem ν_mem (u) : ν Γ k 𝔉 u ∈ Inv Γ k 𝔉 := ⟨fun γ t => by simp [ν], fun t b => by rw [h.symm, ν_bad b]; rfl⟩
theorem lc_mem (ξ) : Finsupp.linearCombination k (ν Γ k 𝔉) ξ ∈ Inv Γ k 𝔉 := Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (h.ν_mem u)

theorem expand {f} (m : f ∈ Inv Γ k 𝔉) (T : Finset (List I)) :
    ∃ ξ ∈ Finsupp.supported k k T, ∀ t, Finsupp.linearCombination k (ν Γ k 𝔉) ξ t = if ∃ u ∈ T, orbit Γ t = orbit Γ u then f t else 0 := by
  induction T using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert u T _ ih =>
    obtain ⟨ξ, s, e⟩ := ih
    refine ⟨ξ + .single u (f u - Finsupp.linearCombination k (ν Γ k 𝔉) ξ u),
      add_mem (Finsupp.supported_mono (by simp) s) (Finsupp.single_mem_supported _ _ (by simp)), fun t => ?_⟩
    rw [map_add, Finsupp.linearCombination_single, Pi.add_apply, Pi.smul_apply, ν]
    by_cases o : orbit Γ t = orbit Γ u
    · obtain ⟨γ, rfl⟩ := orbit_eq_iff.1 o
      by_cases b : Bad Γ 𝔉 u <;> simp [m.1, (h.lc_mem ξ).1, b, m.2, (h.lc_mem ξ).2]
    · simp [o, e t]

theorem finite (ne : t ≠ []) (u : List I) : ∃ T : Finset Γ, ∀ γ, t ⊆ γ • u → γ ∈ T :=
  ⟨(u.finite_toSet.biUnion fun v _ => h.fin v (t.head ne)).toFinset, fun γ m => by simpa [smul_def] using m (List.head_mem ne)⟩
theorem lf (u) : LF (ν Γ k 𝔉 u) := fun t ne => by
  obtain ⟨T, e⟩ := h.finite ne u
  exact ⟨T.image (· • u), fun w m z => by obtain ⟨γ, rfl⟩ := ν_ne z; exact Finset.mem_image_of_mem _ (e γ m)⟩

theorem del_ν (u t) : del 𝔉 (ν Γ k 𝔉 u) t = cob (ν Γ k 𝔉 t) u := by
  by_cases b : Bad Γ 𝔉 u
  · rw [ν_bad b, cob_congr fun r m _ => (h.ν_mem t).2 r (h.bad_sub m b), cob_zero]; exact del_zero
  unfold del; split_ifs with g
  swap
  · rw [ν_bad (by unfold Bad; tauto)]; exact cob_zero.symm
  obtain ⟨T, e⟩ := h.finite g.1 u
  rw [bdry_eq_sum (T.image (· • u)) fun w m z => by obtain ⟨γ, rfl⟩ := ν_ne z; exact Finset.mem_image_of_mem _ (e γ m),
    Finset.sum_image fun γ _ δ _ e => by_contra fun ne => b (.inr (.inr ⟨γ⁻¹ * δ, inv_mul_eq_one.not.2 ne, by rw [mul_smul, inv_smul_eq_iff]; exact e.symm⟩))]
  have (γ : Γ) : inc t (γ • u) • ν Γ k 𝔉 u (γ • u) = cob (fun r => if γ • r = t then 1 else 0) u := by
    rw [ν, if_pos ⟨b, orbit_smul ..⟩, zsmul_one, inc, smul_def, cob_map]
    exact (map_cob (Int.castRingHom k) _ _).trans (cob_congr fun r _ _ => by by_cases e : r.map (γ • ·) = t <;> simp [smul_def, e])
  simp only [this]
  rw [← cob_sum]
  refine cob_congr fun r m _ => ?_
  by_cases o : orbit Γ r = orbit Γ t
  swap
  · rw [ν, if_neg fun a => o a.2]; exact Finset.sum_eq_zero fun γ _ => if_neg (by rintro rfl; simp at o)
  obtain ⟨δ, rfl⟩ := mem_orbit_iff.1 (orbit_eq_iff.1 o)
  have c : Nat.card (T.filter (· • δ • t = t)) = Nat.card (stabilizer Γ t) := Nat.card_congr ((Equiv.mulRight δ).subtypeEquiv fun γ => by
    rw [Finset.mem_filter, mem_stabilizer_iff, Equiv.coe_mulRight, mul_smul]
    exact and_iff_right_of_imp fun q => e γ (by rw [← q]; exact List.map_subset _ m))
  have bb : ¬ Bad Γ 𝔉 t ↔ stabilizer Γ t = ⊥ := by simp [Bad, g, Subgroup.eq_bot_iff_forall, not_imp_not]
  rw [Finset.sum_boole, ← Nat.card_eq_finsetCard, c, ν]
  split_ifs with q
  · rw [bb.1 q.1]; simp
  · exact h.char _ fun e => q ⟨bb.2 e, o⟩

open Finsupp in
theorem del_lc (ξ t) : del 𝔉 (linearCombination k (ν Γ k 𝔉) ξ) t = linearCombination k (cob (ν Γ k 𝔉 t)) ξ := by
  refine And.right (a := LF (linearCombination k (ν Γ k 𝔉) ξ)) ?_
  induction ξ using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact ⟨fun _ _ => ⟨∅, by simp⟩, del_zero⟩
  | add f g a b =>
    rw [map_add, map_add, ← a.2, ← b.2]
    exact ⟨fun t ne => (a.1.pair b.1 t ne).imp fun T e u m z => e u m fun q => z (by simp [Prod.mk_eq_zero.1 q]), a.1.del_add b.1 t⟩
  | single u a =>
    rw [linearCombination_single, linearCombination_single, ← h.del_ν]
    exact ⟨fun t ne => (h.lf u t ne).imp fun T e w m z => e w m (right_ne_zero_of_mul z), (h.lf u).del_map (AddMonoidHom.mulLeft a) t⟩

open Finsupp in
theorem dual {n} (ex : ∀ c ∈ Inv Γ k 𝔉, (∀ s, s.length = n + 1 → cob c s = 0) → ∃ e ∈ Inv Γ k 𝔉, ∀ s, s.length = n → c s = cob e s)
    {x} (m : x ∈ Inv Γ k 𝔉) (T : Finset (List I)) (fin : ∀ t, x t ≠ 0 → t.length = n ∧ ∃ γ : Γ, γ • t ∈ T) (cy : ∀ t, del 𝔉 x t = 0) :
    ∃ y ∈ Inv Γ k 𝔉, (∃ T : Finset (List I), ∀ t, y t ≠ 0 → t.length = n + 1 ∧ ∃ γ : Γ, γ • t ∈ T) ∧ ∀ t, del 𝔉 y t = x t := by
  obtain ⟨ξ, su, e⟩ := h.expand m (T.filter (·.length = n))
  obtain rfl : linearCombination k (ν Γ k 𝔉) ξ = x := funext fun t => (e t).trans <| ite_eq_left_iff.2 <| not_imp_comm.1 fun z =>
    let ⟨l, γ, q⟩ := fin t (Ne.symm z); ⟨_, Finset.mem_filter.2 ⟨q, (List.length_map _).trans l⟩, (orbit_smul ..).symm⟩
  have : linearCombination k (ν Γ k 𝔉) ξ ∈ Submodule.span k (cob (ν Γ k 𝔉) '' {u | u.length = n + 1}) := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ z => ?_
    obtain ⟨e, me, q⟩ := ex (fun u => φ (ν Γ k 𝔉 u)) ⟨fun γ u => congrArg φ (by ext; simp [ν, h.bad_mv]), fun u b => by simp [ν_bad b]⟩ fun s l =>
      (map_cob φ _ _).symm.trans ((Submodule.mem_dualAnnihilator _).1 z _ (Submodule.subset_span ⟨s, l, rfl⟩))
    obtain ⟨η, -, hη⟩ := h.expand me (ξ.support.biUnion (·.sublists.toFinset))
    trans linearCombination k (cob (linearCombination k (ν Γ k 𝔉) η)) ξ
    · rw [apply_linearCombination]
      exact Finset.sum_congr rfl fun u mu => congrArg (ξ u • ·) <| (q u (Finset.mem_filter.1 (su mu)).2).trans <| cob_sublist fun t l =>
        ((hη t).trans (if_pos ⟨t, Finset.mem_biUnion.2 ⟨u, mu, by simpa⟩, rfl⟩)).symm
    · simp only [h.del_lc] at cy
      simp only [linearCombination_apply, Finsupp.sum, Finset.sum_fn, cob_sum, Pi.smul_apply, cob_smul, Finset.smul_sum] at cy ⊢
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun t _ => by simp only [smul_comm _ (η t), ← Finset.smul_sum, cy, smul_zero]
  obtain ⟨η, s, q⟩ := (mem_span_image_iff_linearCombination k).1 this
  refine ⟨_, h.lc_mem η, ⟨η.support, fun t z => ?_⟩, fun t => ?_⟩
  · rw [linearCombination_apply, Finsupp.sum, Finset.sum_apply] at z
    obtain ⟨u, mu, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    obtain ⟨γ, rfl⟩ := ν_ne (right_ne_zero_of_mul z)
    exact ⟨(List.length_map _).trans (s mu), γ⁻¹, by rwa [inv_smul_smul]⟩
  · rw [h.del_lc, ← q]; simp only [linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, cob_apply, h.symm _ t]

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F.SmithCochainDuality.Setup
