import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Translation

variable {F A : Type} [Field F] [Ring A] {p n : ℕ} [Fact p.Prime] [CharP F p] (φ : F →+* A) {P : Set A}
  {X : A}

theorem exists_commute_finset (T : Finset F) (hP : ∀ z ∈ T, ∀ Y ∈ P, φ z * Y - Y * φ z ∈ P) (hX : X ∈ P)
    (h₀ : X ≠ 0) (hq : ∀ a, Commute (φ (a ^ p ^ n)) X) :
    ∃ Y ∈ P, Y ≠ 0 ∧ (∀ a, Commute (φ (a ^ p ^ n)) Y) ∧ ∀ z ∈ T, Commute (φ z) Y := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨X, hX, h₀, hq, by simp⟩
  | insert z T _ ih =>
    rw [Finset.forall_mem_insert] at hP
    obtain ⟨Y, hY, hY₀, hYq, hYT⟩ := ih hP.2
    by_contra hn
    let N : Module.End ℤ A := LinearMap.mulLeft ℤ (φ z) - LinearMap.mulRight ℤ (φ z)
    have key (k : ℕ) : (N ^ k) Y ∈ P ∧ (N ^ k) Y ≠ 0 ∧ ∀ a, Commute (φ a) Y → Commute (φ a) ((N ^ k) Y) := by
      induction k with
      | zero => exact ⟨hY, hY₀, fun _ => id⟩
      | succ k ih =>
        obtain ⟨h₁, h₂, h₃⟩ := ih
        rw [pow_succ']
        refine ⟨hP.1 _ h₁, fun h => hn ⟨_, h₁, h₂, fun a => h₃ _ (hYq a),
          Finset.forall_mem_insert .. |>.2 ⟨sub_eq_zero.1 h, fun a ha => h₃ _ (hYT a ha)⟩⟩, fun a ha => ?_⟩
        have := (Commute.all a z).map φ
        exact (this.mul_right (h₃ a ha)).sub_right ((h₃ a ha).mul_right this)
    have : Nontrivial A := ⟨X, 0, h₀⟩
    have : CharP (Module.End ℤ A) p := (((Algebra.lmul ℤ A).toRingHom.comp φ).charP_iff_charP p).1 ‹_›
    refine (key (p ^ n)).2.1 ?_
    rw [sub_pow_char_pow_of_commute p n (LinearMap.commute_mulLeft_right _ _)]
    simpa [sub_eq_zero] using (hYq z).eq

theorem exists_commute {ι : F →+* F} (h₂ : (2 : F) ≠ 0) (hι : ∀ a, ι (ι a) = a) (hw : ∃ w ≠ 0, ι w = -w)
    (hF : ∃ T : Set F, T.Finite ∧ Subfield.closure (T ∪ Set.range fun a : F => a ^ p) = ⊤)
    (hP : ∀ z, ι z = z → ∀ Y ∈ P, φ z * Y - Y * φ z ∈ P) (hX : X ∈ P) (h₀ : X ≠ 0)
    (hq : ∀ a, Commute (φ (a ^ p ^ n)) X) : ∃ Y ∈ P, Y ≠ 0 ∧ ∀ a, Commute (φ a) Y := by
  classical
  obtain ⟨w, hw₀, hw⟩ := hw
  obtain ⟨T, hT, hF⟩ := hF
  lift T to Finset F using hT
  have hwq : ι (w ^ p ^ n) = -w ^ p ^ n := by
    rw [map_pow, hw]
    exact map_neg (iterateFrobenius F p n) w
  obtain ⟨Y, hY, hY₀, hYq, hYT⟩ := exists_commute_finset φ
    (T.image (fun t => t + ι t) ∪ T.image fun t => (t - ι t) * w ^ p ^ n) (fun z hz => hP z (by
      simp only [Finset.mem_union, Finset.mem_image] at hz
      obtain ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ := hz
      · rw [map_add, hι, add_comm]
      · rw [map_mul, map_sub, hι, hwq]; ring)) hX h₀ hq
  simp only [Finset.forall_mem_union, Finset.forall_mem_image] at hYT
  let K : Subfield F :=
    { carrier := {a | Commute (φ a) Y}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun ha hb => by simpa using Commute.add_left ha hb
      mul_mem' := fun ha hb => by simpa using Commute.mul_left ha hb
      neg_mem' := by simp
      inv_mem' := fun a ha => by
        by_cases h : a = 0
        · simp [h]
        · exact Commute.units_inv_left (u := (Units.mk0 a h).map φ.toMonoidHom) ha }
  have hTK (t) (ht : t ∈ T) : t ∈ K := by
    convert K.div_mem (K.add_mem (hYT.1 ht) (K.div_mem (hYT.2 ht) (hYq w))) (ofNat_mem K 2) using 1
    field_simp
    ring
  have key (k : ℕ) (hk : ∀ a, a ^ p ^ k ∈ K) : ∀ a, a ∈ K := by
    induction k with
    | zero => simpa using hk
    | succ k ih =>
      refine ih fun a => (Subfield.closure_le (t := K.comap (iterateFrobenius F p k))).2 ?_ (hF.ge trivial)
      rintro t (ht | ⟨a, rfl⟩)
      · exact K.pow_mem (hTK t ht) _
      · exact (pow_mul a p _ ▸ pow_succ' p k ▸ hk a : (a ^ p) ^ p ^ k ∈ K)
  exact ⟨Y, hY, hY₀, key n hYq⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Translation
