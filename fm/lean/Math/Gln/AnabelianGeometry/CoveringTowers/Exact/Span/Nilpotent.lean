import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Local

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Span

open scoped commutatorElement

variable {Γ R : Type} [Group Γ] [Ring R]

theorem tripleCommutator_sub_one_mem (r : Γ →* R) (I : Ideal R) [I.IsTwoSided] {γ c : Γ} {d : ℕ}
    (hγ : (r γ - 1) ^ 2 ∈ I) (hc : r c - 1 ∈ I ^ (d + 1)) : r ⁅γ, ⁅γ, ⁅γ, c⁆⁆⁆ - 1 ∈ I ^ (d + 1 + 1) := by
  have right {a b : R} (ha : a ∈ I ^ (d + 1)) (hb : b ∈ I) : a * b ∈ I ^ (d + 1 + 1) :=
    Submodule.pow_succ I ▸ Ideal.mul_mem_mul ha hb
  have left {a b : R} (ha : a ∈ I) (hb : b ∈ I ^ (d + 1)) : a * b ∈ I ^ (d + 1 + 1) :=
    Ideal.IsTwoSided.pow_succ (I := I) (d + 1) ▸ Ideal.mul_mem_mul ha hb
  have cancel {n : ℕ} {a : R} (x : Γ) (h : a * r x ∈ I ^ n) : a ∈ I ^ n := by
    simpa [mul_assoc, ← map_mul] using Ideal.mul_mem_right (r x⁻¹) _ h
  have ad {n : ℕ} {a : R} (h : a ∈ I ^ n) : r γ * a - a * r γ ∈ I ^ n :=
    sub_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ h)
  have key {x : Γ} (hx : r x - 1 ∈ I ^ (d + 1)) : r ⁅γ, x⁆ - 1 ∈ I ^ (d + 1) ∧
      (r ⁅γ, x⁆ - 1) * r γ - (r γ * (r x - 1) - (r x - 1) * r γ) ∈ I ^ (d + 1 + 1) := by
    have e : (r ⁅γ, x⁆ - 1) * r (x * γ) = r γ * (r x - 1) - (r x - 1) * r γ := by
      rw [sub_mul, ← map_mul, show ⁅γ, x⁆ * (x * γ) = γ * x by group, map_mul, map_mul]
      noncomm_ring
    have h := cancel _ (e ▸ ad hx)
    refine ⟨h, ?_⟩
    convert neg_mem (right h (I.mul_mem_right (r γ) (Ideal.pow_le_self d.succ_ne_zero hx))) using 1
    rw [← e, map_mul r x]
    noncomm_ring
  obtain ⟨h₁, e₁⟩ := key hc
  obtain ⟨h₂, e₂⟩ := key h₁
  have h₀ {a : R} (ha : a ∈ I ^ (d + 1)) : (r γ - 1) * a ∈ I ^ (d + 1) ∧ a * (r γ - 1) ∈ I ^ (d + 1) :=
    ⟨Ideal.mul_mem_left _ _ ha, Ideal.mul_mem_right _ _ ha⟩
  have e₀ := add_mem (left hγ (sub_mem (h₀ hc).1 (nsmul_mem (h₀ hc).2 3)))
    (right (sub_mem (nsmul_mem (h₀ hc).1 3) (h₀ hc).2) hγ)
  refine cancel γ (cancel γ (cancel γ ?_))
  convert add_mem (add_mem (Ideal.mul_mem_right (r γ) _
    (add_mem (Ideal.mul_mem_right (r γ) _ (key h₂).2) (ad e₂))) (ad (ad e₁))) e₀ using 1
  generalize r ⁅γ, ⁅γ, ⁅γ, c⁆⁆⁆ - 1 = n₃, r ⁅γ, ⁅γ, c⁆⁆ - 1 = n₂, r ⁅γ, c⁆ - 1 = n₁, r c - 1 = n₀
  noncomm_ring

variable {p : ℕ} [Fact p.Prime] {H V : Type} [Group H] [AddCommGroup V] [Module (ZMod p) V]
  (τ : Representation (ZMod p) H V) (Y : Submodule (ZMod p) V)

def flagRing : Subring (Module.End (ZMod p) V) where
  carrier := {a | (∀ w v, τ w (a v) = a (τ w v)) ∧ ∀ v ∈ Y, a v ∈ Y}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' ha := ⟨by simp [ha.1], fun v hv => neg_mem (ha.2 v hv)⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], fun v hv => add_mem (ha.2 v hv) (hb.2 v hv)⟩
  mul_mem' ha hb := ⟨by simp [ha.1, hb.1], fun v hv => ha.2 _ (hb.2 v hv)⟩

def flagIdeal : Ideal (flagRing τ Y) where
  carrier := {a | (∀ v, (∀ w, τ w v = v) → a.1 v ∈ Y) ∧ ∀ v ∈ Y, a.1 v = 0}
  zero_mem' := by simp
  add_mem' ha hb := ⟨fun v hv => add_mem (ha.1 v hv) (hb.1 v hv), fun v hv => by simp [ha.2 v hv, hb.2 v hv]⟩
  smul_mem' a _ hb := ⟨fun v hv => a.2.2 _ (hb.1 v hv), fun v hv => by simp [hb.2 v hv]⟩

instance instIsTwoSidedSubtypeEndZModMemSubringFlagRingFlagIdeal : (flagIdeal τ Y).IsTwoSided :=
  ⟨fun b ha => ⟨fun v hv => ha.1 _ fun w => by rw [b.2.1, hv], fun v hv => ha.2 _ (b.2.2 v hv)⟩⟩

variable [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [IsProP p H]

variable (p) in
theorem exists_prod_sub_one_eq_zero [Algebra (ZMod p) R] (χ : H →* R) (hχ : IsOpen (χ.ker : Set H)) :
    ∃ n, ∀ l : List H, l.length = n → (l.map (χ · - 1)).prod = 0 := by
  let _ : Algebra ℤ_[p] R := .compHom R PadicInt.toZMod
  let N : OpenNormalSubgroup H := ⟨⟨χ.ker, hχ⟩, χ.normal_ker⟩
  obtain ⟨n, hn⟩ := (Iwasawa.eventually_ideal_pow_subset (J := Iwasawa.augmentationIdeal p H)
    Ideal.IsPrime.ne_top' ((Iwasawa.isOpen_openIdeal (p := p) N 1).mem_nhds (zero_mem _))).exists
  have mem (l : List H) : (l.map (Iwasawa.of p · - 1)).prod ∈ Iwasawa.augmentationIdeal p H ^ l.length := by
    induction l with
    | nil => simp [Submodule.pow_zero]
    | cons x l ih =>
      rw [List.length_cons, Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (Iwasawa.of_sub_one_mem x) ih
  refine ⟨n, fun l hl => ?_⟩
  obtain ⟨b, hb⟩ := Iwasawa.exists_proj_eq_smul (Iwasawa.mem_openIdeal.1 (hn (hl ▸ mem l)))
  have := Iwasawa.eval_eq_lift_proj χ hχ N le_rfl (l.map (Iwasawa.of p · - 1)).prod
  rw [hb, ← Iwasawa.eval_eq_lift_proj χ hχ, map_smul, pow_one, Nat.cast_smul_eq_nsmul,
    ← Nat.cast_smul_eq_nsmul (ZMod p)] at this
  simpa [map_list_prod, Function.comp_def] using this

theorem exists_flagIdeal_pow (hτ : IsOpen (τ.ker : Set H)) : ∃ n, ∀ a ∈ flagIdeal τ Y ^ n, a = 0 := by
  have mul {m : ℕ} {v : V} {Z : Submodule (ZMod p) V}
      (h : ∀ a ∈ flagIdeal τ Y, ∀ b ∈ flagIdeal τ Y ^ m, a.1 (b.1 v) ∈ Z) :
      ∀ a ∈ flagIdeal τ Y ^ (m + 1), a.1 v ∈ Z := fun a ha => by
    rw [Ideal.IsTwoSided.pow_succ] at ha
    exact Submodule.mul_induction_on ha h fun _ _ => Z.add_mem
  have key (n : ℕ) (v : V) (hv : ∀ l : List H, l.length = n → (l.map (τ · - 1)).prod v = 0) :
      ∀ a ∈ flagIdeal τ Y ^ (2 * n), a.1 v = 0 := by
    induction n generalizing v with
    | zero => simp [show v = 0 from hv [] rfl]
    | succ n ih =>
      refine mul (m := 2 * n + 1) (Z := ⊥) fun a ha b hb => ha.2 _ (mul (fun c hc d hd => hc.1 _ fun w => ?_) b hb)
      rw [d.2.1, ← sub_eq_zero, ← map_sub]
      exact ih _ (fun l hl => by simpa using hv (l ++ [w]) (by simpa)) d hd
  obtain ⟨n, hn⟩ := exists_prod_sub_one_eq_zero p τ hτ
  exact ⟨2 * n, fun a ha => Subtype.ext (LinearMap.ext fun v => key n v (fun l hl => by rw [hn l hl]; rfl) a ha)⟩

variable {τ Y} in
theorem exists_val_eq_one (r : Γ →* flagRing τ Y) (hτ : IsOpen (τ.ker : Set H)) (P : Γ → Prop)
    (start : ∃ c, P c ∧ (r c - 1) ^ 1 ∈ flagIdeal τ Y)
    (step : ∀ c, P c → ∃ γ, P ⁅γ, ⁅γ, ⁅γ, c⁆⁆⁆ ∧ (r γ - 1) ^ 2 ∈ flagIdeal τ Y) : ∃ c, P c ∧ (r c).1 = 1 := by
  have key (d : ℕ) : ∃ c, P c ∧ r c - 1 ∈ flagIdeal τ Y ^ (d + 1) := by
    induction d with
    | zero => simpa only [zero_add, Submodule.pow_one, pow_one] using start
    | succ d ih =>
      obtain ⟨c, hP, hc⟩ := ih
      obtain ⟨γ, hP, hγ⟩ := step c hP
      exact ⟨_, hP, tripleCommutator_sub_one_mem r _ hγ hc⟩
  obtain ⟨n, hn⟩ := exists_flagIdeal_pow τ Y hτ
  obtain ⟨c, hP, hc⟩ := key n
  exact ⟨c, hP, congrArg Subtype.val (sub_eq_zero.1 (hn _ (Ideal.pow_le_pow_right n.le_succ hc)))⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Span
