import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Cusps
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.PointPushing.Loops
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.PointPushing.Handle

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Push
open Function SurfaceGroup
open scoped Pointwise

variable {g n : ℕ} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [TotallyDisconnectedSpace E]

theorem word_mem [DiscreteTopology E] {S : Subgroup E} {u v : E} (hu : u ∈ S) (hv : v ∈ S) (w : Tripod) :
    word u v w ∈ S :=
  denseRange_η.induction_on w ((isClosed_discrete (S : Set E)).preimage (map_continuous _)) <|
    mem_of_generators (S.comap ((word u v).1.comp η)) (by simp) (by simp) fun i =>
      show word u v (η (c i)) ∈ S by fin_cases i <;> simp [Tripod.c_two, hu, hv, mul_mem]

@[scoped simp] theorem one_power : ∀ m, power (1 : E) m = 1 := Completion.ext (by simp)

variable (g n) in
abbrev lastInertia : Subgroup (ProSurface g (n + 1)) := inertia g (.last n)

theorem mem_lastInertia {w} : w ∈ lastInertia g n ↔ ∃ m, power (η τ) m = w := mem_inertia

@[simp] theorem τ_zpow_mem (e : ℤ) : η τ ^ e ∈ lastInertia g n := mem_lastInertia.2 ⟨η (.ofAdd e), by simp⟩

@[simp] theorem τ_mem : η τ ∈ lastInertia g n := by simpa only [zpow_one] using τ_zpow_mem 1

theorem apply_of_mem_lastInertia {f : Aut (ProSurface g (n + 1))} (hf : f (η τ) = η τ) {w}
    (hw : w ∈ lastInertia g n) : f w = w := by
  obtain ⟨m, rfl⟩ := mem_lastInertia.1 hw
  simp [hf]

variable (hyp : 2 < 2 * g + n)
include hyp

theorem word_injective (x : Letter g n) : Injective (word (η (gen x)) (η τ)) := by
  intro w w' e
  obtain ⟨y, hy, -⟩ := exists_letter hyp x x
  have := @free_injective _ _ hyp _ _ hy (word (η (.of 0)) (η (.of 2)) w) (word (η (.of 0)) (η (.of 2)) w')
    (by simpa using e)
  simpa using congr(hat (FreeGroup.lift ![(c 0 : SurfaceGroup 0 3), 1, c 1]) $this)

theorem gen_notMem (x : Letter g n) : η (gen x) ∉ lastInertia g n := fun h => by
  obtain ⟨m, hm⟩ := mem_lastInertia.1 h
  have := @word_injective _ _ hyp x (η (c 0)) (power (η (c 1)) m) (by simp [hm])
  simpa using congr(word (Multiplicative.ofAdd (1 : ZMod 2)) 1 $this)

theorem τ_ne_one (x : Letter g n) : η (τ (g := g) (n := n)) ≠ 1 := fun h => by
  have := @word_injective _ _ hyp x (η (c 1)) 1 (by simp [h])
  simpa using congr(word 1 (Multiplicative.ofAdd (1 : ZMod 2)) $this)

theorem eq_of_mul_mul_eq {z p q p' q' : ProSurface g (n + 1)} (hz : z ∉ lastInertia g n)
    (hp : p ∈ lastInertia g n) (hq : q ∈ lastInertia g n) (hp' : p' ∈ lastInertia g n)
    (hq' : q' ∈ lastInertia g n) (h : p * z * q = p' * z * q') : p = p' ∧ q = q' := by
  suffices q = q' by simpa [this] using h
  by_contra hne
  refine hz (inertia_malnormal (j := .last n) (by omega) (mt mul_inv_eq_one.1 hne) (mul_mem hq (inv_mem hq')) ?_).2
  rw [eq_inv_mul_of_mul_eq h]
  simpa [mul_assoc] using mul_mem (inv_mem hp) hp'

theorem exists_word_of_push (x : Letter g n) {w γ : ProSurface g (n + 1)} (hγ : γ ∈ lastInertia g n)
    (h : hatAut (push x) w = γ * w * γ⁻¹) : ∃ v, word (η (gen x)) (η τ) v = w := by
  refine mem_of_finite_quotients (S := Set.range (word (η (gen x)) (η τ)))
    (isCompact_range (map_continuous _)).isClosed fun G _ _ _ _ q _ => ?_
  set A := (word (η (gen x)) (η τ)).range.map q.1
  have hx : q (η (gen x)) ∈ A := ⟨_, ⟨_, word_x ..⟩, rfl⟩
  have hτ : q (η τ) ∈ A := ⟨_, ⟨_, word_y ..⟩, rfl⟩
  obtain ⟨E, _, _, π, ι, m, hι, hm, hk, hA⟩ := exists_centraliser A
  have comm {z} (hz : z ∈ A) : Commute m (ι z) := (hA _).2 (by rwa [hι])
  obtain ⟨z, hz⟩ := exists_block hyp x
  obtain ⟨C, _, _, φ, ht, hv, -, hq⟩ := exists_lift π (q.1.comp η) (fun y => m * ι (q (η (gen y))))
    (ι (q (η τ))) (fun y => by simp [hι, hm]) (hι _) z
  let : TopologicalSpace (E ≀ᵣ C) := ⊥
  have : DiscreteTopology (E ≀ᵣ C) := ⟨rfl⟩
  have order (i j : ℤ) : φ (τ ^ i * gen x * τ ^ j) ^ Nat.card G = constant m⁻¹ := by
    have : φ (τ ^ i * gen x * τ ^ j) = constant (m * ι (q (η τ) ^ i * q (η (gen x)) * q (η τ) ^ j)) := by
      simp [ht, hv x hz.symm, ← mul_assoc, (((comm hτ).map (constant (C := C))).zpow_right i).eq]
    rw [this, ← map_pow, (comm (mul_mem (mul_mem (zpow_mem hτ i) hx) (zpow_mem hτ j))).mul_pow,
      ← map_pow ι, pow_card_eq_one', map_one, mul_one, hk]
  have hl (y) : φ (left x y) ^ Nat.card G = constant m⁻¹ := by
    obtain ⟨e, he | he⟩ := left_eq x y
    exacts [by simpa [he] using order e 0, by simpa [he] using order 0 e]
  have hr (y) : φ (right x y) ^ Nat.card G = constant m⁻¹ := by
    unfold right; split_ifs; exacts [by simpa using order 0 0, hl y]
  have inner : ∀ w, Completion.lift φ (hatAut (push x ^ Nat.card G) w) =
      constant m⁻¹ * Completion.lift φ w * (constant m⁻¹)⁻¹ := Completion.ext <| by
    simp only [hatAut_η, Completion.lift_η]
    exact ext_gen (f := φ.comp (push x ^ Nat.card G).toMonoidHom)
      (f' := (MulAut.conj (constant m⁻¹)).toMonoidHom.comp φ) fun y => by simp [push_pow_gen, hl, hr]
  have iterate (k : ℕ) : hatAut (push x ^ k) w = γ ^ k * w * (γ ^ k)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, Aut.mul_apply, ih]
      simp [h, apply_of_mem_lastInertia (f := hatAut (push x)) (by simp) hγ, pow_succ, mul_assoc]
  have hγk : Completion.lift φ γ ^ Nat.card G = 1 := by
    obtain ⟨e, rfl⟩ := mem_lastInertia.1 hγ
    refine Completion.ext (f := fun e => Completion.lift φ (power (η τ) e) ^ Nat.card G) (f' := 1)
      (fun e => ?_) (by fun_prop) continuous_const e
    rw [map_power, power_η, Completion.lift_η, ht, ← map_zpow, ← map_zpow, ← map_pow, ← map_pow]
    simp
  have coordinate : ∀ w, π ((Completion.lift φ w).left 1) = q w := Completion.ext (by simp [hq])
    ((continuous_of_discreteTopology (f := fun p : E ≀ᵣ C => π (p.left 1))).comp (map_continuous _))
  have := congr($(inner w).left 1)
  rw [iterate] at this
  change q w ∈ A
  rw [← coordinate, ← hA, commute_iff_eq]
  simpa [hγk, mul_assoc, eq_inv_mul_iff_mul_eq] using this

section commuting
variable {β : Aut (ProSurface g (n + 1))} (hβ : ∀ x, Commute (hatAut (push x)) β)
include hβ

theorem exists_word_apply {x : Letter g n} {w} (h : push x w = w) : ∃ v, word (η (gen x)) (η τ) v = β (η w) :=
  exists_word_of_push hyp x (one_mem _) (by simpa [h] using congr($((hβ x).eq) (η w)))

theorem word_identity {x y : Letter g n} (h : y ≠ x) {v} (hv : word (η (gen y)) (η τ) v = β (η (gen y)))
    (κ : ProSurface g (n + 1) →ₜ* E) (δ : E) :
    word (κ (η (left x y)) * δ * (κ (η (right x y)))⁻¹) (κ (η τ)) v =
      κ (β (η (left x y))) * word δ (κ (η τ)) v * (κ (β (η (right x y))))⁻¹ := by
  obtain ⟨L, hL⟩ := exists_word_apply hyp (β := 1) (by simp) (x := x) (pushEnd_left_and_right x y 1).1
  obtain ⟨R, hR⟩ := exists_word_apply hyp (β := 1) (by simp) (x := x) (pushEnd_left_and_right x y 1).2
  obtain ⟨L', hL'⟩ := exists_word_apply hyp hβ (x := x) (pushEnd_left_and_right x y 1).1
  obtain ⟨R', hR'⟩ := exists_word_apply hyp hβ (x := x) (pushEnd_left_and_right x y 1).2
  rw [Aut.one_apply] at hL hR
  let j := word (η (.of 0 : FreeGroup (Fin 3))) (η (.of 2))
  have := @free_injective _ _ hyp _ _ h (word (j L * η (.of 1) * (j R)⁻¹) (η (.of 2)) v)
    (j L' * word (η (.of 1)) (η (.of 2)) v * (j R')⁻¹)
    (by simpa [j, hL, hR, hL', hR', push_gen, ← hv] using congr($((hβ x).eq) (η (gen y))))
  rw [← hL', ← hR', ← hL, ← hR]
  simpa [j] using congr(Completion.lift (FreeGroup.lift ![κ (η (gen x)), δ, κ (η τ)]) $this)

variable (hc : ∀ w, β w ∈ lastInertia g n ↔ w ∈ lastInertia g n)
include hc

theorem apply_left_mem {x y : Letter g n} (h : y ≠ x) :
    β (η (left x y)) ∈ DoubleCoset.doubleCoset (η (right x y)) (lastInertia g n) (lastInertia g n) := by
  classical
  have cpt : IsCompact (lastInertia g n : Set (ProSurface g (n + 1))) :=
    (Subgroup.isClosed_topologicalClosure _).isCompact
  refine mem_of_finite_quotients ((cpt.mul isCompact_singleton).mul cpt).isClosed fun G _ _ _ _ q _ => ?_
  let : TopologicalSpace (Equiv.Perm (Option G)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Option G)) := ⟨rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ProSurface g (n + 1) →ₜ* Equiv.Perm (Option G), ∀ w o, κ w o = o.map (q w * ·) :=
    ⟨.comp ⟨MulAction.toPermHom G _, continuous_of_discreteTopology⟩ q, fun _ _ => rfl⟩
  set δ := Equiv.swap none (some (1 : G))
  set S := (lastInertia g n).map q.1
  have hS : q (η τ) ∈ S := ⟨_, τ_mem, rfl⟩
  obtain ⟨v, hv⟩ := exists_word_apply hyp hβ (push_self y)
  have support (e : ℤ) (R) : ∀ s ∈ word (κ (η τ ^ e * R) * δ * (κ R)⁻¹) (κ (η τ)) v none, s * (q R)⁻¹ ∈ S := by
    let Z : Set (Option G) := {o | ∀ s ∈ o, s * (q R)⁻¹ ∈ S}
    have ht : κ (η τ) ∈ MulAction.stabilizer _ Z := MulAction.mem_stabilizer_set.2 fun o => by
      cases o <;> simp [Z, hκ, mul_assoc, S.mul_mem_cancel_left hS]
    have hδ : κ R * δ * (κ R)⁻¹ ∈ MulAction.stabilizer _ Z := by
      rw [← Equiv.swap_apply_apply, MulAction.mem_stabilizer_set]
      intro o
      rw [Equiv.Perm.smul_def, Equiv.swap_apply_def]
      split_ifs with h h <;> simp [Z, hκ, h]
    exact (MulAction.mem_stabilizer_set.1 (word_mem (u := κ (η τ ^ e * R) * δ * (κ R)⁻¹)
      (by simpa only [map_mul, map_zpow, mul_assoc] using mul_mem (zpow_mem ht e) hδ) ht v) none).2 (by simp [Z])
  obtain ⟨s, hs⟩ : ∃ s, word δ (κ (η τ)) v none = some s := by
    refine Option.ne_none_iff_exists'.1 fun fix => ?_
    obtain ⟨v', hv'⟩ := exists_word_apply hyp (fun x => (hβ x).inv_right) (push_self y)
    obtain ⟨m, hm⟩ := mem_lastInertia.1 ((hc _).2 τ_mem)
    have e := @word_injective _ _ hyp y (word v (power (η (c 1)) m) v') (η (c 0))
      (by simpa [hv, hm] using congr(β $hv'))
    have : word (word δ (κ (η τ)) v) (κ (power (η τ) m)) v' = δ := by simpa using congr(word δ (κ (η τ)) $e)
    have : δ ∈ MulAction.stabilizer _ (none : Option G) := by rw [← this]; exact word_mem fix (hκ _ none) v'
    simp [δ] at this
  obtain ⟨s, hs', rfl⟩ : s ∈ S := by simpa [hs] using support 0 1
  obtain ⟨e, he⟩ := left_eq_mul_right x y
  have := support e (η (right x y))
  rw [← map_zpow η, ← map_mul η, ← he, word_identity hyp hβ h hv, ← map_inv κ] at this
  obtain ⟨p, hp, e⟩ := this (q (β (η (left x y))) * q s) (by simp [hκ, hs, -map_inv])
  exact ⟨p * η (right x y) * s⁻¹, DoubleCoset.mem_doubleCoset.2 ⟨p, hp, _, (lastInertia g n).inv_mem hs', rfl⟩,
    by simp [show q p = _ from e]⟩

theorem exists_apply_gen (x : Letter g n) :
    ∃ p ∈ lastInertia g n, ∃ q ∈ lastInertia g n, β (η (gen x)) = p * η (gen x) * q := by
  obtain ⟨y, hy, -⟩ := exists_letter hyp x x
  let D := DoubleCoset.mk (lastInertia g n) (lastInertia g n)
  have hD {p} (hp : p ∈ lastInertia g n) (z) : D (p * z) = D z ∧ D (z * p) = D z :=
    ⟨((DoubleCoset.eq ..).2 ⟨p, hp, 1, one_mem _, by simp⟩).symm,
      ((DoubleCoset.eq ..).2 ⟨1, one_mem _, p, hp, by simp⟩).symm⟩
  obtain ⟨k, hk⟩ := left_eq_mul_right x y
  have : D (η (left x y)) = D (β (η (left x y))) := .trans (b := D (η (right x y))) (by simp [hk, hD (τ_zpow_mem k)])
    ((DoubleCoset.eq ..).2 (DoubleCoset.mem_doubleCoset.1 (apply_left_mem hyp hβ hc hy)))
  refine (DoubleCoset.eq ..).1 (show D _ = D _ from ?_)
  obtain ⟨e, he | he⟩ := left_eq x y <;>
    simpa [he, hD (τ_zpow_mem e), hD (zpow_mem ((hc _).2 τ_mem) e)] using this

theorem exists_conj_gen (y : Letter g n) : ∃ p ∈ lastInertia g n, β (η (gen y)) = p * η (gen y) * p⁻¹ ∧
    ∀ x, y ≠ x → β (η (left x y)) = p * η (left x y) * p⁻¹ := by
  obtain ⟨p, hp, q, hq, hy⟩ := exists_apply_gen hyp hβ hc y
  obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro (mem_lastInertia.1 hp) (mem_lastInertia.1 hq)
  have key (x) (h : y ≠ x) (δ) : p * (η (left x y) * δ * (η (right x y))⁻¹) * q =
      β (η (left x y)) * (p * δ * q) * (β (η (right x y)))⁻¹ := by
    have := word_identity hyp hβ h (v := power (η (c 1)) i * η (c 0) * power (η (c 1)) j)
      (by simp [hi, hj, hy]) (.id (ProSurface g (n + 1))) δ
    simpa [hi, hj] using this
  have hL (x) (h : y ≠ x) : β (η (left x y)) = p * η (left x y) * p⁻¹ :=
    eq_mul_inv_of_mul_eq <| innerAut_injective (by omega) <| Aut.ext fun δ => by
      simpa [mul_assoc] using congr($(key x h δ) * $(key x h 1)⁻¹).symm
  refine ⟨p, hp, ?_, hL⟩
  obtain ⟨x, hx⟩ := exists_block hyp y
  have h : y ≠ x := mt (congrArg block) hx.symm
  have hz : η (left x y) ∉ lastInertia g n := by
    obtain ⟨e, he | he⟩ := left_eq x y <;> simpa [he, mul_mem_cancel_left (τ_zpow_mem e),
      mul_mem_cancel_right (τ_zpow_mem e)] using gen_notMem hyp x
  have := (eq_of_mul_mul_eq hyp hz (mul_mem hq hp) (one_mem _) (one_mem _) (mul_mem hq hp)
    (by simpa [right, hx, hL x h, mul_assoc] using congr($(key x h 1) * p * η (left x y)))).1
  rw [hy, eq_inv_of_mul_eq_one_left this]

theorem eq_innerAut_of_commute : ∃ γ ∈ lastInertia g n, β = inn γ := by
  obtain ⟨y⟩ : Nonempty (Letter g n) := Fintype.card_pos_iff.1 (by simp; omega)
  obtain ⟨p, hp, hy, hL⟩ := exists_conj_gen hyp hβ hc y
  refine ⟨p, hp, Aut.ext <| Completion.ext <| ext_gen (f := β.hom.1.comp η) (f' := (inn p).hom.1.comp η) fun x => ?_⟩
  rcases eq_or_ne y x with rfl | h
  · exact hy
  obtain ⟨r, hr, hx, -⟩ := exists_conj_gen hyp hβ hc x
  suffices r = p from this ▸ hx
  obtain ⟨e, he | he⟩ := left_eq x y <;> have ht := (hc _).2 (τ_zpow_mem e)
  · exact inv_injective (eq_of_mul_mul_eq hyp (gen_notMem hyp x) (mul_mem ht hr) (inv_mem hr)
      (mul_mem hp (τ_zpow_mem e)) (inv_mem hp) (by simpa [he, hx, mul_assoc] using hL x h)).2
  · exact (eq_of_mul_mul_eq hyp (gen_notMem hyp x) hr (mul_mem (inv_mem hr) ht) hp
      (mul_mem (τ_zpow_mem e) (inv_mem hp)) (by simpa [he, hx, mul_assoc] using hL x h)).1

end commuting

theorem eq_innerAut_of_commutator {β : Aut (ProSurface g (n + 1))}
    (hc : ∀ w, β w ∈ lastInertia g n ↔ w ∈ lastInertia g n)
    (hβ : ∀ x, ∃ γ ∈ lastInertia g n, hatAut (push x) * β = inn γ * β * hatAut (push x)) :
    ∃ γ ∈ lastInertia g n, β = inn γ := by
  refine eq_innerAut_of_commute hyp (fun x => ?_) hc
  obtain ⟨γ, hγ, h⟩ := hβ x
  have hx : hatAut (push x) (β (η (gen x))) = γ * β (η (gen x)) * γ⁻¹ := by simpa using congr($h (η (gen x)))
  obtain ⟨v, hv⟩ := exists_word_of_push hyp x hγ hx
  obtain ⟨rfl, -⟩ := eq_of_mul_mul_eq hyp (mt (hc _).1 (gen_notMem hyp x)) hγ (inv_mem hγ) (one_mem _) (one_mem _)
    (by rw [← hx, ← hv]; simp)
  simpa [commute_iff_eq] using h

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Push
