import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem index_eq_relIndex_range_mul_relIndex_ker {A C : Type*} [AddCommGroup A] [AddCommGroup C] (φ : A →+ C)
    (B : AddSubgroup A) : B.index = (B.map φ).relIndex φ.range * B.relIndex φ.ker := by
  rw [← AddSubgroup.relIndex_mul_index (le_sup_left : B ≤ B ⊔ φ.ker),
    AddSubgroup.relIndex_sup_left, ← AddSubgroup.comap_map_eq, AddSubgroup.index_comap, mul_comm]

theorem relIndex_mul_relIndex_eq_of_diamond {A : Type*} [AddCommGroup A] {H1 H2 H3 H4 : AddSubgroup A}
    (h12 : H1 ≤ H2) (h24 : H2 ≤ H4) (h13 : H1 ≤ H3) (h34 : H3 ≤ H4) :
    H1.relIndex H2 * H2.relIndex H4 = H1.relIndex H3 * H3.relIndex H4 := by
  rw [AddSubgroup.relIndex_mul_relIndex _ _ _ h12 h24, AddSubgroup.relIndex_mul_relIndex _ _ _ h13 h34]

theorem sum_range_natCast_eq_sum_zmod₂ {m : ℕ} [NeZero m] (h : ZMod m → ℤ) :
    ∑ i ∈ Finset.range m, h (i : ZMod m) = ∑ r : ZMod m, h r := by
  refine Finset.sum_nbij' (fun i => (i : ZMod m)) (fun r => r.val) ?_ ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro r _; simpa using ZMod.val_lt r
  · intro i hi
    simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range, Finset.mem_coe] at hi
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  · intro r _; simp [ZMod.natCast_zmod_val]
  · intro i _; rfl

theorem pow_apply_eq_zmod_shift {J A : Type} [AddCommGroup A] {m : ℕ} (σ : Module.End ℤ A)
    (π : (J × ZMod m → ℤ) →ₗ[ℤ] A)
    (eqv : ∀ x, π (fun s => x (s.1, s.2 - 1)) = σ (π x)) (x : J × ZMod m → ℤ) (i : ℕ) :
    (σ ^ i) (π x) = π (fun s => x (s.1, s.2 - i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, ← eqv]
    congr 1
    funext s
    simp only [Nat.cast_succ]
    congr 2
    ring

theorem sum_pow_apply_eq_zmod_sum {J A : Type} [AddCommGroup A] {m : ℕ} [NeZero m] (σ : Module.End ℤ A)
    (π : (J × ZMod m → ℤ) →ₗ[ℤ] A)
    (eqv : ∀ x, π (fun s => x (s.1, s.2 - 1)) = σ (π x)) (x : J × ZMod m → ℤ) :
    (∑ i ∈ Finset.range m, σ ^ i) (π x) = π (fun s => ∑ r : ZMod m, x (s.1, r)) := by
  rw [LinearMap.sum_apply]
  simp_rw [pow_apply_eq_zmod_shift σ π eqv x]
  rw [← map_sum]
  congr 1
  funext s
  rw [Finset.sum_apply]
  exact (sum_range_natCast_eq_sum_zmod₂ (fun r => x (s.1, s.2 - r))).trans
    (Equiv.sum_comp (Equiv.subLeft s.2) (fun r => x (s.1, r)))

theorem sum_zmod_shift_sub_eq_zero {J : Type} {m : ℕ} [NeZero m] (y : J × ZMod m → ℤ) (j : J) :
    ∑ r : ZMod m, (y (j, r - 1) - y (j, r)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.subRight (1 : ZMod m)) (fun r => y (j, r))

theorem sum_zmod_const_mul {J : Type} {m : ℕ} [NeZero m] (ρ : J → ℤ) (t : ℤ) (j : J) :
    ∑ r : ZMod m, (fun s : J × ZMod m => t * ρ s.1) (j, r) = m * t * ρ j := by
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem exists_eq_shift_sub_of_sum_zmod_eq_zero {J : Type} {m : ℕ} [NeZero m] (x : J × ZMod m → ℤ)
    (hx : ∀ j, ∑ r : ZMod m, x (j, r) = 0) :
    ∃ y : J × ZMod m → ℤ, x = fun s => y (s.1, s.2 - 1) - y s := by
  refine ⟨fun s => -∑ k ∈ Finset.range (s.2.val + 1), x (s.1, (k : ZMod m)), ?_⟩
  funext ⟨j, s⟩
  dsimp only
  rcases Nat.eq_zero_or_pos s.val with h0 | hpos
  · have hs : s = 0 := (ZMod.val_eq_zero s).mp h0
    subst hs
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    have e : (0 : ZMod m) - 1 = ((m - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub hm, ZMod.natCast_self, Nat.cast_one]
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt (by omega) one_pos),
      Nat.sub_add_cancel hm, sum_range_natCast_eq_sum_zmod₂ (fun r => x (j, r)), hx j, ZMod.val_zero]
    simp
  · have e : s - 1 = ((s.val - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hpos), ZMod.natCast_zmod_val, Nat.cast_one]
    rw [e, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt s)),
      Nat.sub_add_cancel (Nat.succ_le_of_lt hpos), Finset.sum_range_succ _ s.val,
      ZMod.natCast_zmod_val]
    ring

theorem herbrand_le {A J : Type} [AddCommGroup A] [Fintype J] {m : ℕ} [NeZero m]
    (σ : Module.End ℤ A) (hσ : σ ^ m = 1) (π : (J × ZMod m → ℤ) →ₗ[ℤ] A)
    (eqv : ∀ x, π (fun s => x (s.1, s.2 - 1)) = σ (π x))
    (fi : (LinearMap.range π).toAddSubgroup.FiniteIndex) (ρ : J → ℤ) (hρ : ρ ≠ 0)
    (ker : ∀ x, π x = 0 ↔ ∃ t : ℤ, x = fun s => t * ρ s.1) :
    m ≤ (LinearMap.range (σ - 1)).toAddSubgroup.relIndex
      (LinearMap.ker (∑ i ∈ Finset.range m, σ ^ i)).toAddSubgroup := by
  classical
  rw [LinearMap.range_toAddSubgroup, LinearMap.ker_toAddSubgroup]
  set B : AddSubgroup A := (LinearMap.range π).toAddSubgroup with hBdef
  set f' : A →+ A := (σ - 1).toAddMonoidHom with hf'
  set N' : A →+ A := (∑ i ∈ Finset.range m, σ ^ i).toAddMonoidHom with hN'
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hρ
  have hj0' : ρ j0 ≠ 0 := hj0
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hmemB : ∀ a, a ∈ B ↔ ∃ x, π x = a := by
    intro a; simp [B]
  have hf'app : ∀ a, f' a = σ a - a := by intro a; simp [f']
  have hN'app : ∀ x, N' (π x) = π (fun s => ∑ r : ZMod m, x (s.1, r)) :=
    fun x => sum_pow_apply_eq_zmod_sum σ π eqv x
  have hfπ : ∀ y, f' (π y) = π (fun s => y (s.1, s.2 - 1) - y s) := by
    intro y; rw [hf'app, ← eqv, ← map_sub]; rfl
  have hgeom : (∑ i ∈ Finset.range m, σ ^ i) * (σ - 1) = 0 := by
    rw [geom_sum_mul, hσ, sub_self]
  have hgeom' : (σ - 1) * (∑ i ∈ Finset.range m, σ ^ i) = 0 := by
    rw [← hgeom, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_mul, mul_sub, one_mul, mul_one, ← pow_succ, ← pow_succ']
  have hNf : ∀ a, N' (f' a) = 0 := by
    intro a
    show (∑ i ∈ Finset.range m, σ ^ i) ((σ - 1) a) = 0
    rw [← Module.End.mul_apply, hgeom]; rfl
  have hfN : ∀ a, f' (N' a) = 0 := by
    intro a
    show (σ - 1) ((∑ i ∈ Finset.range m, σ ^ i) a) = 0
    rw [← Module.End.mul_apply, hgeom']; rfl
  have hrfN : f'.range ≤ N'.ker := by
    rintro _ ⟨a, rfl⟩; exact (AddMonoidHom.mem_ker).mpr (hNf a)
  have hrNf : N'.range ≤ f'.ker := by
    rintro _ ⟨a, rfl⟩; exact (AddMonoidHom.mem_ker).mpr (hfN a)
  have hfB : B.map f' ≤ B := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := AddSubgroup.mem_map.mp ha
    obtain ⟨x, rfl⟩ := (hmemB b).mp hb
    exact (hmemB _).mpr ⟨_, (hfπ x).symm⟩
  have hNB : B.map N' ≤ B := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := AddSubgroup.mem_map.mp ha
    obtain ⟨x, rfl⟩ := (hmemB b).mp hb
    exact (hmemB _).mpr ⟨_, (hN'app x).symm⟩
  have hkerS : ∀ z, π z = 0 → ∃ t : ℤ, ∀ j, ∑ r : ZMod m, z (j, r) = m * t * ρ j := by
    intro z hz
    obtain ⟨t, rfl⟩ := (ker z).mp hz
    exact ⟨t, fun j => sum_zmod_const_mul ρ t j⟩
  have hmemfB : ∀ z, π z ∈ B.map f' ↔ ∃ u : ℤ, ∀ j, ∑ r : ZMod m, z (j, r) = m * u * ρ j := by
    intro z
    constructor
    · intro hz
      obtain ⟨b, hb, hbz⟩ := AddSubgroup.mem_map.mp hz
      obtain ⟨y, rfl⟩ := (hmemB b).mp hb
      rw [hfπ] at hbz
      have h0 : π (z - fun s : J × ZMod m => y (s.1, s.2 - 1) - y s) = 0 := by
        rw [map_sub, hbz, sub_self]
      obtain ⟨u, hu⟩ := hkerS _ h0
      refine ⟨u, fun j => ?_⟩
      have := hu j
      simp only [Pi.sub_apply] at this
      rw [Finset.sum_sub_distrib, sum_zmod_shift_sub_eq_zero y j, sub_zero] at this
      exact this
    · rintro ⟨u, hu⟩
      have hw : ∀ j, ∑ r : ZMod m, (z - fun s : J × ZMod m => u * ρ s.1) (j, r) = 0 := by
        intro j
        simp only [Pi.sub_apply, Finset.sum_sub_distrib]
        rw [hu j, ← sum_zmod_const_mul ρ u j]
        exact sub_self _
      obtain ⟨y, hy⟩ := exists_eq_shift_sub_of_sum_zmod_eq_zero _ hw
      have hz : z = (fun s : J × ZMod m => u * ρ s.1) + fun s : J × ZMod m => y (s.1, s.2 - 1) - y s := by
        rw [← hy]; abel
      refine AddSubgroup.mem_map.mpr ⟨π y, (hmemB _).mpr ⟨y, rfl⟩, ?_⟩
      rw [hfπ, hz, map_add, (ker _).mpr ⟨u, rfl⟩, zero_add]
  have h0B : B ⊓ f'.ker ≤ B.map N' := by
    intro b hb
    obtain ⟨hbB, hbk⟩ := AddSubgroup.mem_inf.mp hb
    obtain ⟨x, rfl⟩ := (hmemB b).mp hbB
    have hk : π (fun s => x (s.1, s.2 - 1) - x s) = 0 := by
      rw [← hfπ]; exact (AddMonoidHom.mem_ker).mp hbk
    obtain ⟨t, ht⟩ := (ker _).mp hk
    have ht0 : t = 0 := by
      have h1 := congrArg (fun w : J × ZMod m → ℤ => ∑ r : ZMod m, w (j0, r)) ht
      simp only at h1
      rw [sum_zmod_shift_sub_eq_zero x j0, sum_zmod_const_mul ρ t j0] at h1
      rcases mul_eq_zero.mp h1.symm with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hm0
        · exact h'
      · exact absurd h hj0'
    have hsh : ∀ j r, x (j, r - 1) = x (j, r) := by
      intro j r
      have := congrFun ht (j, r)
      simp only [ht0, zero_mul] at this
      linarith
    have hnat : ∀ j (k : ℕ), x (j, (k : ZMod m)) = x (j, 0) := by
      intro j k
      induction k with
      | zero => simp
      | succ k ih =>
        have := hsh j ((k + 1 : ℕ) : ZMod m)
        rw [← ih, ← this]
        congr 2
        push_cast; ring
    have hconst : ∀ j r, x (j, r) = x (j, 0) := by
      intro j r
      rw [← ZMod.natCast_zmod_val r]; exact hnat j _
    refine AddSubgroup.mem_map.mpr
      ⟨π (fun s => if s.2 = 0 then x (s.1, 0) else 0), (hmemB _).mpr ⟨_, rfl⟩, ?_⟩
    rw [hN'app]
    congr 1
    funext s
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (hconst s.1 s.2).symm
  set e0 : J × ZMod m → ℤ := fun s => if s.2 = 0 then ρ s.1 else 0 with he0
  have hse0 : ∀ (t : ℤ) j, ∑ r : ZMod m, (t • e0) (j, r) = t * ρ j := by
    intro t j
    simp [e0, Finset.sum_ite_eq']
  have haB : π e0 ∈ B := (hmemB _).mpr ⟨e0, rfl⟩
  have haN : π e0 ∈ N'.ker := by
    refine (AddMonoidHom.mem_ker).mpr ?_
    rw [hN'app]
    refine (ker _).mpr ⟨1, ?_⟩
    funext s
    have := hse0 1 s.1
    simp only [one_smul] at this
    rw [this, one_mul]
  have hsup : B ⊓ N'.ker = B.map f' ⊔ AddSubgroup.zmultiples (π e0) := by
    apply le_antisymm
    · intro b hb
      obtain ⟨hbB, hbk⟩ := AddSubgroup.mem_inf.mp hb
      obtain ⟨x, rfl⟩ := (hmemB b).mp hbB
      have hk := (AddMonoidHom.mem_ker).mp hbk
      rw [hN'app] at hk
      obtain ⟨t, ht⟩ := (ker _).mp hk
      have hcs : ∀ j, ∑ r : ZMod m, x (j, r) = t * ρ j := fun j => congrFun ht (j, 0)
      have h1 : π (x - t • e0) ∈ B.map f' := by
        refine (hmemfB _).mpr ⟨0, fun j => ?_⟩
        simp only [Pi.sub_apply, Finset.sum_sub_distrib]
        rw [hcs j, hse0 t j]; ring
      have h2 : t • π e0 ∈ AddSubgroup.zmultiples (π e0) := AddSubgroup.zsmul_mem_zmultiples _ _
      have := AddSubgroup.add_mem_sup h1 h2
      rwa [map_sub, map_zsmul, sub_add_cancel] at this
    · refine sup_le (le_inf hfB ((AddSubgroup.map_le_range _ _).trans hrfN)) ?_
      exact (AddSubgroup.zmultiples_le).mpr (AddSubgroup.mem_inf.mpr ⟨haB, haN⟩)
  have hcomap : (B.map f').comap (zmultiplesHom A (π e0)) = AddSubgroup.zmultiples (m : ℤ) := by
    ext t
    rw [AddSubgroup.mem_comap, zmultiplesHom_apply, ← map_zsmul, hmemfB, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨u, hu⟩
      have := hu j0
      rw [hse0] at this
      exact ⟨u, mul_right_cancel₀ hj0' (by rw [this]; try ring)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, fun j => by rw [hse0]; try ring⟩
  have h1B : (B.map f').relIndex (B ⊓ N'.ker) = m := by
    rw [hsup, AddSubgroup.relIndex_sup_left, ← AddSubgroup.range_zmultiplesHom,
      ← AddSubgroup.index_comap, hcomap, Int.index_zmultiples, Int.natAbs_natCast]
  have cf := relIndex_mul_relIndex_eq_of_diamond (le_inf hNB ((AddSubgroup.map_le_range _ _).trans hrNf))
    (inf_le_right : B ⊓ f'.ker ≤ f'.ker) (AddSubgroup.map_le_range _ _) hrNf
  have cN := relIndex_mul_relIndex_eq_of_diamond (le_inf hfB ((AddSubgroup.map_le_range _ _).trans hrfN))
    (inf_le_right : B ⊓ N'.ker ≤ N'.ker) (AddSubgroup.map_le_range _ _) hrfN
  rw [AddSubgroup.relIndex_eq_one.mpr h0B, AddSubgroup.inf_relIndex_right, one_mul] at cf
  rw [h1B, AddSubgroup.inf_relIndex_right] at cN
  have qf := index_eq_relIndex_range_mul_relIndex_ker f' B
  have qN := index_eq_relIndex_range_mul_relIndex_ker N' B
  have hidx : B.index ≠ 0 := fi.index_ne_zero
  set h1A := f'.range.relIndex N'.ker
  set h0A := N'.range.relIndex f'.ker
  set X := B.relIndex f'.ker
  set Y := B.relIndex N'.ker
  set Pf := (B.map f').relIndex f'.range
  set PN := (B.map N').relIndex N'.range
  have e : h1A * B.index = (m * h0A) * B.index := by
    calc h1A * B.index = (Pf * h1A) * X := by rw [qf]; ring
      _ = (m * Y) * (PN * h0A) := by rw [← cN, ← cf]
      _ = (m * h0A) * (PN * Y) := by ring
      _ = (m * h0A) * B.index := by rw [qN]
  have e' : h1A = m * h0A := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hidx) e
  have h0A0 : h0A ≠ 0 := by
    intro h
    apply hidx
    rw [qf, cf, h, mul_zero, mul_zero]
  rw [e']
  exact Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero h0A0)

end MumfordTateTateForms
