import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Adeles
noncomputable section
namespace ArtinSoluble.L.Op.ZetaEulerProduct
open Matrix Module Classical
variable {k O F : Type} [Field k] [Finite k] [CommRing O] [Field F] {N i : ℕ}

variable (k) in
def subs (m i : ℕ) : ℕ := {W : Submodule k (Fin m → k) | finrank k W = i}.ncard

theorem subs_eq_zero_of_lt {m : ℕ} (h : m < i) : subs k m i = 0 :=
  @Nat.card_of_isEmpty _ ⟨fun ⟨W, (e : _ = i)⟩ => by simpa [e, h.not_ge] using W.finrank_le⟩

def frames (q : ℤ) (m i : ℕ) : ℤ := ∏ j ∈ .range i, (q ^ m - q ^ j)

theorem subs_mul_frames_eq_frames (m i : ℕ) : subs k m i * frames (Nat.card k) i i = frames (Nat.card k) m i := by
  obtain l | l := lt_or_ge m i
  · rw [subs_eq_zero_of_lt l, Nat.cast_zero, zero_mul]; exact (Finset.prod_eq_zero (Finset.mem_range.2 l) (sub_self _)).symm
  have c (V : Type) [AddCommGroup V] [Module k V] [Finite V] {m} (e : finrank k V = m) (l : i ≤ m) :
      Nat.card {s : Fin i → V // LinearIndependent k s} = frames (Nat.card k) m i := by
    have := Fintype.ofFinite k
    rw [card_linearIndependent (e ▸ l), frames, Finset.prod_range, Nat.cast_prod, e]
    exact Finset.prod_congr rfl fun j _ => by rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (by omega))]; simp
  let S := {W : Submodule k (Fin m → k) | finrank k W = i}
  have := Fintype.ofFinite S
  rw [← c (Fin m → k) (by simp) l, ← Nat.card_eq_of_bijective (β := {s : Fin i → Fin m → k // LinearIndependent k s})
    fun x : Σ W : S, {s : Fin i → W.1 // LinearIndependent k s} => ⟨_, x.2.2.map' _ x.1.1.ker_subtype⟩, Nat.card_sigma, Nat.cast_sum,
    Finset.sum_congr rfl fun (W : S) _ => c W.1 W.2 le_rfl, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card]
  · rfl
  refine ⟨fun ⟨W, s⟩ ⟨Z, t⟩ e => ?_, fun s => ⟨⟨⟨_, (finrank_span_eq_card s.2).trans (Fintype.card_fin _)⟩, _, linearIndependent_span s.2⟩, rfl⟩⟩
  replace e : W.1.subtype ∘ s.1 = Z.1.subtype ∘ t.1 := congrArg Subtype.val e
  have (W : S) {s : Fin i → W.1} (h : LinearIndependent k s) : W.1 = .span k (.range (W.1.subtype ∘ s)) := by
    rw [Set.range_comp, Submodule.span_image, h.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin _).trans W.2.symm)]; simp
  obtain rfl : W = Z := Subtype.ext ((this W s.2).trans (e ▸ (this Z t.2).symm))
  exact congrArg _ (Subtype.ext (Subtype.val_injective.comp_left e))

theorem pascal (m i : ℕ) : (subs k (m + 1) (i + 1) : ℤ) = subs k m i + Nat.card k ^ (i + 1) * subs k m (i + 1) := by
  have e := subs_mul_frames_eq_frames (k := k)
  have q1 : (1 : ℤ) < Nat.card k := Nat.one_lt_cast.2 Finite.one_lt_card
  generalize (Nat.card k : ℤ) = q at *
  have s (m) : frames q (m + 1) (i + 1) = frames q m i * (q ^ i * (q ^ m * q - 1)) := by
    simp [frames, Finset.prod_range_succ', pow_succ, ← sub_mul, Finset.prod_mul_distrib, mul_assoc]
  refine mul_right_cancel₀ (b := frames q (i + 1) (i + 1))
    (Finset.prod_pos fun j l => sub_pos.2 (pow_lt_pow_right₀ q1 (Finset.mem_range.1 l))).ne' ?_
  rw [add_mul, mul_assoc, e, e, s, s, ← mul_assoc (subs k m i : ℤ), e, show frames q m (i + 1) = frames q m i * _ from Finset.prod_range_succ ..]
  ring

theorem moebius (Z : Submodule k (Fin N → k)) :
    ∑ i ∈ .range (N + 1), (-1 : ℤ) ^ i * Nat.card k ^ i.choose 2 * {W | W ≤ Z ∧ finrank k W = i}.ncard = if Z = ⊥ then 1 else 0 := by
  have := Fintype.ofFinite k
  obtain ⟨m, f, inj, rfl⟩ : ∃ (m : ℕ) (f : (Fin m → k) →ₗ[k] _), Function.Injective f ∧ LinearMap.range f = Z :=
    ⟨_, Z.subtype ∘ₗ (finBasis k Z).equivFun.symm.toLinearMap, by simp [LinearEquiv.injective], by simp⟩
  have le : m ≤ N := by simpa using LinearMap.finrank_le_finrank_of_injective inj
  have (i : ℕ) : {W | W ≤ LinearMap.range f ∧ finrank k W = i}.ncard = subs k m i := by
    rw [← Set.ncard_preimage_of_injective_subset_range (Submodule.map_injective_of_injective inj)
      fun W h => by exact ⟨_, Submodule.map_comap_eq_self h.1⟩, subs]
    exact congrArg _ (Set.ext fun W => by
      rw [Set.mem_setOf, (W.equivMapOfInjective f inj).finrank_eq]; exact and_iff_right LinearMap.map_le_range)
  have zero (m) : subs k m 0 = 1 := by simp [subs]
  simp only [this, ← Submodule.finrank_eq_zero, LinearMap.finrank_range_of_inj inj]
  obtain _ | m := m
  · simp [Finset.sum_range_succ', zero, subs_eq_zero_of_lt]
  have (n : ℕ) : ∑ i ∈ .range (n + 1), (-1 : ℤ) ^ i * Nat.card k ^ i.choose 2 * subs k (m + 1) i =
      (-1) ^ n * Nat.card k ^ (n + 1).choose 2 * subs k m n := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pascal, Nat.choose_succ_succ' (n + 1)]
      simp; ring
  rw [this, subs_eq_zero_of_lt le]; simp

variable (r : O →+* k) [IsLocalHom r] {ϖ : O}

def lk (x : Matrix (Fin N) (Fin N) O) : Submodule k (Fin N → k) := LinearMap.ker (x.map r).vecMulLinear

theorem lk_mul_eq_comap (x y : Matrix (Fin N) (Fin N) O) : lk r (x * y) = (lk r y).comap (x.map r).vecMulLinear := by ext; simp [lk]

theorem lk_eq_bot_iff_isUnit {x : Matrix (Fin N) (Fin N) O} : lk r x = ⊥ ↔ IsUnit x := by
  rw [isUnit_iff_isUnit_det, ← isUnit_map_iff r, r.map_det, ← isUnit_iff_isUnit_det, ← vecMul_injective_iff_isUnit]
  exact LinearMap.ker_eq_bot

variable (N i ϖ) in
def dm : Matrix (Fin N) (Fin N) O := diagonal fun a => if a.1 < i then ϖ else 1

variable (ker : ∀ a, r a = 0 ↔ ϖ ∣ a) (onto : Function.Surjective r)
include ker

theorem mem_kernel_diagonal_iff {v} : v ∈ lk r (dm N i ϖ) ↔ ∀ a : Fin N, ¬ a.1 < i → v a = 0 := funext_iff.trans <| forall_congr' fun a => by
  by_cases h : a.1 < i <;> simp [dm, vecMul_diagonal, h, ker]

theorem dvd_iff (g : GL (Fin N) O) (x) : g.val * dm N i ϖ ∣ x ↔ lk r (g.val * dm N i ϖ) ≤ lk r x := by
  refine ⟨fun ⟨y, e⟩ => by rw [e, lk_mul_eq_comap r _ y]; exact LinearMap.ker_le_comap _, fun h => ?_⟩
  replace h := Submodule.comap_mono (f := (g⁻¹.val.map r).vecMulLinear) h
  rw [← lk_mul_eq_comap, ← lk_mul_eq_comap, Units.inv_mul_cancel_left] at h
  rw [← g.mul_inv_cancel_left x]
  generalize g⁻¹.val * x = y at h
  have (a b : Fin N) : (if a.1 < i then ϖ else 1) ∣ y a b := by
    split_ifs with l
    · simpa [ker] using congrFun (h ((mem_kernel_diagonal_iff r ker (v := Pi.single a 1)).2 fun _ n => Pi.single_eq_of_ne (by omega) _)) b
    · exact one_dvd _
  choose z e using this
  exact mul_dvd_mul_left _ ⟨.of z, Matrix.ext fun a b => by rw [dm, diagonal_mul]; exact e a b⟩

include onto

theorem rank_iff (le : i ≤ N) (W : Submodule k (Fin N → k)) : finrank k W = i ↔ ∃ g : GL (Fin N) O, lk r (g.val * dm N i ϖ) = W := by
  have rk : finrank k (lk r (dm N i ϖ)) = i := by
    rw [show lk r (dm N i ϖ) = Pi.spanSubset k {a | a.1 < i} by ext; rw [mem_kernel_diagonal_iff r ker, Pi.mem_spanSubset_iff]; rfl, Pi.dim_spanSubset]
    exact Nat.card_eq_fintype_card.trans (Fintype.card_fin_lt_of_le le)
  constructor
  · intro h
    let f := LinearEquiv.ofFinrankEq _ _ (h.trans rk.symm)
    obtain ⟨e, q⟩ := Submodule.exists_linearEquiv_restrict_eq f
    obtain ⟨x, hx⟩ : ∃ x : Matrix (Fin N) (Fin N) O, (x.map r).vecMulLinear = e :=
      (toLinearMapRight' (R := k)).surjective.comp onto.comp_left.comp_left e.toLinearMap
    obtain ⟨g, rfl⟩ := (lk_eq_bot_iff_isUnit r (x := x)).1 (by rw [lk, hx, e.ker])
    refine ⟨g, .symm (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩ <;> rw [lk_mul_eq_comap, hx]
    · exact fun v m => show e v ∈ _ from q ⟨v, m⟩ ▸ (f _).2
    · rw [(e.ofSubmodule' _).finrank_eq, rk, h]
  · rintro ⟨g, rfl⟩
    rw [lk_mul_eq_comap]
    exact ((LinearEquiv.ofInjectiveEndo _ (LinearMap.ker_eq_bot.1 ((lk_eq_bot_iff_isUnit r).2 g.isUnit))).ofSubmodule' _).finrank_eq.trans rk

theorem count (ι : O →+* F) (inj : Function.Injective ι) {π : Fˣ} (hπ : ι ϖ = π) {K : Subgroup (GL (Fin N) F)}
    (hK : K = (GeneralLinearGroup.map ι).range) (x : Matrix (Fin N) (Fin N) F) :
    ∑ i ∈ .range (N + 1), (-1 : ℤ) ^ i * Nat.card k ^ i.choose 2 *
      {y ∈ MulAction.orbit K ((RamanujanSelberg.blockScalarDiagonal i π : GL (Fin N) _) : _ ⧸ K) | ∃ z, ι.mapMatrix z = y.out⁻¹.val * x}.ncard =
        if ∃ g ∈ K, g.val = x then 1 else 0 := by
  have inj : Function.Injective (ι.mapMatrix (m := Fin N)) := Matrix.map_injective inj
  have vm (g : GL (Fin N) O) : (g.map ι).val = ι.mapMatrix g.val := rfl
  let Y (i) (g : GL (Fin N) O) : _ ⧸ K := (g.map ι * RamanujanSelberg.blockScalarDiagonal i π : GL (Fin N) F)
  have val (i) (g : GL (Fin N) O) : (g.map ι * RamanujanSelberg.blockScalarDiagonal i π).val = ι.mapMatrix (g.val * dm N i ϖ) := by
    rw [_root_.map_mul]; exact congrArg (ι.mapMatrix g.val * ·) (by simp [RamanujanSelberg.blockScalarDiagonal, dm, apply_ite ι, hπ])
  have int (i g x) : (∃ z, ι.mapMatrix z = (Y i g).out⁻¹.val * x) ↔ ∃ z, x = ι.mapMatrix (g.val * dm N i ϖ * z) := by
    obtain ⟨⟨_, m⟩, e⟩ := QuotientGroup.mk_out_eq_mul K (g.map ι * RamanujanSelberg.blockScalarDiagonal i π)
    obtain ⟨u, rfl⟩ := hK.le m
    refine u.mulLeft.exists_congr fun z => ?_
    rw [Units.eq_inv_mul_iff_mul_eq, e, Units.val_mul, val, vm, mul_assoc, ← _root_.map_mul, ← _root_.map_mul]; exact eq_comm
  have int' (i g x) : (∃ z, ι.mapMatrix z = (Y i g).out⁻¹.val * ι.mapMatrix x) ↔ lk r (g.val * dm N i ϖ) ≤ lk r x := by
    simp only [int, inj.eq_iff]; exact dvd_iff r ker g x
  have orb (i) : MulAction.orbit K ((RamanujanSelberg.blockScalarDiagonal i π : GL (Fin N) _) : _ ⧸ K) = Set.range (Y i) := by
    subst hK; exact ((MonoidHom.rangeRestrict_surjective _).range_comp _).symm
  simp only [orb]
  by_cases h : ∃ y, ι.mapMatrix y = x
  swap
  · rw [if_neg fun ⟨_, m, e⟩ => by obtain ⟨g, rfl⟩ := hK.le m; exact h ⟨g.val, e⟩]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Set.sep_eq_empty_iff_mem_false.2 (by rintro _ ⟨g, rfl⟩ m; exact ((int ..).1 m).elim fun _ e => h ⟨_, e.symm⟩)]; simp
  obtain ⟨x, rfl⟩ := h
  refine (Finset.sum_congr rfl fun i le => ?_).trans ((moebius (lk r x)).trans (if_congr (by
    simp only [lk_eq_bot_iff_isUnit, hK, MonoidHom.mem_range, exists_exists_eq_and, vm, inj.eq_iff]; rfl) rfl rfl))
  replace le := rank_iff r ker onto (Finset.mem_range_succ_iff.1 le)
  obtain ⟨W, hW⟩ : ∃ W : _ → _, ∀ g, W (Y i g) = lk r (g.val * dm N i ϖ) := ⟨_, Function.FactorsThrough.extend_apply (fun a b e =>
    ((int' ..).1 (e ▸ (int' i b _).2 le_rfl)).antisymm ((int' ..).1 (e ▸ (int' i a _).2 le_rfl))) ⊥⟩
  congr 2
  refine Set.BijOn.ncard_eq (f := W) ⟨?_, ?_, fun Z m => ?_⟩
  · rintro _ ⟨⟨g, rfl⟩, m⟩
    rw [hW]; exact ⟨(int' ..).1 m, (le _).2 ⟨g, rfl⟩⟩
  · rintro _ ⟨⟨a, rfl⟩, -⟩ _ ⟨⟨b, rfl⟩, -⟩ e
    rw [hW, hW] at e
    obtain ⟨u, p⟩ := (dvd_iff r ker _ _).2 e.le
    obtain ⟨v, q⟩ := (dvd_iff r ker _ _).2 e.ge
    have : u * v = 1 := inj ((Units.mul_right_inj (a.map ι * RamanujanSelberg.blockScalarDiagonal i π)).1 (by
      rw [val, ← _root_.map_mul, ← _root_.map_mul, ← mul_assoc, ← p, ← q, mul_one]))
    refine QuotientGroup.eq.2 (hK.ge ⟨⟨u, v, this, mul_eq_one_comm.1 this⟩, eq_inv_mul_of_mul_eq (Units.ext ?_)⟩)
    rw [Units.val_mul, val, val, p, vm, ← _root_.map_mul]
  · obtain ⟨g, rfl⟩ := (le Z).1 m.2
    exact ⟨_, ⟨⟨g, rfl⟩, (int' ..).2 m.1⟩, hW g⟩

end ArtinSoluble.L.Op.ZetaEulerProduct
