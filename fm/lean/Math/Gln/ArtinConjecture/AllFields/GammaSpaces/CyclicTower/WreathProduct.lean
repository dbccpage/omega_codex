import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.Defs
namespace ArtinAllFields.GammaSpaceModel
open Multiplicative SemidirectProduct
variable {S : Type} {a b : ℕ} (h : a ∣ b)

@[simp] theorem Lat.incl_apply (t : Lat S a) (x : ZMod b) : Lat.incl S h t x = t (ZMod.castHom h _ x) := rfl

theorem Lat.incl_self (h : a ∣ a) (t : Lat S a) : Lat.incl S h t = t := funext fun x => by simp

theorem Lat.incl_incl {c : ℕ} (h' : b ∣ c) (t : Lat S a) : Lat.incl S h' (Lat.incl S h t) = Lat.incl S (h.trans h') t :=
  funext fun x => congrArg t (RingHom.congr_fun (ZMod.castHom_comp h h') x)

theorem Mid.up_injective : Function.Injective (Mid.up S h) := fun x y e => by
  refine SemidirectProduct.ext (funext fun z => ?_) (congrArg SemidirectProduct.right e :)
  obtain ⟨z, rfl⟩ := ZMod.castHom_surjective h z
  exact congrFun (congrArg SemidirectProduct.left e) z

theorem Mid.up_inl (t : Lat S a) : Mid.up S h (inl t) = inl (Lat.incl S h t) := rfl
theorem Mid.up_inr (g : Multiplicative (ZMod b)) : Mid.up S h (inr g) = inr g := rfl

theorem LayerGroup.commute (t : Lat S a) : Commute (inr (ofAdd (a : ZMod b)) : LayerGroup S b) (inl (Lat.incl S h t)) := by
  refine SemidirectProduct.ext (funext fun x => ?_) (by simp)
  simp only [mul_left, left_inr, right_inr, left_inl, one_mul, map_one, mul_one, Lat.rot_apply, Lat.incl_apply, toAdd_ofAdd,
    map_sub, map_natCast, ZMod.natCast_self, sub_zero]

theorem Mid.orderOf_c (p k : ℕ) [hp : Fact p.Prime] : orderOf (Mid.c S (step p k)) = p := by
  rw [Mid.c, orderOf_injective _ inr_injective, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ (NeZero.ne _),
    Nat.gcd_eq_right (step p k), pow_succ, Nat.mul_div_cancel_left _ (Nat.pos_of_neZero _)]

theorem Mid.c_mem {d : ℕ} (hd : d ∣ a) : Mid.c S h ∈ Subgroup.zpowers (inr (ofAdd (d : ZMod b))) := by
  obtain ⟨m, rfl⟩ := hd
  refine ⟨(m : ℤ), ?_⟩
  show _ ^ (m : ℤ) = _
  rw [zpow_natCast, ← map_pow, ← ofAdd_nsmul, Mid.c, nsmul_eq_mul, Nat.cast_mul, mul_comm (m : ZMod b)]

theorem exists_of_cast_eq [NeZero b] {x y : ZMod b} (e : ZMod.castHom h (ZMod a) y = ZMod.castHom h (ZMod a) x) :
    ∃ j : ℕ, a * j < b ∧ x - j * a = y := by
  obtain ⟨j, hj⟩ : a ∣ (x - y).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom h (ZMod a)), ZMod.natCast_zmod_val, map_sub, e, sub_self]
  refine ⟨j, hj ▸ ZMod.val_lt _, ?_⟩
  rw [mul_comm, ← Nat.cast_mul, ← hj, ZMod.natCast_zmod_val, sub_sub_cancel]

theorem Mid.mem_range [NeZero b] (x : LayerGroup S b) (hx : x⁻¹ * Mid.up S h (Mid.c S h) * x ∈ (Mid.up S h).range) : x ∈ (Mid.up S h).range := by
  obtain ⟨y, hy⟩ := hx
  rw [mul_assoc, eq_inv_mul_iff_mul_eq] at hy
  let π := ZMod.castHom h (ZMod a)
  have h1 (z : ZMod b) : x.left (z - a) = x.left z * y.left (π (z - x.right.toAdd)) :=
    (one_mul _).symm.trans (congrFun (congrArg SemidirectProduct.left hy) z).symm
  have h2 (z : ZMod b) (j : ℕ) : x.left (z - j * a) = x.left z * y.left (π (z - x.right.toAdd)) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_one_mul, ← sub_sub, h1, ih, pow_succ, mul_assoc]
      simp only [map_sub, map_mul, map_natCast, ZMod.natCast_self, mul_zero, sub_zero]
  have h3 (z : ZMod b) : y.left (π (z - x.right.toAdd)) = 1 := by
    have := h2 z b
    rw [ZMod.natCast_self, zero_mul, sub_zero, left_eq_mul] at this
    exact (pow_eq_one_iff_left (NeZero.ne b)).1 this
  choose s hs using ZMod.castHom_surjective h
  refine ⟨⟨fun z => x.left (s z), x.right⟩, SemidirectProduct.ext (funext fun z => ?_) rfl⟩
  obtain ⟨j, -, hj⟩ := exists_of_cast_eq h (hs (π z))
  show x.left (s (π z)) = _
  rw [← hj, h2, h3, one_pow, mul_one]

theorem ofAdd_one_pow (m : ℕ) : (ofAdd (1 : ZMod b)) ^ m = ofAdd (m : ZMod b) := by rw [← ofAdd_nsmul, nsmul_one]

theorem layerNorm_rot (p : ℕ) [Fact p.Prime] {n k : ℕ} (hk : k ≤ n) :
    Tr.layerNorm p n (Lat.rot S (p ^ n) (ofAdd 1)) k = (Lat.incl S (pow_dvd_pow p hk)).comp (Lat.norm S (p ^ k) (p ^ n)) := by
  refine MonoidHom.ext fun t => funext fun x => ?_
  have hd := pow_dvd_pow p hk
  have hlt (j : ℕ) : j ∈ Finset.range (p ^ (n - k)) ↔ p ^ k * j < p ^ n := by
    rw [Finset.mem_range, ← pow_mul_pow_sub p hk, Nat.mul_lt_mul_left (Nat.pos_of_neZero _)]
  rw [Tr.layerNorm, MonoidHom.finsetProd_apply, Finset.prod_apply]
  show _ = ∏ y : ZMod (p ^ n) with ZMod.castHom hd (ZMod (p ^ k)) y = ZMod.castHom hd _ x, t y
  refine Finset.prod_bij (fun j _ => x - ((p ^ k * j : ℕ) : ZMod (p ^ n))) (fun j _ => ?_) (fun i hi j hj e => ?_) (fun y hy => ?_) fun j _ => ?_
  · rw [Finset.mem_filter_univ, map_sub, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, sub_zero]
  · rw [sub_right_inj, ZMod.natCast_eq_natCast_iff] at e
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_neZero _) (e.eq_of_lt_of_lt ((hlt i).1 hi) ((hlt j).1 hj))
  · obtain ⟨j, h1, h2⟩ := exists_of_cast_eq hd (Finset.mem_filter.1 hy).2
    exact ⟨j, (hlt j).2 h1, by rw [mul_comm, Nat.cast_mul, h2]⟩
  · rw [← pow_mul, ← map_pow, ofAdd_one_pow]; rfl

end ArtinAllFields.GammaSpaceModel
