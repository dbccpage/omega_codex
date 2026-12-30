import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceIndexP.GroupLemmas

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Topology

variable {p : ℕ} [hp : Fact p.Prime]

instance instNeZeroPrimeNormalisedSystem : NeZero p := ⟨hp.out.ne_zero⟩

section Ix
variable {h : ℕ}

theorem pos_of_fin_mul (k : Fin (p * h)) : 0 < h :=
  Nat.pos_of_ne_zero (fun h0 => by subst h0; exact absurd k.2 (by simp))

def blockOfIndex (k : Fin (p * h)) : ℕ := k.val / h

def placeInBlock (k : Fin (p * h)) : Fin h := ⟨k.val % h, Nat.mod_lt _ (pos_of_fin_mul k)⟩

theorem blockOfIndex_lt (k : Fin (p * h)) : blockOfIndex k < p := by
  unfold blockOfIndex
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.2 (Nat.mul_comm p h))

theorem mul_add_fin_lt_mul (n : ℕ) (hn : n < p) (i : Fin h) : n * h + i < p * h := by
  have h1 : n * h + i < n * h + h := by have := i.2; omega
  have h2 : n * h + h ≤ p * h := by
    have := Nat.mul_le_mul_right h (show n + 1 ≤ p by omega)
    simpa [Nat.add_mul] using this
  omega

def blockPlaceIndex (j : ZMod p) (i : Fin h) : Fin (p * h) := ⟨j.val * h + i, mul_add_fin_lt_mul _ (ZMod.val_lt j) i⟩

theorem blockOfIndex_placeInBlock_mk (n : ℕ) (hn : n < p) (i : Fin h) :
    blockOfIndex (⟨n * h + i, mul_add_fin_lt_mul n hn i⟩ : Fin (p * h)) = n ∧ placeInBlock (⟨n * h + i, mul_add_fin_lt_mul n hn i⟩ : Fin (p * h)) = i := by
  have hh : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  constructor
  · unfold blockOfIndex
    simp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt i.2, Nat.zero_add]
  · unfold placeInBlock
    apply Fin.ext
    simp only
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

theorem blockPlaceIndex_blockOfIndex_placeInBlock (k : Fin (p * h)) : blockPlaceIndex ((blockOfIndex k : ℕ) : ZMod p) (placeInBlock k) = k := by
  apply Fin.ext
  simp only [blockPlaceIndex, placeInBlock, blockOfIndex]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show (k : ℕ) / h < p from blockOfIndex_lt k)]
  exact Nat.div_add_mod' k.val h

theorem blockPlaceIndex_natCast (n : ℕ) (hn : n < p) (i : Fin h) :
    blockPlaceIndex ((n : ℕ) : ZMod p) i = ⟨n * h + i, mul_add_fin_lt_mul n hn i⟩ := by
  apply Fin.ext
  simp only [blockPlaceIndex]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]

theorem sum_I {R : Type*} [CommRing R] (f : Fin h → R) :
    ∑ k : Fin (p * h), f (placeInBlock k) = (p : R) * ∑ i, f i := by
  have e : ∀ k : Fin (p * h), f (placeInBlock k) = f (finProdFinEquiv.symm k).2 := by
    intro k
    congr 1
  rw [Finset.sum_congr rfl (fun k _ => e k), Equiv.sum_comp finProdFinEquiv.symm (fun q => f q.2),
    Fintype.sum_prod_type]
  simp

end Ix

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

section Sub
variable {U U' : Subgroup F} (ch : U →* Multiplicative (ZMod p))

def conjByPow (a0 : U) (n : ℕ) (x : U) : U := a0 ^ n * x * (a0 ^ n)⁻¹

theorem char_pow_eq_ofAdd_natCast (a0 : U) (ha : ch a0 = Multiplicative.ofAdd 1) (n : ℕ) :
    ch (a0 ^ n) = Multiplicative.ofAdd (n : ZMod p) := by
  rw [map_pow, ha, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

theorem char_conjByPow (a0 x : U) (n : ℕ) : ch (conjByPow a0 n x) = ch x := by
  rw [conjByPow, map_mul, map_mul, map_inv, mul_comm (ch (a0 ^ n)) (ch x), mul_inv_cancel_right]

def kernelConjugate (a0 : U) (j : ZMod p) (g : U) : U :=
  a0 ^ j.val * g * (a0 ^ (j + Multiplicative.toAdd (ch g)).val)⁻¹

theorem char_kernelConjugate (a0 : U) (ha : ch a0 = Multiplicative.ofAdd 1) (j : ZMod p) (g : U) :
    ch (kernelConjugate ch a0 j g) = 1 := by
  rw [kernelConjugate, map_mul, map_mul, map_inv, char_pow_eq_ofAdd_natCast ch a0 ha, char_pow_eq_ofAdd_natCast ch a0 ha,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ofAdd_add, ofAdd_toAdd, mul_inv_cancel]

variable (hU' : ∀ x : U, (x : F) ∈ U' ↔ ch x = 1)

def wreathInducedHom {P : Type} [Group P] (a0 : U) (ha : ch a0 = Multiplicative.ofAdd 1) (t : U' →* P) :
    U →* zmodWreathProduct₂ p P where
  toFun g := ⟨fun j => t ⟨kernelConjugate ch a0 j g, (hU' _).2 (char_kernelConjugate ch a0 ha j g)⟩, ch g⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ ?_
    · funext j
      have : (⟨(kernelConjugate ch a0 j 1 : F), (hU' _).2 (char_kernelConjugate ch a0 ha j 1)⟩ : U') = 1 := by
        apply Subtype.ext; simp [kernelConjugate]
      simp only [this, map_one]; rfl
    · simp
  map_mul' g g' := by
    refine SemidirectProduct.ext ?_ ?_
    · funext j
      have e : kernelConjugate ch a0 j (g * g') = kernelConjugate ch a0 j g * kernelConjugate ch a0 (j + Multiplicative.toAdd (ch g)) g' := by
        simp only [kernelConjugate, map_mul, toAdd_mul, add_assoc]
        group
      have : (⟨(kernelConjugate ch a0 j (g * g') : F), (hU' _).2 (char_kernelConjugate ch a0 ha j _)⟩ : U') =
          ⟨(kernelConjugate ch a0 j g : F), (hU' _).2 (char_kernelConjugate ch a0 ha j _)⟩ *
          ⟨(kernelConjugate ch a0 (j + Multiplicative.toAdd (ch g)) g' : F), (hU' _).2 (char_kernelConjugate ch a0 ha _ _)⟩ := by
        apply Subtype.ext
        rw [Subgroup.coe_mul]
        simp only
        rw [e, Subgroup.coe_mul]
      rw [SemidirectProduct.mul_left, Pi.mul_apply, zmodShiftAut_apply]
      simp only [this, map_mul]
    · simp [SemidirectProduct.mul_right]

theorem wreathInducedHom_left {P : Type} [Group P] (a0 : U) (ha : ch a0 = Multiplicative.ofAdd 1)
    (t : U' →* P) (g : U) (j : ZMod p) :
    (wreathInducedHom ch hU' a0 ha t g).left j = t ⟨kernelConjugate ch a0 j g, (hU' _).2 (char_kernelConjugate ch a0 ha j g)⟩ := rfl

theorem wreathInducedHom_right {P : Type} [Group P] (a0 : U) (ha : ch a0 = Multiplicative.ofAdd 1)
    (t : U' →* P) (g : U) : (wreathInducedHom ch hU' a0 ha t g).right = ch g := rfl

theorem isLocallyConstant_wreathInducedHom {P : Type} [Group P] (a0 : U) (ha : ch a0 = Multiplicative.ofAdd 1)
    (t : U' →* P) (ht : IsLocallyConstant t) (hch : IsLocallyConstant ch) :
    IsLocallyConstant (wreathInducedHom ch hU' a0 ha t) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h1 := hch.eventually_eq x
  have h2 : ∀ j : ZMod p, ∀ᶠ y in 𝓝 x,
      (wreathInducedHom ch hU' a0 ha t y).left j = (wreathInducedHom ch hU' a0 ha t x).left j := by
    intro j
    have hq : IsLocallyConstant (fun y : U => (a0 ^ (j + Multiplicative.toAdd (ch y)).val)⁻¹) :=
      hch.comp (fun m => (a0 ^ (j + Multiplicative.toAdd m).val)⁻¹)
    have hc0 : Continuous (fun y : U => kernelConjugate ch a0 j y) :=
      (continuous_const.mul continuous_id).mul hq.continuous
    have hc : Continuous (fun y : U =>
        (⟨(kernelConjugate ch a0 j y : F), (hU' _).2 (char_kernelConjugate ch a0 ha j y)⟩ : U')) :=
      Continuous.subtype_mk (continuous_subtype_val.comp hc0) _
    exact (ht.comp_continuous hc).eventually_eq x
  filter_upwards [h1, Filter.eventually_all.2 h2] with y hy1 hy2
  exact SemidirectProduct.ext (funext hy2) hy1

def homEqualizerSubgroup {P : Type} [Group P] (t1 t2 : U' →* P) : Subgroup U where
  carrier := {x | ∃ hx : (x : F) ∈ U', t1 ⟨x, hx⟩ = t2 ⟨x, hx⟩}
  mul_mem' := by
    rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
    exact ⟨U'.mul_mem hx hy, (map_mul t1 ⟨_, hx⟩ ⟨_, hy⟩).trans
      ((congrArg₂ (· * ·) ex ey).trans (map_mul t2 ⟨_, hx⟩ ⟨_, hy⟩).symm)⟩
  one_mem' := ⟨U'.one_mem, (map_one t1).trans (map_one t2).symm⟩
  inv_mem' := by
    rintro x ⟨hx, ex⟩
    exact ⟨U'.inv_mem hx, (map_inv t1 ⟨_, hx⟩).trans ((congrArg _ ex).trans (map_inv t2 ⟨_, hx⟩).symm)⟩

end Sub

section Hom
variable {U : Subgroup F}

theorem isHom_padic_map_one (l : F → ℤ_[p]) (hl : IsHom p U l) : l 1 = 0 := by
  have := hl.2 1 U.one_mem 1 U.one_mem
  rw [mul_one] at this
  linear_combination -this

theorem isHom_padic_map_inv (l : F → ℤ_[p]) (hl : IsHom p U l) (x : U) : l ((x⁻¹ : U) : F) = - l x := by
  have := hl.2 x x.2 ((x⁻¹ : U) : F) (x⁻¹).2
  rw [← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, isHom_padic_map_one l hl] at this
  linear_combination -this

theorem isHom_map_mul_coe (l : F → ℤ_[p]) (hl : IsHom p U l) (x y : U) :
    l ((x * y : U) : F) = l x + l y := by
  rw [Subgroup.coe_mul]; exact hl.2 x x.2 y y.2

theorem isHom_map_pow_coe (l : F → ℤ_[p]) (hl : IsHom p U l) (x : U) (n : ℕ) :
    l ((x ^ n : U) : F) = n * l x := by
  induction n with
  | zero => simp [isHom_padic_map_one l hl]
  | succ n ih => rw [pow_succ, isHom_map_mul_coe l hl, ih]; push_cast; ring

theorem isHom_conjByPow (l : F → ℤ_[p]) (hl : IsHom p U l) (a0 x : U) (n : ℕ) :
    l (conjByPow a0 n x : F) = l x := by
  rw [conjByPow, isHom_map_mul_coe l hl, isHom_map_mul_coe l hl, isHom_padic_map_inv l hl]; ring

end Hom

end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP
