import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.Corestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceIndexP.SubgroupSystem

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

section Grp
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {U W : Subgroup F}

def kerCosetValue (ch : U →* Multiplicative (ZMod p)) (hker : ∀ x : U, (x : F) ∈ W ↔ ch x = 1) :
    U ⧸ W.subgroupOf U → ZMod p := fun q =>
  Quotient.liftOn' q (fun u => Multiplicative.toAdd (ch u)) (fun u v huv => by
    have h := QuotientGroup.leftRel_apply.mp huv
    have h2 : ch (u⁻¹ * v) = 1 := (hker _).mp (Subgroup.mem_subgroupOf.mp h)
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    simp only [h2])

variable (ch : U →* Multiplicative (ZMod p)) (hker : ∀ x : U, (x : F) ∈ W ↔ ch x = 1)
include hker

theorem kerCosetValue_mk (u : U) :
    kerCosetValue p ch hker (u : U ⧸ W.subgroupOf U) = Multiplicative.toAdd (ch u) := rfl

theorem kerCosetValue_smul (y : U) (q : U ⧸ W.subgroupOf U) :
    kerCosetValue p ch hker (y • q) = Multiplicative.toAdd (ch y) + kerCosetValue p ch hker q := by
  induction q using QuotientGroup.induction_on with
  | H u =>
    rw [smul_mk_subgroupOf, kerCosetValue_mk, kerCosetValue_mk, map_mul, toAdd_mul]

theorem kerCosetValue_inj : Function.Injective (kerCosetValue p ch hker) := by
  intro q1 q2 h
  induction q1 using QuotientGroup.induction_on with
  | H u =>
  induction q2 using QuotientGroup.induction_on with
  | H v =>
    rw [kerCosetValue_mk, kerCosetValue_mk] at h
    have h1 : ch u = ch v := Multiplicative.toAdd.injective h
    apply QuotientGroup.eq.mpr
    apply Subgroup.mem_subgroupOf.mpr
    rw [hker, map_mul, map_inv, h1, inv_mul_cancel]

theorem kerCosetValue_bij (hsurj : Function.Surjective ch) : Function.Bijective (kerCosetValue p ch hker) := by
  refine ⟨kerCosetValue_inj p ch hker, fun j => ?_⟩
  obtain ⟨u, hu⟩ := hsurj (Multiplicative.ofAdd j)
  exact ⟨u, by rw [kerCosetValue_mk, hu, toAdd_ofAdd]⟩

theorem card_quotient_subgroupOf_eq_prime (hsurj : Function.Surjective ch) [Fintype (U ⧸ W.subgroupOf U)] :
    Fintype.card (U ⧸ W.subgroupOf U) = p := by
  rw [Fintype.card_of_bijective (kerCosetValue_bij p ch hker hsurj), ZMod.card]

theorem corestriction_index_p_eq [Fintype (U ⧸ W.subgroupOf U)] (hsurj : Function.Surjective ch)
    {m : F → ℤ_[p]} (hm : IsHom p W m) (a0 : U) (ha0 : ch a0 = Multiplicative.ofAdd 1) (x : U) :
    homCorestriction p U W m x = ∑ j : ZMod p,
      m ((a0 ^ j.val * x * (a0 ^ (j + Multiplicative.toAdd (ch x)).val)⁻¹ : U) : F) := by
  classical
  let s : U ⧸ W.subgroupOf U → U := fun q => (a0 ^ (-kerCosetValue p ch hker q).val)⁻¹
  have hs : ∀ q, (s q : U ⧸ W.subgroupOf U) = q := by
    intro q
    apply kerCosetValue_inj p ch hker
    rw [kerCosetValue_mk, map_inv, char_pow_eq_ofAdd_natCast ch a0 ha0, ZMod.natCast_zmod_val, toAdd_inv, toAdd_ofAdd,
      neg_neg]
  rw [homCorestriction_sec p hm s hs x]
  refine Fintype.sum_bijective (fun q => -kerCosetValue p ch hker q)
    ((neg_bijective).comp (kerCosetValue_bij p ch hker hsurj)) _ _ (fun q => ?_)
  simp only [s, inv_inv]
  rw [kerCosetValue_smul, map_inv, toAdd_inv,
    show -(-Multiplicative.toAdd (ch x) + kerCosetValue p ch hker q) =
      -kerCosetValue p ch hker q + Multiplicative.toAdd (ch x) by ring]


theorem homCorestriction_ker [Fintype (U ⧸ W.subgroupOf U)] (hsurj : Function.Surjective ch)
    {m : F → ℤ_[p]} (hm : IsHom p W m) (a0 : U) (ha0 : ch a0 = Multiplicative.ofAdd 1) (x : U)
    (hx : ch x = 1) :
    homCorestriction p U W m x = ∑ j : ZMod p, m (conjByPow a0 j.val x : F) := by
  rw [corestriction_index_p_eq p ch hker hsurj hm a0 ha0 x]
  simp only [hx, toAdd_one, add_zero]
  rfl

theorem homCorestriction_gen [Fintype (U ⧸ W.subgroupOf U)] (hsurj : Function.Surjective ch)
    {m : F → ℤ_[p]} (hm : IsHom p W m) (a0 : U) (ha0 : ch a0 = Multiplicative.ofAdd 1) :
    homCorestriction p U W m a0 = m ((a0 ^ p : U) : F) := by
  classical
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  rw [corestriction_index_p_eq p ch hker hsurj hm a0 ha0 a0, ha0, toAdd_ofAdd]
  have hp1 : p - 1 < p := Nat.sub_lt hp.out.pos one_pos
  have key : ∀ j : ZMod p, m ((a0 ^ j.val * a0 * (a0 ^ (j + 1).val)⁻¹ : U) : F) =
      if j = ((p - 1 : ℕ) : ZMod p) then m ((a0 ^ p : U) : F) else 0 := by
    intro j
    split_ifs with hj
    · have hv : j.val = p - 1 := by rw [hj, ZMod.val_natCast, Nat.mod_eq_of_lt hp1]
      have hv1 : (j + 1).val = 0 := by
        rw [ZMod.val_add_of_le (by rw [hv, ZMod.val_one]; omega), hv, ZMod.val_one]
        omega
      rw [hv, hv1, pow_zero, inv_one, mul_one, ← pow_succ, Nat.sub_add_cancel hp.out.pos]
    · have hv : j.val + 1 < p := by
        have h1 := ZMod.val_lt j
        have h2 : j.val ≠ p - 1 := fun h => hj (by rw [← h, ZMod.natCast_zmod_val])
        omega
      have hv1 : (j + 1).val = j.val + 1 := by
        rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; exact hv), ZMod.val_one]
      rw [hv1, ← pow_succ, mul_inv_cancel, Subgroup.coe_one, padicHom_map_one p hm]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

end Grp

section Res
variable {F : Type} [Group F] [TopologicalSpace F] {U W : Subgroup F}

theorem homCorestriction_res [Fintype (U ⧸ W.subgroupOf U)] (hle : W ≤ U) {l : F → ℤ_[p]}
    (hl : IsHom p U l) (x : U) :
    homCorestriction p U W l x = (Fintype.card (U ⧸ W.subgroupOf U) : ℤ_[p]) * l x := by
  classical
  have hlW : IsHom p W l := ⟨hl.1.mono hle, fun x hx y hy => hl.2 x (hle hx) y (hle hy)⟩
  rw [homCorestriction_apply]
  have hterm : ∀ q : U ⧸ W.subgroupOf U, l ((q.out⁻¹ * x * (x⁻¹ • q).out : U) : F) =
      - l (q.out : F) + l x + l ((x⁻¹ • q).out : F) := by
    intro q
    rw [Subgroup.coe_mul, Subgroup.coe_mul, padicHom_map_mul p hl (U.mul_mem (q.out⁻¹).2 x.2) (x⁻¹ • q).out.2,
      padicHom_map_mul p hl (q.out⁻¹).2 x.2, Subgroup.coe_inv, padicHom_map_inv p hl q.out.2]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hperm : ∑ q : U ⧸ W.subgroupOf U, l ((x⁻¹ • q).out : F) = ∑ q : U ⧸ W.subgroupOf U, l (q.out : F) :=
    Equiv.sum_comp (MulAction.toPerm (x⁻¹ : U)) (fun q : U ⧸ W.subgroupOf U => l (q.out : F))
  rw [hperm]
  ring

end Res

section Form
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {U W : Subgroup F}
variable {ch : U →* Multiplicative (ZMod p)} (hker : ∀ x : U, (x : F) ∈ W ↔ ch x = 1)
include hker

theorem commutator_prod_mem_ker_and_map_eq_zero {m : F → ℤ_[p]} (hm : IsHom p W m) :
    ∀ (n : ℕ) (y z : Fin n → U), (∀ i, ch (y i) = 1) → (∀ i, ch (z i) = 1) →
      ch (List.ofFn fun i => y i * z i * (y i)⁻¹ * (z i)⁻¹).prod = 1 ∧
        m ((List.ofFn fun i => y i * z i * (y i)⁻¹ * (z i)⁻¹).prod : U) = 0
  | 0, y, z, _, _ => by simp [padicHom_map_one p hm]
  | n + 1, y, z, hy, hz => by
    obtain ⟨h1, h2⟩ := commutator_prod_mem_ker_and_map_eq_zero hm n (fun i => y i.succ) (fun i => z i.succ)
      (fun i => hy i.succ) (fun i => hz i.succ)
    rw [List.ofFn_succ, List.prod_cons]
    have hc : ch (y 0 * z 0 * (y 0)⁻¹ * (z 0)⁻¹) = 1 := by
      simp only [map_mul, map_inv, hy 0, hz 0]; simp
    refine ⟨by rw [map_mul, hc, h1, one_mul], ?_⟩
    have hW : ∀ u : U, ch u = 1 → (u : F) ∈ W := fun u hu => (hker u).mpr hu
    have hy0 := hW _ (hy 0)
    have hz0 := hW _ (hz 0)
    rw [Subgroup.coe_mul, padicHom_map_mul p hm (hW _ hc) (hW _ h1), h2, add_zero]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [padicHom_map_mul p hm (W.mul_mem (W.mul_mem hy0 hz0) (W.inv_mem hy0)) (W.inv_mem hz0),
      padicHom_map_mul p hm (W.mul_mem hy0 hz0) (W.inv_mem hy0), padicHom_map_mul p hm hy0 hz0,
      padicHom_map_inv p hm hy0, padicHom_map_inv p hm hz0]
    ring

theorem map_conjByPow_generator_eq {m : F → ℤ_[p]} (hm : IsHom p W m) {h : ℕ} (a b : Fin (h + 1) → U)
    (hrel : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1)
    (ha : ∀ i : Fin h, ch (a i.succ) = 1) (hb : ∀ i, ch (b i) = 1) :
    ∀ n : ℕ, m (conjByPow (a 0) n (b 0) : F) = m (b 0 : F) := by
  set w := (List.ofFn fun i : Fin h => a i.succ * b i.succ * (a i.succ)⁻¹ * (b i.succ)⁻¹).prod
    with hw
  have h1 : a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * w = 1 := by
    rw [List.ofFn_succ, List.prod_cons] at hrel; exact hrel
  have hk : a 0 * b 0 * (a 0)⁻¹ = w⁻¹ * b 0 := by
    calc a 0 * b 0 * (a 0)⁻¹ = (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * w) * w⁻¹ * b 0 := by group
      _ = w⁻¹ * b 0 := by rw [h1, one_mul]
  have hW : ∀ u : U, ch u = 1 → (u : F) ∈ W := fun u hu => (hker u).mpr hu
  have hcw : ∀ n : ℕ, ch (conjByPow (a 0) n w) = 1 ∧ m (conjByPow (a 0) n w : F) = 0 := by
    intro n
    have e : conjByPow (a 0) n w = (List.ofFn fun i : Fin h => conjByPow (a 0) n (a i.succ) *
        conjByPow (a 0) n (b i.succ) * (conjByPow (a 0) n (a i.succ))⁻¹ * (conjByPow (a 0) n (b i.succ))⁻¹).prod :=
      (prod_commutator_conjByPow a b n).symm
    rw [e]
    exact commutator_prod_mem_ker_and_map_eq_zero p hker hm h _ _ (fun i => by rw [char_conjByPow, ha]) (fun i => by rw [char_conjByPow, hb])
  intro n
  induction n with
  | zero => simp [conjByPow]
  | succ n ih =>
    have e : conjByPow (a 0) (n + 1) (b 0) = (conjByPow (a 0) n w)⁻¹ * conjByPow (a 0) n (b 0) := by
      calc conjByPow (a 0) (n + 1) (b 0) = a 0 ^ n * (a 0 * b 0 * (a 0)⁻¹) * (a 0 ^ n)⁻¹ := by
            simp only [conjByPow]; group
        _ = a 0 ^ n * (w⁻¹ * b 0) * (a 0 ^ n)⁻¹ := by rw [hk]
        _ = (conjByPow (a 0) n w)⁻¹ * conjByPow (a 0) n (b 0) := by simp only [conjByPow]; group
    have hmb : (conjByPow (a 0) n (b 0) : F) ∈ W := hW _ (by rw [char_conjByPow, hb])
    rw [e, Subgroup.coe_mul, Subgroup.coe_inv, padicHom_map_mul p hm (W.inv_mem (hW _ (hcw n).1)) hmb,
      padicHom_map_inv p hm (hW _ (hcw n).1), (hcw n).2, neg_zero, zero_add, ih]

omit hker in
theorem sum_fin_mul_eq_sum_sum_zmod {h : ℕ} (G : ℕ → Fin h → ℤ_[p]) :
    ∑ k : Fin (p * h), G (blockOfIndex k) (placeInBlock k) = ∑ i : Fin h, ∑ j : ZMod p, G j.val i := by
  classical
  let e : ZMod p × Fin h ≃ Fin (p * h) :=
    { toFun := fun x => blockPlaceIndex x.1 x.2
      invFun := fun k => (((blockOfIndex k : ℕ) : ZMod p), placeInBlock k)
      left_inv := fun x => by
        obtain ⟨h1, h2⟩ := blockOfIndex_placeInBlock_mk (p := p) x.1.val (ZMod.val_lt x.1) x.2
        simp only [blockPlaceIndex]
        rw [h1, h2, ZMod.natCast_zmod_val]
      right_inv := fun k => blockPlaceIndex_blockOfIndex_placeInBlock k }
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h1, h2⟩ := blockOfIndex_placeInBlock_mk (p := p) j.val (ZMod.val_lt j) i
  simp only [e, Equiv.coe_fn_mk, blockPlaceIndex]
  rw [h1, h2]

theorem surfaceForm_ker_eq_surfaceForm_homCorestriction [Fintype (U ⧸ W.subgroupOf U)] (hsurj : Function.Surjective ch) {h : ℕ}
    (a b : Fin (h + 1) → U) (hrel : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1)
    (ha0 : ch (a 0) = Multiplicative.ofAdd 1) (ha : ∀ i : Fin h, ch (a i.succ) = 1)
    (hb : ∀ i, ch (b i) = 1) (a' b' : Fin (p * h + 1) → W) (ha' : ∀ k, (a' k : F) = (ssA p a k : F))
    (hb' : ∀ k, (b' k : F) = (indexPSecondFamily p a b k : F)) {l m : F → ℤ_[p]} (hl : IsHom p U l)
    (hm : IsHom p W m) :
    om p a' b' l m = om p a b l (homCorestriction p U W m) := by
  classical
  have L0 : l (a' 0 : F) * m (b' 0 : F) - l (b' 0 : F) * m (a' 0 : F) =
      p * l (a 0 : F) * m (b 0 : F) - l (b 0 : F) * m ((a 0 ^ p : U) : F) := by
    rw [ha', hb', indexPFirstFamily_zero, indexPSecondFamily_zero, isHom_map_pow_coe l hl]
  have L1 : ∀ k : Fin (p * h), l (a' k.succ : F) * m (b' k.succ : F) - l (b' k.succ : F) * m (a' k.succ : F) =
      (fun n (i : Fin h) => l (a i.succ : F) * m (conjByPow (a 0) n (b i.succ) : F) -
        l (b i.succ : F) * m (conjByPow (a 0) n (a i.succ) : F)) (blockOfIndex k) (placeInBlock k) := by
    intro k
    rw [ha', hb', indexPFirstFamily_succ, indexPSecondFamily_succ, isHom_conjByPow l hl, isHom_conjByPow l hl]
  have hL : om p a' b' l m = p * l (a 0 : F) * m (b 0 : F) - l (b 0 : F) * m ((a 0 ^ p : U) : F) +
      ∑ i : Fin h, ∑ j : ZMod p, (l (a i.succ : F) * m (conjByPow (a 0) j.val (b i.succ) : F) -
        l (b i.succ : F) * m (conjByPow (a 0) j.val (a i.succ) : F)) := by
    unfold om
    rw [Fin.sum_univ_succ, L0, Finset.sum_congr rfl fun k _ => L1 k]
    congr 1
    exact sum_fin_mul_eq_sum_sum_zmod p (fun n (i : Fin h) => l (a i.succ : F) * m (conjByPow (a 0) n (b i.succ) : F) -
        l (b i.succ : F) * m (conjByPow (a 0) n (a i.succ) : F))
  have hcb0 : homCorestriction p U W m (b 0) = p * m (b 0 : F) := by
    rw [homCorestriction_ker p ch hker hsurj hm (a 0) ha0 (b 0) (hb 0)]
    simp only [map_conjByPow_generator_eq p hker hm a b hrel ha hb, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  have hca0 : homCorestriction p U W m (a 0) = m ((a 0 ^ p : U) : F) :=
    homCorestriction_gen p ch hker hsurj hm (a 0) ha0
  have hR : om p a b l (homCorestriction p U W m) =
      p * l (a 0 : F) * m (b 0 : F) - l (b 0 : F) * m ((a 0 ^ p : U) : F) +
      ∑ i : Fin h, ∑ j : ZMod p, (l (a i.succ : F) * m (conjByPow (a 0) j.val (b i.succ) : F) -
        l (b i.succ : F) * m (conjByPow (a 0) j.val (a i.succ) : F)) := by
    unfold om
    rw [Fin.sum_univ_succ, hcb0, hca0]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [homCorestriction_ker p ch hker hsurj hm (a 0) ha0 _ (hb i.succ),
        homCorestriction_ker p ch hker hsurj hm (a 0) ha0 _ (ha i), Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum]
  rw [hL, hR]

end Form

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
