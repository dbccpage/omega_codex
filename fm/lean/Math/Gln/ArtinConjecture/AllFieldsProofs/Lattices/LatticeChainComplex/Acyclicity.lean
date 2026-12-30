import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticeChainComplex.Defs

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.LatticeChainAcyclicity

open ArtinAllFieldsProofs.Dim

section Abstract

variable {V : Type} [PartialOrder V] (A : Adm V)

def Kills (U : Set V) : Prop :=
  (∀ (i : ℕ) (z : OrderedSimplex A (i + 1) →₀ ℤ), SuppIn A U z → bd A i z = 0 →
    z ∈ LinearMap.range (bd A (i + 1))) ∧
  ∀ z : OrderedSimplex A 0 →₀ ℤ, SuppIn A U z → aug A z = 0 → z ∈ LinearMap.range (bd A 0)

theorem suppIn_push {U U' : Set V} (φ : V → V) (hφ : ∀ x ∈ U, φ x ∈ U') {i : ℕ}
    (z : OrderedSimplex A i →₀ ℤ) (hz : SuppIn A U z) : SuppIn A U' (push A φ i z) := by
  classical
  intro d hd j
  rw [push, Finsupp.linearCombination_apply] at hd
  obtain ⟨c, hc, hdc⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hd)
  have h2 := Finsupp.support_smul hdc
  split_ifs at h2 with h
  · have h3 := Finset.mem_singleton.1 (Finsupp.support_single_subset h2)
    subst h3
    exact hφ _ (hz c hc j)
  · simp at h2

theorem kills_step (hDD : ChainFacesCompZero) {U U' : Set V} (φ : V → V) (hφ : ∀ x ∈ U, φ x ∈ U')
    (h0 : ∀ z : OrderedSimplex A 0 →₀ ℤ, SuppIn A U z → ∃ w, bd A 0 w = z - push A φ 0 z)
    (h1 : ∀ (i : ℕ) (z : OrderedSimplex A (i + 1) →₀ ℤ), SuppIn A U z → bd A i z = 0 →
      ∃ w, bd A (i + 1) w = z - push A φ (i + 1) z)
    (hk : Kills A U') : Kills A U := by
  refine ⟨fun i z hz hb => ?_, fun z hz hb => ?_⟩
  · obtain ⟨w, hw⟩ := h1 i z hz hb
    have e : push A φ (i + 1) z = z - bd A (i + 1) w := by rw [hw]; abel
    have hp : bd A i (push A φ (i + 1) z) = 0 := by
      rw [e, map_sub, hb, ← LinearMap.comp_apply, (hDD V A).1 i]
      simp
    obtain ⟨u, hu⟩ := hk.1 i _ (suppIn_push A φ hφ z hz) hp
    exact ⟨w + u, by rw [map_add, hw, hu]; abel⟩
  · obtain ⟨w, hw⟩ := h0 z hz
    have e : push A φ 0 z = z - bd A 0 w := by rw [hw]; abel
    have hp : aug A (push A φ 0 z) = 0 := by
      rw [e, map_sub, hb, ← LinearMap.comp_apply, (hDD V A).2]
      simp
    obtain ⟨u, hu⟩ := hk.2 _ (suppIn_push A φ hφ z hz) hp
    exact ⟨w + u, by rw [map_add, hw, hu]; abel⟩

theorem kills_point {U : Set V} (hU : ∀ x ∈ U, ∀ y ∈ U, x = y) : Kills A U := by
  refine ⟨fun i z hz _ => ?_, fun z hz hb => ?_⟩
  · have : z = 0 := by
      rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro c hc
      have he := c.2.1.injective (hU _ (hz c hc 0) _ (hz c hc (Fin.last _)))
      exact absurd (congrArg Fin.val he) (by simp)
    subst this
    exact zero_mem _
  · have : z = 0 := by
      by_contra hne
      obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 hne
      have hs : z.support = {c} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hc, fun d hd => ?_⟩
        refine Subtype.ext (funext fun j => ?_)
        exact hU _ (hz d hd j) _ (hz c hc j)
      rw [aug, Finsupp.linearCombination_apply, Finsupp.sum, hs, Finset.sum_singleton,
        smul_eq_mul, mul_one] at hb
      exact Finsupp.mem_support_iff.1 hc hb
    subst this
    exact zero_mem _

end Abstract

section Lattices

variable {N n ℓ k : ℕ}

theorem pi_smul_add (a : IntLocalizationAway n ℓ k) (x y : Fin N → IntLocalizationAway n ℓ k) : a • (x + y) = a • x + a • y :=
  smul_add a x y

theorem pi_smul_smul (a b : IntLocalizationAway n ℓ k) (x : Fin N → IntLocalizationAway n ℓ k) : a • (b • x) = (a * b) • x :=
  smul_smul a b x

theorem pi_smul_comm (a b : IntLocalizationAway n ℓ k) (x : Fin N → IntLocalizationAway n ℓ k) : a • (b • x) = b • (a • x) := by
  rw [pi_smul_smul, pi_smul_smul, mul_comm a b]

theorem pow_zero_smul_vec (x : Fin N → IntLocalizationAway n ℓ k) : (ℓ : IntLocalizationAway n ℓ k) ^ 0 • x = x := by
  rw [pow_zero]
  exact one_smul _ x

theorem pow_smul_mem {L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)} {v : Fin N → IntLocalizationAway n ℓ k}
    (hv : v ∈ L) (m : ℕ) : (ℓ : IntLocalizationAway n ℓ k) ^ m • v ∈ L := by
  have e : (ℓ : IntLocalizationAway n ℓ k) ^ m • v = (ℓ ^ m) • v := by
    ext i
    simp [nsmul_eq_mul]
  rw [e]
  exact L.nsmul_mem hv _

def powL (N n ℓ k j : ℕ) : (Fin N → IntLocalizationAway n ℓ k) →+ (Fin N → IntLocalizationAway n ℓ k) :=
  DistribSMul.toAddMonoidHom (Fin N → IntLocalizationAway n ℓ k) ((ℓ : IntLocalizationAway n ℓ k) ^ j)

theorem primePowScaling_apply (j : ℕ) (v : Fin N → IntLocalizationAway n ℓ k) :
    powL N n ℓ k j v = (ℓ : IntLocalizationAway n ℓ k) ^ j • v := rfl

def LatticeWindow (N n ℓ k b j : ℕ) : Set (LatticeVertex N n ℓ k) :=
  {L | (∀ v ∈ L0 N n ℓ k, (ℓ : IntLocalizationAway n ℓ k) ^ b • v ∈ L.1) ∧
    ∀ v ∈ L.1, (ℓ : IntLocalizationAway n ℓ k) ^ j • v ∈ L0 N n ℓ k}

theorem latticeWindow_mono {b b' j j' : ℕ} (hb : b ≤ b') (hj : j ≤ j') :
    LatticeWindow N n ℓ k b j ⊆ LatticeWindow N n ℓ k b' j' := by
  intro L hL
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rw [add_comm b s, pow_add, ← pi_smul_smul]
    exact pow_smul_mem (hL.1 v hv) s
  · rw [add_comm j t, pow_add, ← pi_smul_smul]
    exact pow_smul_mem (hL.2 v hv) t

theorem isLat_below (h0 : IsLat N n ℓ k (L0 N n ℓ k)) (j : ℕ) :
    IsLat N n ℓ k ((L0 N n ℓ k).comap (powL N n ℓ k j)) := by
  refine ⟨fun v hv => ?_, j, fun v hv => ?_, fun v hv => ?_⟩
  · rw [AddSubgroup.mem_comap, primePowScaling_apply, pi_smul_comm] at hv
    exact h0.1 _ hv
  · exact pow_smul_mem (pow_smul_mem hv j) j
  · exact hv

theorem isLat_above (h0 : IsLat N n ℓ k (L0 N n ℓ k))
    (hm : ∀ L, IsLat N n ℓ k L → IsLat N n ℓ k (L.map (mulL N n ℓ k))) (j : ℕ) :
    IsLat N n ℓ k ((L0 N n ℓ k).map (powL N n ℓ k j)) := by
  induction j with
  | zero =>
    have e : powL N n ℓ k 0 = AddMonoidHom.id _ := by
      refine AddMonoidHom.ext fun v => ?_
      exact pow_zero_smul_vec v
    rw [e, AddSubgroup.map_id]
    exact h0
  | succ j ih =>
    have e : powL N n ℓ k (j + 1) = (mulL N n ℓ k).comp (powL N n ℓ k j) := by
      refine AddMonoidHom.ext fun v => ?_
      change (ℓ : IntLocalizationAway n ℓ k) ^ (j + 1) • v = (ℓ : IntLocalizationAway n ℓ k) • ((ℓ : IntLocalizationAway n ℓ k) ^ j • v)
      rw [pow_succ', pi_smul_smul]
    rw [e, ← AddSubgroup.map_map]
    exact hm _ ih

theorem kills_latAdm_win (hDD : ChainFacesCompZero) (hD : CsHomDown) (hU : CsHomUp)
    (h0 : IsLat N n ℓ k (L0 N n ℓ k))
    (hc : ∀ L L', IsLat N n ℓ k L → IsLat N n ℓ k L' →
      IsLat N n ℓ k (L ⊓ L') ∧ IsLat N n ℓ k (L ⊔ L'))
    (hm : ∀ L, IsLat N n ℓ k L → IsLat N n ℓ k (L.map (mulL N n ℓ k))) :
    ∀ j b : ℕ, Kills (latAdm N n ℓ k) (LatticeWindow N n ℓ k b j) := by
  intro j
  induction j with
  | zero =>
    intro b
    induction b with
    | zero =>
      refine kills_point _ fun x hx y hy => Subtype.ext ?_
      have key : ∀ z ∈ LatticeWindow N n ℓ k 0 0, z.1 = L0 N n ℓ k := fun z hz =>
        le_antisymm (fun v hv => pow_zero_smul_vec v ▸ hz.2 v hv)
          (fun v hv => pow_zero_smul_vec v ▸ hz.1 v hv)
      rw [key x hx, key y hy]
    | succ b ih =>
      let φ : LatticeVertex N n ℓ k → LatticeVertex N n ℓ k := fun L =>
        ⟨L.1 ⊔ (L0 N n ℓ k).map (powL N n ℓ k b), (hc _ _ L.2 (isLat_above h0 hm b)).2⟩
      have hmon : Monotone φ := fun L L' h => sup_le_sup_right (show L.1 ≤ L'.1 from h) _
      have hle : ∀ x ∈ LatticeWindow N n ℓ k (b + 1) 0, x ≤ φ x := fun x _ =>
        show x.1 ≤ (φ x).1 from le_sup_left
      have hrel : ∀ (i : ℕ) (c : OrderedSimplex (latAdm N n ℓ k) i), (∀ t, c.1 t ∈ LatticeWindow N n ℓ k (b + 1) 0) →
          (latAdm N n ℓ k).rel (c.1 0) (φ (c.1 (Fin.last i))) := by
        intro i c hw v hv
        obtain ⟨x, hx, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 hv
        obtain ⟨u, hu, rfl⟩ := AddSubgroup.mem_map.1 hy
        rw [pi_smul_add]
        refine add_mem (c.2.2 x hx) ?_
        rw [primePowScaling_apply, pi_smul_smul, ← pow_succ']
        exact (hw 0).1 u hu
      have hmap : ∀ x ∈ LatticeWindow N n ℓ k (b + 1) 0, φ x ∈ LatticeWindow N n ℓ k b 0 := by
        intro x hx
        refine ⟨fun v hv => AddSubgroup.mem_sup_right (AddSubgroup.mem_map.2 ⟨v, hv, rfl⟩),
          fun v hv => ?_⟩
        obtain ⟨p, hp, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 hv
        obtain ⟨u, hu, rfl⟩ := AddSubgroup.mem_map.1 hq
        rw [pi_smul_add]
        exact add_mem (hx.2 p hp) (pow_smul_mem (pow_smul_mem hu b) 0)
      obtain ⟨a0, a1⟩ := hU _ _ _ φ hmon hle hrel
      exact kills_step _ hDD φ hmap a0 a1 ih
  | succ j ih =>
    intro b
    let φ : LatticeVertex N n ℓ k → LatticeVertex N n ℓ k := fun L =>
      ⟨L.1 ⊓ (L0 N n ℓ k).comap (powL N n ℓ k j), (hc _ _ L.2 (isLat_below h0 j)).1⟩
    have hmon : Monotone φ := fun L L' h => inf_le_inf_right _ (show L.1 ≤ L'.1 from h)
    have hle : ∀ x ∈ LatticeWindow N n ℓ k b (j + 1), φ x ≤ x := fun x _ =>
      show (φ x).1 ≤ x.1 from inf_le_left
    have hrel : ∀ (i : ℕ) (c : OrderedSimplex (latAdm N n ℓ k) i), (∀ t, c.1 t ∈ LatticeWindow N n ℓ k b (j + 1)) →
        (latAdm N n ℓ k).rel (φ (c.1 0)) (c.1 (Fin.last i)) := by
      intro i c hw v hv
      refine AddSubgroup.mem_inf.2 ⟨c.2.2 v hv, ?_⟩
      rw [AddSubgroup.mem_comap, primePowScaling_apply, pi_smul_smul, ← pow_succ]
      exact (hw _).2 v hv
    have hmap : ∀ x ∈ LatticeWindow N n ℓ k b (j + 1), φ x ∈ LatticeWindow N n ℓ k b j := fun x hx =>
      ⟨fun v hv => AddSubgroup.mem_inf.2 ⟨hx.1 v hv, pow_smul_mem (pow_smul_mem hv b) j⟩,
        fun v hv => (AddSubgroup.mem_inf.1 hv).2⟩
    obtain ⟨a0, a1⟩ := hD _ _ _ φ hmon hle hrel
    exact kills_step _ hDD φ hmap a0 a1 (ih b)

theorem exists_latticeWindow_supp {i : ℕ} (z : OrderedSimplex (latAdm N n ℓ k) i →₀ ℤ) :
    ∃ a, SuppIn (latAdm N n ℓ k) (LatticeWindow N n ℓ k a a) z := by
  have hex : ∀ L : LatticeVertex N n ℓ k, ∃ a, L ∈ LatticeWindow N n ℓ k a a := fun L => L.2.2
  choose f hf using hex
  refine ⟨z.support.sup fun c => Finset.univ.sup fun t => f (c.1 t), fun c hc t => ?_⟩
  have h1 : f (c.1 t) ≤ z.support.sup fun c => Finset.univ.sup fun t => f (c.1 t) :=
    le_trans (Finset.le_sup (f := fun t => f (c.1 t)) (Finset.mem_univ t))
      (Finset.le_sup (f := fun c => Finset.univ.sup fun t => f (c.1 t)) hc)
  exact latticeWindow_mono h1 h1 (hf _)

end Lattices

end ArtinAllFieldsLemmas.LatticeChainAcyclicity

open ArtinAllFieldsLemmas.LatticeChainAcyclicity in
theorem ArtinAllFieldsProofs.Dim.latAcycJoin_holds : ArtinAllFieldsProofs.Dim.LatAcycJoin := by
  unfold ArtinAllFieldsProofs.Dim.LatAcycJoin
  intro hDD hD hU hC N n ℓ k hn hℓ hl hk
  obtain ⟨h0, hc, hm⟩ := hC N n ℓ k hn hℓ hl hk
  have hK := kills_latAdm_win hDD hD hU h0 hc (fun L h => (hm L h).1)
  refine ⟨fun i z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨a, ha⟩ := exists_latticeWindow_supp z
    exact (hK a a).1 i z ha (LinearMap.mem_ker.1 hz)
  · obtain ⟨a, ha⟩ := exists_latticeWindow_supp z
    exact (hK a a).2 z ha (LinearMap.mem_ker.1 hz)
