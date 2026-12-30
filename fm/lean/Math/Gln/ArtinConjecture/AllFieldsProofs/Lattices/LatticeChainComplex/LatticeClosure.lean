import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticeChainComplex.Defs

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.LatticeClosure₂

open ArtinAllFieldsProofs.Dim

variable {N n ℓ k : ℕ}

theorem natCast_mul_inv (hk : 1 ≤ k) : (n : IntLocalizationAway n ℓ k) * invN n ℓ k = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := IntLocalizationAway n ℓ k) ((n * ℓ ^ k : ℕ) : ℤ)
  unfold invN
  rw [← mul_assoc]
  simpa using h

theorem smul_add' (c : IntLocalizationAway n ℓ k) (x y : Fin N → IntLocalizationAway n ℓ k) : c • (x + y) = c • x + c • y :=
  funext fun _ => mul_add _ _ _

theorem smul_neg' (c : IntLocalizationAway n ℓ k) (x : Fin N → IntLocalizationAway n ℓ k) : c • (-x) = -(c • x) :=
  funext fun i => mul_neg c (x i)

theorem natCast_smul_inv_smul (hk : 1 ≤ k) (v : Fin N → IntLocalizationAway n ℓ k) :
    (n : IntLocalizationAway n ℓ k) • (invN n ℓ k • v) = v := by
  rw [smul_smul, natCast_mul_inv hk, one_smul]

theorem inv_smul_natCast_smul (hk : 1 ≤ k) (v : Fin N → IntLocalizationAway n ℓ k) :
    invN n ℓ k • ((n : IntLocalizationAway n ℓ k) • v) = v := by
  rw [smul_comm, natCast_smul_inv_smul hk]

theorem pow_smul_mem (L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)) {v : Fin N → IntLocalizationAway n ℓ k} (hv : v ∈ L)
    (b : ℕ) : (ℓ : IntLocalizationAway n ℓ k) ^ b • v ∈ L := by
  have h : ((ℓ : IntLocalizationAway n ℓ k) ^ b) • v = (ℓ ^ b : ℕ) • v := by
    funext i
    simp [nsmul_eq_mul]
  rw [h]
  exact L.nsmul_mem hv _

theorem pow_smul_mono (L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)) {v : Fin N → IntLocalizationAway n ℓ k} {a b : ℕ}
    (hab : a ≤ b) (hv : (ℓ : IntLocalizationAway n ℓ k) ^ a • v ∈ L) : (ℓ : IntLocalizationAway n ℓ k) ^ b • v ∈ L := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, pow_add, ← smul_smul]
  exact pow_smul_mem L hv c

theorem inv_natCast_smul_mem_lattice (hk : 1 ≤ k) {L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)} (hL : IsLat N n ℓ k L)
    {v : Fin N → IntLocalizationAway n ℓ k} (hv : v ∈ L) : invN n ℓ k • v ∈ L :=
  hL.1 _ (by rw [natCast_smul_inv_smul hk]; exact hv)

theorem inv_natCast_smul_mem_standardLattice {v : Fin N → IntLocalizationAway n ℓ k} (hv : v ∈ L0 N n ℓ k) :
    invN n ℓ k • v ∈ L0 N n ℓ k := by
  unfold L0 at hv ⊢
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨(p.1, p.2 + 1), ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split <;> simp [pow_succ']
  | zero => simp
  | add x y _ _ hx hy => exact (smul_add' _ x y).symm ▸ add_mem hx hy
  | neg x _ hx => exact (smul_neg' _ x).symm ▸ neg_mem hx

theorem isLat_L0 (hk : 1 ≤ k) : IsLat N n ℓ k (L0 N n ℓ k) := by
  refine ⟨fun v hv => ?_, 0, ?_, ?_⟩
  · have h := inv_natCast_smul_mem_standardLattice hv
    rwa [inv_smul_natCast_smul hk] at h
  · intro v hv; simpa using hv
  · intro v hv; simpa using hv

theorem isLat_inf {L L' : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)} (hL : IsLat N n ℓ k L)
    (hL' : IsLat N n ℓ k L') : IsLat N n ℓ k (L ⊓ L') := by
  obtain ⟨h1, a, ha, ha'⟩ := hL
  obtain ⟨h2, b, hb, hb'⟩ := hL'
  refine ⟨fun v hv => ⟨h1 v hv.1, h2 v hv.2⟩, a + b, fun v hv => ⟨?_, ?_⟩, fun v hv => ?_⟩
  · exact pow_smul_mono L (Nat.le_add_right a b) (ha v hv)
  · exact pow_smul_mono L' (Nat.le_add_left b a) (hb v hv)
  · exact pow_smul_mono _ (Nat.le_add_right a b) (ha' v hv.1)

theorem isLat_sup (hk : 1 ≤ k) {L L' : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)} (hL : IsLat N n ℓ k L)
    (hL' : IsLat N n ℓ k L') : IsLat N n ℓ k (L ⊔ L') := by
  have hL0 := hL
  have hL0' := hL'
  obtain ⟨h1, a, ha, ha'⟩ := hL
  obtain ⟨h2, b, hb, hb'⟩ := hL'
  refine ⟨fun v hv => ?_, a + b, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := AddSubgroup.mem_sup.1 hv
    rw [← inv_smul_natCast_smul hk v, ← hxy, smul_add']
    exact add_mem (AddSubgroup.mem_sup_left (inv_natCast_smul_mem_lattice hk hL0 hx))
      (AddSubgroup.mem_sup_right (inv_natCast_smul_mem_lattice hk hL0' hy))
  · exact AddSubgroup.mem_sup_left (pow_smul_mono L (Nat.le_add_right a b) (ha v hv))
  · obtain ⟨x, hx, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 hv
    rw [smul_add']
    exact add_mem (pow_smul_mono _ (Nat.le_add_right a b) (ha' x hx))
      (pow_smul_mono _ (Nat.le_add_left b a) (hb' y hy))

theorem mulL_apply (v : Fin N → IntLocalizationAway n ℓ k) : mulL N n ℓ k v = (ℓ : IntLocalizationAway n ℓ k) • v := rfl

theorem isLat_map (hk : 1 ≤ k) {L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)} (hL : IsLat N n ℓ k L) :
    IsLat N n ℓ k (L.map (mulL N n ℓ k)) := by
  have hL0 := hL
  obtain ⟨h1, a, ha, ha'⟩ := hL
  refine ⟨fun v hv => ?_, a + 1, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨x, hx, hxv⟩ := AddSubgroup.mem_map.1 hv
    refine AddSubgroup.mem_map.2 ⟨invN n ℓ k • x, inv_natCast_smul_mem_lattice hk hL0 hx, ?_⟩
    rw [mulL_apply] at hxv ⊢
    rw [smul_comm, hxv, inv_smul_natCast_smul hk]
  · refine AddSubgroup.mem_map.2 ⟨_, ha v hv, ?_⟩
    rw [mulL_apply, smul_smul, ← pow_succ']
  · obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.1 hv
    rw [mulL_apply, smul_smul, ← pow_succ]
    exact pow_smul_mono _ (by omega) (ha' x hx)

theorem isLat_comap {L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)} (hL : IsLat N n ℓ k L) :
    IsLat N n ℓ k (L.comap (mulL N n ℓ k)) := by
  obtain ⟨h1, a, ha, ha'⟩ := hL
  refine ⟨fun v hv => ?_, a + 1, fun v hv => ?_, fun v hv => ?_⟩
  · rw [AddSubgroup.mem_comap, mulL_apply] at hv ⊢
    exact h1 _ (by rw [smul_comm]; exact hv)
  · rw [AddSubgroup.mem_comap, mulL_apply, smul_smul, ← pow_succ']
    exact pow_smul_mono L (by omega) (ha v hv)
  · rw [AddSubgroup.mem_comap, mulL_apply] at hv
    rw [pow_succ, ← smul_smul]
    exact ha' _ hv

end ArtinAllFieldsLemmas.LatticeClosure₂

open ArtinAllFieldsLemmas.LatticeClosure₂ in
theorem ArtinAllFieldsProofs.Dim.latClose_holds : ArtinAllFieldsProofs.Dim.LatClose := by
  unfold ArtinAllFieldsProofs.Dim.LatClose
  intro N n ℓ k _ _ _ hk
  exact ⟨isLat_L0 hk, fun L L' h h' => ⟨isLat_inf h h', isLat_sup hk h h'⟩,
    fun L h => ⟨isLat_map hk h, isLat_comap h⟩⟩
