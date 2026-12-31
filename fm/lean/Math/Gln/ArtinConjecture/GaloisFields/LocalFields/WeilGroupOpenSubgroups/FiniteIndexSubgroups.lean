import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupOpenSubgroups.FiniteExtensions
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OpenSubgroupsBoundedIndex
open LocalCorrespondence

variable {x : LF}

theorem deg_zpow (g : x.W) (k : ℤ) : LF.deg (g ^ k) = k * LF.deg g := by
  rw [ArtinGaloisProofs.WeilGroupInducedCharacters.deg_eq_toAdd_weilDegreeHom, ArtinGaloisProofs.WeilGroupInducedCharacters.deg_eq_toAdd_weilDegreeHom, map_zpow, toAdd_zpow, smul_eq_mul]

theorem deg_zero_snd {w : x.W} (h : LF.deg w = 0) : w.1.2 = 1 := by
  have : Multiplicative.toAdd w.1.2 = 0 := h
  exact this

theorem open_nhds {H : Subgroup x.W} (hH : IsOpen (H : Set x.W)) :
    ∃ E : IntermediateField x.K x.Kb, FiniteDimensional x.K E ∧
      ∀ w : x.W, w ∈ WeilFixingSubgroup E → LF.deg w = 0 → w ∈ H := by
  have h1 : (H : Set x.W) ∈ nhds (1 : x.W) := hH.mem_nhds H.one_mem
  rw [mem_nhds_subtype] at h1
  obtain ⟨u, hu, hsub⟩ := h1
  rw [mem_nhds_prod_iff] at hu
  obtain ⟨u1, hu1, u2, hu2, hprod⟩ := hu
  obtain ⟨E, hE, hEu⟩ := (krullTopology_mem_nhds_one_iff x.K x.Kb u1).1 hu1
  refine ⟨E, hE, fun w hw hd => hsub ?_⟩
  apply hprod
  refine ⟨hEu ?_, ?_⟩
  · exact hw
  · show w.1.2 ∈ u2
    rw [deg_zero_snd hd]
    exact mem_of_mem_nhds hu2

theorem fix_le (hL : LLC) {H : Subgroup x.W} (hH : IsOpen (H : Set x.W)) (hi : 0 < H.index) :
    ∃ F : IntermediateField x.K x.Kb, FiniteDimensional x.K F ∧ WeilFixingSubgroup F ≤ H := by
  obtain ⟨E, hE, hEH⟩ := open_nhds hH
  set E' := IntermediateField.normalClosure x.K E x.Kb with hE'
  have hEE' : E ≤ E' := IntermediateField.le_normalClosure E
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 x).2.2
  set φ := Φ⁻¹ with hφ
  have hdφ : LF.deg φ = 1 := by rw [hφ, ArtinGaloisProofs.WeilGroupInducedCharacters.deg_inv, hΦ]; rfl
  set s := Nat.card (E' ≃ₐ[x.K] E') with hs
  have hs0 : 0 < s := Nat.card_pos
  set ψ := φ ^ s with hψ
  have hψE : ψ ∈ WeilFixingSubgroup E' := by
    rw [← ker_res, MonoidHom.mem_ker, hψ, map_pow]
    exact pow_card_eq_one'
  have hdψ : LF.deg ψ = s := by rw [hψ, ArtinGaloisProofs.WeilGroupInducedCharacters.deg_pow, hdφ, mul_one]
  have : H.FiniteIndex := ⟨hi.ne'⟩
  set d := H.normalCore.index with hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  set M := s * d with hM
  have hM0 : 0 < M := Nat.mul_pos hs0 hd0
  have hq := ArtinGaloisProofs.WeilGroupInducedCharacters.q_two x
  have hqM : x.q ≤ x.q ^ M := Nat.le_self_pow hM0.ne' _
  obtain ⟨ζ, hζ⟩ := ArtinGaloisProofs.WeilGroupInducedCharacters.prim x (x.q ^ M - 1) (by omega)
  have hζi : IsIntegral x.K ζ := Algebra.IsIntegral.isIntegral ζ
  set F := E' ⊔ IntermediateField.adjoin x.K {ζ} with hF
  have : FiniteDimensional x.K (IntermediateField.adjoin x.K {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hζi
  refine ⟨F, inferInstance, fun w hw => ?_⟩
  have hwE' : w ∈ WeilFixingSubgroup E' := Fx_antitone₂ le_sup_left hw
  have hwζ : w.1.1 ζ = ζ := mem_weilFixingSubgroup_iff.1 hw ζ (le_sup_right (a := E')
    (IntermediateField.mem_adjoin_simple_self x.K ζ))
  obtain ⟨t, ht⟩ := dvd_deg_of_fix hM0 hζ hwζ
  set g := ψ ^ t with hg
  have hgN : g ^ d ∈ H.normalCore := Subgroup.pow_index_mem _ _
  have hgH : g ^ d ∈ H := H.normalCore_le hgN
  have hdeg : LF.deg (g ^ d) = LF.deg w := by
    rw [ArtinGaloisProofs.WeilGroupInducedCharacters.deg_pow, hg, deg_zpow, hdψ, ht, hM]; push_cast; ring
  have h1 : w * (g ^ d)⁻¹ ∈ H := by
    apply hEH
    · refine Fx_antitone₂ hEE' ((WeilFixingSubgroup E').mul_mem hwE' ((WeilFixingSubgroup E').inv_mem ?_))
      exact (WeilFixingSubgroup E').pow_mem ((WeilFixingSubgroup E').zpow_mem hψE t) d
    · rw [ArtinGaloisProofs.WeilGroupInducedCharacters.deg_mul, ArtinGaloisProofs.WeilGroupInducedCharacters.deg_inv, hdeg, add_neg_cancel]
  have := H.mul_mem h1 hgH
  rwa [inv_mul_cancel_right] at this

theorem dict (hL : LLC) {H : Subgroup x.W} (hH : IsOpen (H : Set x.W)) (hi : 0 < H.index) :
    ∃ L : IntermediateField x.K x.Kb, FiniteDimensional x.K L ∧ WeilFixingSubgroup L = H := by
  obtain ⟨F, hF, hFH⟩ := fix_le hL hH hi
  set M := IntermediateField.normalClosure x.K F x.Kb with hM
  have hFM : WeilFixingSubgroup M ≤ H := le_trans (Fx_antitone₂ (IntermediateField.le_normalClosure F)) hFH
  set Γ := H.map (res M) with hΓ
  set L' := IntermediateField.fixedField Γ with hL'
  set L := IntermediateField.lift L' with hLdef
  have hLM : L ≤ M := IntermediateField.lift_le L'
  have : FiniteDimensional x.K L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hLM).toLinearMap
      (IntermediateField.inclusion hLM).injective
  refine ⟨L, inferInstance, ?_⟩
  have hker : (res M).ker ≤ H := by rw [ker_res]; exact hFM
  ext w
  have e1 : w ∈ H ↔ res M w ∈ Γ := by
    rw [hΓ, ← Subgroup.mem_comap, Subgroup.comap_map_eq, sup_eq_left.2 hker]
  rw [e1, ← IntermediateField.fixingSubgroup_fixedField Γ, ← hL', IntermediateField.mem_fixingSubgroup_iff, mem_weilFixingSubgroup_iff]
  constructor
  · intro h z' hz'
    apply Subtype.ext
    rw [res_apply]
    exact h z' ⟨z', hz', rfl⟩
  · intro h z hz
    obtain ⟨z', hz', rfl⟩ : ∃ z' ∈ L', (z' : x.Kb) = z := hz
    have h1 := res_apply M w z'
    rw [h z' hz'] at h1
    exact h1.symm

theorem clause2 (hL : LLC) (H : Subgroup x.W) (hH : IsOpen (H : Set x.W)) (hi : 0 < H.index) :
    ∃ (y : LF) (e : Ext x y), e.deg = H.index ∧ ∀ w, w ∈ H ↔ ∃ w', e.Im w' w := by
  obtain ⟨L, hL1, hLH⟩ := dict hL hH hi
  obtain ⟨y, e, hd, -, hfx, hidx⟩ := ext_of L
  refine ⟨y, e, ?_, fun w => ?_⟩
  · rw [hd, ← hidx, hLH]
  · rw [← hLH]; exact hfx w

end ArtinGaloisProofs.OpenSubgroupsBoundedIndex
