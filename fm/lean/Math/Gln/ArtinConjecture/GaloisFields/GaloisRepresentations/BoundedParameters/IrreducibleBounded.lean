import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.TemperedDeterminant
set_option autoImplicit false
open scoped Matrix Pointwise
noncomputable section
namespace ArtinGaloisProofs.locBddS
open LocalCorrespondence

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem deg_eq_zero {w : x.W} : LocalCorrespondence.LF.deg w = 0 ↔ (w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).2 = 1 := by
  simp [LocalCorrespondence.LF.deg]

instance galK (x : LocalCorrespondence.LF) : IsGalois x.K x.Kb := by
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  exact { }

theorem fin_inertia (V : LocalCorrespondence.WD x n) : ∃ S : Finset (LocalCorrespondence.Mat n), ∀ w : x.W, LocalCorrespondence.LF.deg w = 0 → V.ρ w ∈ S := by
  classical
  obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.1 V.smooth
  have h1 : ((1 : x.Kb ≃ₐ[x.K] x.Kb), (1 : Multiplicative ℤ)) ∈ t := by
    have : (1 : x.W) ∈ Subtype.val ⁻¹' t := by rw [hts]; simp
    exact this
  obtain ⟨U, V', hU, -, h1U, h1V, hUV⟩ := isOpen_prod_iff.1 ht _ _ h1
  obtain ⟨W1, hW1o, hW11, hW1⟩ := exists_open_nhds_one_split (hU.mem_nhds h1U)
  have hV0o : IsOpen (W1 ∩ W1⁻¹) := hW1o.inter hW1o.inv
  have hV01 : (1 : x.Kb ≃ₐ[x.K] x.Kb) ∈ W1 ∩ W1⁻¹ := ⟨hW11, by simpa using hW11⟩
  have hcov : (Set.univ : Set (x.Kb ≃ₐ[x.K] x.Kb)) ⊆
      ⋃ g : x.Kb ≃ₐ[x.K] x.Kb, (fun y => g⁻¹ * y) ⁻¹' (W1 ∩ W1⁻¹) :=
    fun y _ => Set.mem_iUnion.2 ⟨y, by simpa using hV01⟩
  obtain ⟨G0, hG0⟩ := isCompact_univ.elim_finite_subcover _
    (fun g => hV0o.preimage (continuous_const.mul continuous_id)) hcov
  let pick : (x.Kb ≃ₐ[x.K] x.Kb) → LocalCorrespondence.Mat n := fun g =>
    if h : ∃ i : x.W, LocalCorrespondence.LF.deg i = 0 ∧ g⁻¹ * (i : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).1 ∈ W1 ∩ W1⁻¹ then
      V.ρ h.choose else 0
  refine ⟨G0.image pick, fun w hw => ?_⟩
  obtain ⟨g, hg, hgw⟩ : ∃ g ∈ G0, g⁻¹ * (w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).1 ∈ W1 ∩ W1⁻¹ := by
    have := hG0 (Set.mem_univ (w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).1)
    simp only [Set.mem_iUnion, Set.mem_preimage] at this
    obtain ⟨g, hg, h⟩ := this
    exact ⟨g, hg, h⟩
  have hex : ∃ i : x.W, LocalCorrespondence.LF.deg i = 0 ∧ g⁻¹ * (i : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).1 ∈ W1 ∩ W1⁻¹ :=
    ⟨w, hw, hgw⟩
  refine Finset.mem_image.2 ⟨g, hg, ?_⟩
  simp only [pick, dif_pos hex]
  obtain ⟨hi0, hi⟩ := hex.choose_spec
  have hmem : ((hex.choose⁻¹ * w : x.W) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) ∈ t := by
    apply hUV
    refine ⟨?_, ?_⟩
    · have e : ((hex.choose⁻¹ * w : x.W) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).1 =
          (g⁻¹ * (hex.choose : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).1)⁻¹ *
            (g⁻¹ * (w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).1) := by
        simp [mul_assoc]
      rw [e]
      refine hW1 _ ?_ _ hgw.1
      have := hi.2
      simpa using this
    · have e : ((hex.choose⁻¹ * w : x.W) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).2 = 1 := by
        have a1 := deg_eq_zero.1 hi0
        have a2 := deg_eq_zero.1 hw
        have e2 : ((hex.choose⁻¹ * w : x.W) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).2 =
            ((hex.choose : x.W) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).2⁻¹ *
              ((w : x.W) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).2 := by simp
        rw [e2, a1, a2, inv_one, one_mul]
      show _ ∈ V'
      rw [e]
      exact h1V
  have hρ : V.ρ (hex.choose⁻¹ * w) = 1 := by
    have : (hex.choose⁻¹ * w) ∈ Subtype.val ⁻¹' t := hmem
    rw [hts] at this
    exact this
  calc V.ρ hex.choose = V.ρ hex.choose * V.ρ (hex.choose⁻¹ * w) := by rw [hρ, mul_one]
    _ = V.ρ w := by rw [← map_mul, mul_inv_cancel_left]


theorem eq_smul_one (M : LocalCorrespondence.Mat n) (c : ℂ) (h : ∀ y, M *ᵥ y = c • y) : M = c • (1 : LocalCorrespondence.Mat n) := by
  ext k l
  have := congrFun (h (Pi.single l 1)) k
  rw [Matrix.mulVec_single_one] at this
  simp only [Matrix.col_apply] at this
  rw [this]
  by_cases hkl : k = l
  · subst hkl; simp
  · simp [hkl]

theorem sum_bd {S : Finset (LocalCorrespondence.Mat n)} (X : LocalCorrespondence.Mat n) (hX : X ∈ S) (M s : ℕ) (hs : s < M) (f : ℕ → LocalCorrespondence.Mat n)
    (k l : Fin n) : ‖(X * f s) k l‖ ≤ ∑ Y ∈ S, ∑ s ∈ Finset.range M, ∑ k, ∑ l, ‖(Y * f s) k l‖ := by
  have h0 : ∀ (Y : LocalCorrespondence.Mat n) (t : ℕ), 0 ≤ ∑ k, ∑ l, ‖(Y * f t) k l‖ := fun Y t =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have t1 : ‖(X * f s) k l‖ ≤ ∑ l, ‖(X * f s) k l‖ :=
    Finset.single_le_sum (f := fun l => ‖(X * f s) k l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  have t2 : ∑ l, ‖(X * f s) k l‖ ≤ ∑ k, ∑ l, ‖(X * f s) k l‖ :=
    Finset.single_le_sum (f := fun k => ∑ l, ‖(X * f s) k l‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have t3 : ∑ k, ∑ l, ‖(X * f s) k l‖ ≤ ∑ t ∈ Finset.range M, ∑ k, ∑ l, ‖(X * f t) k l‖ :=
    Finset.single_le_sum (f := fun t => ∑ k, ∑ l, ‖(X * f t) k l‖) (fun t _ => h0 X t) (Finset.mem_range.2 hs)
  have t4 : ∑ t ∈ Finset.range M, ∑ k, ∑ l, ‖(X * f t) k l‖ ≤
      ∑ Y ∈ S, ∑ t ∈ Finset.range M, ∑ k, ∑ l, ‖(Y * f t) k l‖ :=
    Finset.single_le_sum (f := fun Y => ∑ t ∈ Finset.range M, ∑ k, ∑ l, ‖(Y * f t) k l‖)
      (fun Y _ => Finset.sum_nonneg fun t _ => h0 Y t) hX
  exact t1.trans (t2.trans (t3.trans t4))

set_option maxHeartbeats 800000 in
theorem bdd_irr (V : LocalCorrespondence.WD x n) (hI : V.Irr) (hd : ∀ w, ‖(V.ρ w).det‖ = 1) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    Bd V := by
  classical
  obtain ⟨S, hS⟩ := fin_inertia V
  have hn0 : 0 < n := hI.1
  have hconj : ∀ (k : ℤ) (i : x.W), LocalCorrespondence.LF.deg i = 0 → LocalCorrespondence.LF.deg (Φ ^ k * i * Φ ^ (-k)) = 0 := by
    intro k i hi
    rw [deg_mul, deg_mul, deg_zpow, deg_zpow, hi]
    ring
  let S' : Finset (LocalCorrespondence.Mat n) := S.filter (fun X => ∃ i : x.W, LocalCorrespondence.LF.deg i = 0 ∧ V.ρ i = X)
  have hmemS' : ∀ i : x.W, LocalCorrespondence.LF.deg i = 0 → V.ρ i ∈ S' := fun i hi =>
    Finset.mem_filter.2 ⟨hS i hi, i, hi, rfl⟩
  let G : ℕ → (S' → S') := fun k X => ⟨V.ρ (Φ ^ (k : ℤ)) * X.1 * V.ρ (Φ ^ (-(k : ℤ))), by
      obtain ⟨-, i, hi, hiX⟩ := Finset.mem_filter.1 X.2
      rw [← hiX, ← map_mul, ← map_mul]
      exact hmemS' _ (hconj _ i hi)⟩
  obtain ⟨a0, b0, hab, hG⟩ := Finite.exists_ne_map_eq_of_infinite G
  have key0 : ∀ (a b : ℕ), G a = G b → ∀ i : x.W, LocalCorrespondence.LF.deg i = 0 →
      V.ρ (Φ ^ (a : ℤ) * i * Φ ^ (-(a : ℤ))) = V.ρ (Φ ^ (b : ℤ) * i * Φ ^ (-(b : ℤ))) := by
    intro a b h i hi
    have := congrArg Subtype.val (congrFun h ⟨V.ρ i, hmemS' i hi⟩)
    simpa [G, map_mul] using this
  obtain ⟨a, b, hlt, key⟩ : ∃ a b : ℕ, a < b ∧ ∀ i : x.W, LocalCorrespondence.LF.deg i = 0 →
      V.ρ (Φ ^ (a : ℤ) * i * Φ ^ (-(a : ℤ))) = V.ρ (Φ ^ (b : ℤ) * i * Φ ^ (-(b : ℤ))) := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a0, b0, h, key0 a0 b0 hG⟩
    · exact ⟨b0, a0, h, fun i hi => (key0 a0 b0 hG i hi).symm⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℤ, m = (b : ℤ) - a := ⟨_, rfl⟩
  have hm : 0 < m := by omega
  have hcomm_i : ∀ i : x.W, LocalCorrespondence.LF.deg i = 0 → V.ρ (i * Φ ^ m) = V.ρ (Φ ^ m * i) := by
    intro i hi
    have e1 : i * Φ ^ m = Φ ^ (-(a : ℤ)) * (Φ ^ (a : ℤ) * i * Φ ^ (-(a : ℤ))) * Φ ^ (b : ℤ) := by
      rw [hmdef]; group
    have e2 : Φ ^ m * i = Φ ^ (-(a : ℤ)) * (Φ ^ (b : ℤ) * i * Φ ^ (-(b : ℤ))) * Φ ^ (b : ℤ) := by
      rw [hmdef]; group
    rw [e1, e2, map_mul, map_mul, key i hi, ← map_mul, ← map_mul]
  have hdecomp : ∀ w : x.W, w = (w * Φ ^ LocalCorrespondence.LF.deg w) * Φ ^ (-LocalCorrespondence.LF.deg w) := fun w => by
    rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  have hdeg0 : ∀ w : x.W, LocalCorrespondence.LF.deg (w * Φ ^ LocalCorrespondence.LF.deg w) = 0 := fun w => by
    rw [deg_mul, deg_zpow, hΦ]; ring
  have hcomm : ∀ w : x.W, V.ρ (Φ ^ m) * V.ρ w = V.ρ w * V.ρ (Φ ^ m) := by
    intro w
    obtain ⟨u, hu⟩ : ∃ u, u = w * Φ ^ LocalCorrespondence.LF.deg w := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, e = -LocalCorrespondence.LF.deg w := ⟨_, rfl⟩
    have hw : w = u * Φ ^ e := by rw [hu, he]; exact hdecomp w
    have hu0 : LocalCorrespondence.LF.deg u = 0 := hu ▸ hdeg0 w
    have h1 : V.ρ (Φ ^ m * w) = V.ρ (w * Φ ^ m) := by
      rw [hw]
      calc V.ρ (Φ ^ m * (u * Φ ^ e)) = V.ρ (Φ ^ m * u) * V.ρ (Φ ^ e) := by rw [← map_mul, mul_assoc]
        _ = V.ρ (u * Φ ^ m) * V.ρ (Φ ^ e) := by rw [hcomm_i u hu0]
        _ = V.ρ (u * Φ ^ e * Φ ^ m) := by
          rw [← map_mul, mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, add_comm]
    rw [← map_mul, ← map_mul, h1]
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (V.ρ (Φ ^ m)).mulVecLin
  have hEst : ∀ w, ∀ y ∈ Module.End.eigenspace (V.ρ (Φ ^ m)).mulVecLin c,
      V.ρ w *ᵥ y ∈ Module.End.eigenspace (V.ρ (Φ ^ m)).mulVecLin c := by
    intro w y hy
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    simp only [Matrix.mulVecLin_apply] at hy ⊢
    rw [Matrix.mulVec_mulVec, hcomm w, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]
  have hEtop := (hI.2 _ hEst).resolve_left (Module.End.hasEigenvalue_iff.1 hc)
  have hAc : ∀ y, V.ρ (Φ ^ m) *ᵥ y = c • y := fun y => by
    have hy : y ∈ Module.End.eigenspace (V.ρ (Φ ^ m)).mulVecLin c := by rw [hEtop]; trivial
    simpa using Module.End.mem_eigenspace_iff.1 hy
  have hcn : ‖c‖ = 1 := by
    have h1 := hd (Φ ^ m)
    rw [eq_smul_one _ c hAc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn0.ne').1 h1
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcn
    exact zero_ne_one hcn
  refine ⟨∑ X ∈ S, ∑ s ∈ Finset.range m.toNat, ∑ k, ∑ l, ‖(X * (fun s : ℕ => V.ρ (Φ ^ (s : ℤ))) s) k l‖, fun w k l => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = w * Φ ^ LocalCorrespondence.LF.deg w := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = -LocalCorrespondence.LF.deg w := ⟨_, rfl⟩
  have hw : w = u * Φ ^ e := by rw [hu, he]; exact hdecomp w
  have hu0 : LocalCorrespondence.LF.deg u = 0 := hu ▸ hdeg0 w
  have hr0 : 0 ≤ e % m := Int.emod_nonneg _ hm.ne'
  have hrl : e % m < m := Int.emod_lt_of_pos _ hm
  have hw2 : w = u * (Φ ^ m) ^ (e / m) * Φ ^ ((e % m).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hr0, ← zpow_mul, mul_assoc, ← zpow_add, Int.mul_ediv_add_emod]
    exact hw
  have hq : V.ρ ((Φ ^ m) ^ (e / m)) = c ^ (e / m) • (1 : LocalCorrespondence.Mat n) :=
    eq_smul_one _ _ fun y => zpow_act V (Φ ^ m) y c hc0 (hAc y) (e / m)
  have hρw : V.ρ w = c ^ (e / m) • (V.ρ u * V.ρ (Φ ^ ((e % m).toNat : ℤ))) := by
    rw [hw2, map_mul, map_mul, hq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [hρw, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_zpow, hcn, one_zpow, one_mul]
  exact sum_bd _ (hS u hu0) m.toNat _ (by omega) (fun s : ℕ => V.ρ (Φ ^ (s : ℤ))) k l

end ArtinGaloisProofs.locBddS
