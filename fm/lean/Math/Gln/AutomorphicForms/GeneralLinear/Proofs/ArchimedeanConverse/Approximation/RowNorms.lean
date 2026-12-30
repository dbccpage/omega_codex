import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Approximation.RowMatrixBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ApproximationRowNorms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (mk mk_mul mk_one ext2 col_val eta mk_cc mk_cl mk_lc blockMatrix_last_last low)
open GeneralLinearForms.Proofs₂.MirabolicBlockMatrices (lastRow_eq₂)
open GeneralLinearForms.Proofs₂.GluingRowFunction (norm_vecMul_eq_of_mem_integralGL)
open GeneralLinearForms.Proofs₂.ApproximationAtFinitePlaces (um near_one)
open GeneralLinearForms.Proofs₂.GluingReduction (ex_min)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem map_low {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : Fin m → R) (c : Rˣ) : GeneralLinearGroup.map f (low r c) = low (fun a => f (r a)) (Units.map f.toMonoidHom c) := by
  apply Units.ext
  show (mk 1 0 r (c : R)).map f = mk 1 0 (fun a => f (r a)) (f c)
  refine ext2 (fun a b => ?_) (fun a => ?_) (fun b => ?_) ?_ <;> simp [Matrix.map_apply, Matrix.one_apply]

theorem low_mem (C : AdelicGLComponentProperties k (m + 1)) (u : Pl k) (r : Fin m → u.adicCompletion k) (c : (u.adicCompletion k)ˣ) (hr : ∀ a, ‖r a‖ ≤ 1) (hc : ‖(c : u.adicCompletion k)‖ = 1) : low r c ∈ KO u (m + 1) := by
  refine (C.ko u _).2 fun i j => ⟨?_, ?_⟩
  · show ‖mk 1 0 r (c : u.adicCompletion k) i j‖ ≤ 1
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [hc]
    · simpa using hr j'
    · simp
    · simp only [mk_cc, Matrix.one_apply]; split_ifs <;> simp
  · show ‖mk 1 0 (-(c⁻¹ : (u.adicCompletion k)ˣ).val • r) ((c⁻¹ : (u.adicCompletion k)ˣ) : u.adicCompletion k) i j‖ ≤ 1
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [hc]
    · simpa [hc] using hr j'
    · simp
    · simp only [mk_cc, Matrix.one_apply]; split_ifs <;> simp

theorem real_lt (a Y : ℝ) (ha : 0 < a) (hY : 0 ≤ Y) : a / (2 * (1 + Y)) * Y < a := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → St_blk → PrimitiveVectorApproximation → ArchimedeanConverse.CongruenceTranslatePrescribedContent := by
  intro hbas hcmp hblk hapv k _ _ m T M y z u ℓ hm hT hM hu hℓ
  have hb := hbas k
  have C := hcmp k (m + 1)
  have hzne : ∀ v, pv v z.val ≠ 0 := fun v h0 => by
    have : pv v z.val * pv v (z⁻¹).val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [h0, zero_mul] at this; exact zero_ne_one this
  have hMne : ∀ v, pv v (M ^ 2).val ≠ 0 := fun v h0 => by
    have : pv v (M ^ 2).val * pv v ((M ^ 2)⁻¹).val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [h0, zero_mul] at this; exact zero_ne_one this
  have hM2 : ∀ v ∈ T, ‖pv v (M ^ 2).val‖ < 1 := fun v hv => by
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hM v hv) two_ne_zero
  have f1 : {v : Pl k | ¬ gv v y ∈ KO v (m + 1)}.Finite := C.ae y
  have f2 : {v : Pl k | ¬ (‖pv v z.val‖ ≤ 1 ∧ ‖pv v (z⁻¹).val‖ ≤ 1)}.Finite := (hb.ae _).and (hb.ae _)
  have hz1 : ∀ v, v ∉ f2.toFinset → ‖pv v z.val‖ = 1 := by
    intro v hv
    have hv' : ‖pv v z.val‖ ≤ 1 ∧ ‖pv v (z⁻¹).val‖ ≤ 1 := by
      by_contra hc; exact hv (by simpa using hc)
    have hmm : ‖pv v z.val‖ * ‖pv v (z⁻¹).val‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
    refine le_antisymm hv'.1 ?_
    by_contra hc
    have hc' : ‖pv v z.val‖ < 1 := not_le.1 hc
    have : ‖pv v z.val‖ * ‖pv v (z⁻¹).val‖ < 1 := by
      calc _ ≤ ‖pv v z.val‖ * 1 := mul_le_mul_of_nonneg_left hv'.2 (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hc'
    linarith
  set S : Finset (Pl k) := T ∪ {u} ∪ f1.toFinset ∪ f2.toFinset with hS
  have hTS : T ⊆ S := fun v hv => by simp [hS, hv]
  have huS : u ∈ S := by simp [hS]
  obtain ⟨w, hwu, hw1⟩ : ∃ w : ∀ v : Pl k, Fin (m + 1) → v.adicCompletion k, w u = ℓ ∧ ∀ v, ‖w v‖ = 1 := by
    refine ⟨fun v => if h : v = u then h ▸ ℓ else Pi.single 0 1, by simp, fun v => ?_⟩
    by_cases h : v = u
    · subst h; simp [hℓ]
    · simp only [dif_neg h]
      rw [Pi.norm_single, norm_one]
  obtain ⟨x, hxT, hxy⟩ : ∃ x : ∀ v : Pl k, Fin (m + 1) → v.adicCompletion k, (∀ v ∈ T, x v = Pi.single (Fin.last m) 1) ∧ ∀ v ∉ T, x v ᵥ* (gv v y).val = pv v z.val • w v := by
    refine ⟨fun v => if v ∈ T then Pi.single (Fin.last m) 1 else pv v z.val • (w v ᵥ* (gv v y)⁻¹.val), fun v hv => by simp only [if_pos hv], fun v hv => ?_⟩
    simp only [if_neg hv]
    rw [smul_vecMul, vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]
  obtain ⟨Y, hYd⟩ : ∃ Y : Pl k → ℝ, ∀ v, Y v = ∑ i, ∑ j, ‖(gv v y).val i j‖ := ⟨_, fun _ => rfl⟩
  have hY0 : ∀ v, 0 ≤ Y v := fun v => by rw [hYd]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  obtain ⟨ε, hε, hεle⟩ := ex_min S (fun v => min ‖pv v (M ^ 2).val‖ (‖pv v z.val‖ / (2 * (1 + Y v)))) fun v _ =>
    lt_min (norm_pos_iff.2 (hMne v)) (div_pos (norm_pos_iff.2 (hzne v)) (by have := hY0 v; positivity))
  obtain ⟨t₀, ht₀⟩ := hT
  obtain ⟨ξ, ξ1, ξ2⟩ := hapv k (m + 1) S x ε (by omega) hε ⟨t₀, hTS ht₀, by
    rw [hxT t₀ ht₀]
    intro h0
    have := congrFun h0 (Fin.last m)
    simp at this⟩
  have hT1 : ∀ v ∈ T, (∀ a : Fin m, ‖cv v (ξ a.castSucc)‖ ≤ ‖pv v (M ^ 2).val‖) ∧ ‖cv v (ξ (Fin.last m)) - 1‖ ≤ ‖pv v (M ^ 2).val‖ := by
    intro v hv
    have h1 := (ξ1 v (hTS hv)).trans ((hεle v (hTS hv)).trans (min_le_left _ _))
    rw [hxT v hv] at h1
    refine ⟨fun a => ?_, ?_⟩
    · have := (norm_le_pi_norm (cw v ξ - Pi.single (Fin.last m) 1) a.castSucc).trans h1
      have hne : a.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last a).ne
      simpa [cw, hne] using this
    · have := (norm_le_pi_norm (cw v ξ - Pi.single (Fin.last m) 1) (Fin.last m)).trans h1
      simpa [cw] using this
  have hξl : ξ (Fin.last m) ≠ 0 := by
    intro h0
    have := (hT1 t₀ ht₀).2
    rw [h0] at this
    have e : cv t₀ (0 : k) = 0 := by show pv t₀ (algebraMap k (Ad k) 0) = 0; rw [map_zero, map_zero]
    rw [e, zero_sub, norm_neg, norm_one] at this
    exact absurd (hM2 t₀ ht₀) (not_lt.2 this)
  set γ : GL (Fin (m + 1)) k := low (fun a => ξ a.castSucc) (Units.mk0 _ hξl) with hγ
  have hgv : ∀ v, gv v (rat γ) = low (fun a => cv v (ξ a.castSucc)) (Units.map ((pv v).comp (algebraMap k (Ad k))).toMonoidHom (Units.mk0 _ hξl)) := fun v => by
    show GeneralLinearGroup.map (pv v) (GeneralLinearGroup.map (algebraMap k (Ad k)) γ) = _
    rw [hγ, map_low, map_low]; rfl
  have hrow : ∀ v, lastRow₄ (gv v (rat γ)) = cw v ξ := fun v => by
    rw [hgv, lastRow_eq₂]
    funext j
    show mk 1 0 (fun a => cv v (ξ a.castSucc)) (cv v (ξ (Fin.last m))) (Fin.last m) j = _
    refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [cw]
  have hlr : ∀ v, lastRow₄ (gv v (rat γ * y)) = cw v ξ ᵥ* (gv v y).val := fun v => by
    rw [map_mul, (hblk _ m 1 0 0).2.2.2.2.2.2, hrow]
  have hS1 : ∀ v ∈ S, v ∉ T → ‖(cw v ξ - x v) ᵥ* (gv v y).val‖ < ‖pv v z.val‖ := by
    intro v hv hvT
    have h1 := (ξ1 v hv).trans ((hεle v hv).trans (min_le_right _ _))
    have hp : 0 < 1 + Y v := by have := hY0 v; linarith
    have hzp : 0 < ‖pv v z.val‖ := norm_pos_iff.2 (hzne v)
    calc _ ≤ ‖cw v ξ - x v‖ * Y v := by rw [hYd]; exact norm_vecMul_le_mul_sum hb v _ _
      _ ≤ ‖pv v z.val‖ / (2 * (1 + Y v)) * Y v := mul_le_mul_of_nonneg_right h1 (hY0 v)
      _ < ‖pv v z.val‖ := real_lt _ _ hzp (hY0 v)
  have hdec : ∀ v ∉ T, cw v ξ ᵥ* (gv v y).val = pv v z.val • w v + (cw v ξ - x v) ᵥ* (gv v y).val := fun v hv => by
    rw [← hxy v hv, ← add_vecMul]; congr 1; abel
  refine ⟨γ, fun v hv => ?_, fun v hv => ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := hT1 v hv
    have e2 : ‖pv v (M ^ 2 : (Ad k)ˣ).val‖ = ‖pv v M.val‖ ^ 2 := by rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
    have hM3 := hM2 v hv
    rw [e2] at a2 hM3
    simp only [e2] at a1
    have hc1 : ‖cv v (ξ (Fin.last m))‖ = 1 := near_one hb v _ (lt_of_le_of_lt a2 hM3)
    rw [hgv]
    refine ⟨low_mem C v _ _ (fun a => (a1 a).trans hM3.le) hc1, fun i j => ?_⟩
    show ‖(mk 1 0 (fun a => cv v (ξ a.castSucc)) (cv v (ξ (Fin.last m))) - 1) i j‖ ≤ _
    rw [mk_one]
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [Matrix.sub_apply] <;> first | exact a2 | exact a1 _
  · rw [hlr]
    by_cases hvS : v ∈ S
    · rw [hdec v hv, iso hb v _ _ (by rw [norm_smul, hw1, mul_one]; exact hS1 v hvS hv), norm_smul, hw1, mul_one]
    · have hK : gv v y ∈ KO v (m + 1) := by
        by_contra hc; exact hvS (by simp [hS, f1.mem_toFinset, hc])
      have hzz : ‖pv v z.val‖ = 1 := hz1 v fun h => hvS (by rw [hS]; exact Finset.mem_union_right _ h)
      rw [norm_vecMul_eq_of_mem_integralGL hb C v _ hK, ξ2 v hvS, hzz]
  · rw [hlr, hdec u hu, hwu, add_sub_cancel_left]
    exact hS1 u huS hu

end GeneralLinearForms.Proofs₂.ApproximationRowNorms
