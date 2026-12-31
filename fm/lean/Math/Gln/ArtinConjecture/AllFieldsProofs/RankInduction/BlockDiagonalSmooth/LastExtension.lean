import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockDiagonalSmooth.ExtensionPoints
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
noncomputable section
namespace ArtinAllFieldsProofs.BlockDiagonalPoints
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal IsLocalRing Matrix Finset

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}
  {U R₁ R₂ R₃ Dm A : Type} [CommRing U] [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing Dm] [IsDomain Dm] [CommRing A]
  [IsCNL U] [IsCNL R₁] [IsCNL R₂] [IsCNL R₃] [IsLocalRing A]
  [Algebra O U] [Algebra O R₁] [IsLocalHom (algebraMap O U)] [IsLocalHom (algebraMap O R₁)]

theorem lifts (f1 : D.K.F1) {Zt : Set ℕ} {P : Loc D.K n U} {cA : A →+* U} {Bk : Blk D A}
    (hm : ∀ a, P.co a ∈ maximalIdeal U) (hP : IsLoc P) (hS : Shape b Zt P cA Bk) (ρ : R₁ →ₐ[O] U) (sρ : Function.Surjective ρ) :
    ∃ Q Q' : Loc D.K n R₁, (IsLoc Q ∧ IsLoc Q') ∧ IsDiagonalLocalPoint Zt Q ∧ (∀ j, ρ (Q.t j) = P.t j) ∧ (∀ v g i, ρ (Q.δ v g i) = P.δ v g i) ∧
      (∀ v (g : Dec v.1) j, ¬ InE D b v j.1 → ρ ((Q.c v g).e j) * minor P.t j (P.c v g).y = dprod j (P.δ v g) * (P.c v g).e j) ∧
      ∀ v g j, ρ (Q'.δ v g (Fin.castSucc j)) = El.a P.t (P.c v g) j := by
  classical
  have hy (v : WildPrime D.K) (g : Dec v.1) (i k) : ((P.c v g).y - 1) i k ∈ maximalIdeal U := hm (.c v g (.y i k))
  have he (v : WildPrime D.K) (g : Dec v.1) (j) : (P.c v g).e j ∈ maximalIdeal U := hm (.c v g (.e j))
  have hd (v : WildPrime D.K) (g : Dec v.1) (i) : P.δ v g i - 1 ∈ maximalIdeal U := hm (.par (.δ v g i))
  have hM (v : WildPrime D.K) (g : Dec v.1) (j : Fin n) : IsUnit (minor P.t j (P.c v g).y) := unit_res (res_minor _ (hy v g) j)
  have hya (v : WildPrime D.K) (i k) : IsContinuousModMaximalIdealPow fun g : Dec v.1 => (P.c v g).y i k := (isCont_coord_val_iff.1 (hP.comp v).cont).1 i k
  have hea (v : WildPrime D.K) (j) : IsContinuousModMaximalIdealPow fun g : Dec v.1 => (P.c v g).e j := (isCont_coord_val_iff.1 (hP.comp v).cont).2 j
  let e0 : ∀ v : WildPrime D.K, Dec v.1 → Fin n → U := fun v g j =>
    if InE D b v j.1 then 0 else dprod j (P.δ v g) * Ring.inverse (minor P.t j (P.c v g).y) * (P.c v g).e j
  have law (v : WildPrime D.K) (g h : Dec v.1) (j : Fin n) :
      e0 v (g * h) j = dprod j (P.δ v g) * e0 v h j + e0 v g j * dprod j (P.δ v h) - P.t j * e0 v g j * e0 v h j := by
    simp only [e0]
    split_ifs with c
    · ring
    have dp : dprod j (P.δ v (g * h)) = dprod j (P.δ v g) * dprod j (P.δ v h) := by
      simp only [dprod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (hP.chr v i).mul g h
    rw [(hP.comp v).mul g h]
    simp only [groupLaw₂, minor_algebraMul_eq_mul_add_defect, (hS.isZeroOffBlockDiag₂ v g).defect P.t c, mul_zero, add_zero, zero_add]
    rw [dp, Ring.mul_inverse_rev]
    linear_combination (dprod j (P.δ v g) * dprod j (P.δ v h) * Ring.inverse (minor P.t j (P.c v h).y) * (P.c v h).e j) *
        Ring.inverse_mul_cancel _ (hM v g j) +
      (dprod j (P.δ v g) * dprod j (P.δ v h) * Ring.inverse (minor P.t j (P.c v g).y) * (P.c v g).e j) *
        Ring.inverse_mul_cancel _ (hM v h j)
  let P1 : Loc D.K n U := { w := 0, δ := P.δ, t := P.t, c := fun v g => ⟨diagonal (P.δ v g), e0 v g⟩ }
  have hP1 : IsLoc P1 := diag_isLoc _ _ _ hP.chr (fun v j => by
      simp only [e0]; split_ifs
      · rfl
      · rw [(hP.comp v).one]; simp) law (fun v j => by
      by_cases c : InE D b v j.1
      · simpa [e0, c] using IsContinuousModMaximalIdealPow.const (0 : U)
      · simpa [e0, c, dprod] using ((continuous_fintype_prod fun i : {i : Fin (n + 1) // j.1 < i.1} => isCont_iff_continuous.1 (hP.chr v i).cont).mul
          (ct_inv (continuous_minor_of_entries _ j (hya v)) fun g => hM v g j)).mul (hea v j)) (fun v g j hg => by
      simp only [e0]; split_ifs with c
      · simp
      · rw [hS.tors v g j hg c]; simp) _
  have hD1 : IsDiagonalLocalPoint Zt P1 := ⟨rfl, fun v g i k h => diagonal_apply_ne _ h, fun v g i => diagonal_apply_eq _ i,
    fun v g j hg => by simp only [P1, e0]; split_ifs with c; · rfl
                       rw [hS.tors v g j hg c]; simp, hS.zero⟩
  have hm1 (a : LCo D.K n) : P1.co a ∈ maximalIdeal U := by
    cases a with
    | par a => cases a with
      | w => exact zero_mem _
      | δ v g i => exact hd v g i
    | t j => exact hm (.t j)
    | c v g a => cases a with
      | y i k => show (diagonal (P.δ v g) - 1 : Mat n U) i k ∈ _
                 rcases eq_or_ne i k with rfl | h
                 · simpa using hd v g i
                 · simp [diagonal_apply_ne _ h, one_apply_ne h]
      | e j => show e0 v g j ∈ _
               simp only [e0]; split_ifs
               · exact zero_mem _
               · exact Ideal.mul_mem_left _ _ (he v g j)
  obtain ⟨Q, -, hQ, hQD, eQ⟩ := lift ρ sρ f1 P1 hm1 hP1 hD1
  let δ' : ∀ v : WildPrime D.K, Dec v.1 → Fin (n + 1) → U := fun v g i => if h : i.1 < n then El.a P.t (P.c v g) ⟨i, h⟩ else 1
  let P2 : Loc D.K n U := { w := 0, δ := δ', t := 0, c := fun v g => ⟨diagonal (δ' v g), 0⟩ }
  have hP2 : IsLoc P2 := diag_isLoc _ δ' (fun _ _ => 0) (fun v i => by
      by_cases h : i.1 < n
      · refine ⟨fun g g' => ?_, isCont_iff_continuous.2 ?_, fun g hg => ?_⟩ <;> simp only [δ', dif_pos h]
        · rw [(hP.comp v).mul g g', a_groupMul]
        · exact (continuous_minor_of_entries _ _ (hya v)).sub ((IsContinuousModMaximalIdealPow.const _).mul (hea v _))
        · exact (hP.tors v g hg).2 _
      · refine ⟨fun g g' => ?_, isCont_iff_continuous.2 ?_, fun g hg => ?_⟩ <;> simp only [δ', dif_neg h]
        · rw [mul_one]
        · exact IsContinuousModMaximalIdealPow.const 1) (fun v j => rfl) (fun v g g' j => by simp) (fun v j => IsContinuousModMaximalIdealPow.const 0) (fun v g j _ => by simp) _
  have hD2 : IsDiagonalLocalPoint Zt P2 := ⟨rfl, fun v g i k h => diagonal_apply_ne _ h, fun v g i => diagonal_apply_eq _ i,
    fun v g j hg => rfl, fun j _ => rfl⟩
  have hd2 (v : WildPrime D.K) (g : Dec v.1) (i) : δ' v g i - 1 ∈ maximalIdeal U := by
    simp only [δ']; split_ifs with h
    · rw [El.a, sub_right_comm]; exact sub_mem (res_minor _ (hy v g) _) (Ideal.mul_mem_left _ _ (he v g _))
    · simp
  have hm2 (a : LCo D.K n) : P2.co a ∈ maximalIdeal U := by
    cases a with
    | par a => cases a with
      | w => exact zero_mem _
      | δ v g i => exact hd2 v g i
    | t j => exact zero_mem _
    | c v g a => cases a with
      | y i k => show (diagonal (δ' v g) - 1 : Mat n U) i k ∈ _
                 rcases eq_or_ne i k with rfl | h
                 · simpa using hd2 v g i
                 · simp [diagonal_apply_ne _ h, one_apply_ne h]
      | e j => exact zero_mem _
  obtain ⟨Q', -, hQ', -, eQ'⟩ := lift ρ sρ f1 P2 hm2 hP2 hD2
  refine ⟨Q, Q', ⟨hQ, hQ'⟩, hQD, fun j => congrFun (congrArg Loc.t eQ) j,
    fun v g i => congrFun (congrFun (congrFun (congrArg (fun P : Loc D.K n U => P.δ) eQ) v) g) i, fun v g j c => ?_, fun v g j => ?_⟩
  · have k : ρ ((Q.c v g).e j) = e0 v g j := congrFun (congrArg El.e (congrFun (congrFun (congrArg Loc.c eQ) v) g)) j
    rw [k]; simp only [e0, if_neg c]
    linear_combination (dprod j (P.δ v g) * (P.c v g).e j) * Ring.inverse_mul_cancel _ (hM v g j)
  · refine (congrFun (congrFun (congrFun (congrArg (fun P : Loc D.K n U => P.δ) eQ') v) g) (Fin.castSucc j)).trans ?_
    simp [P2, δ']

theorem solve (h : b + 2 * D.b ≤ n) (f1 : D.K.F1) {Zt : Set ℕ} {P : Loc D.K n U} {Bk : Blk D A} (φ : U →+* Dm)
    (ρ₁ : R₁ →ₐ[O] U) (ρ₂ : R₂ →+* U) (ρ₃ : R₃ →+* U) (σ₁ : R₁ →+* R₂) (σ₂ : R₂ →+* R₃)
    (e₁ : ∀ x, ρ₂ (σ₁ x) = ρ₁ x) (e₂ : ∀ x, ρ₃ (σ₂ x) = ρ₂ x)
    (c₁ : A →+* R₁) [IsLocalHom ((ρ₁ : R₁ →+* U).comp c₁)]
    (hm : ∀ a, P.co a ∈ maximalIdeal U) (hP : IsLoc P) (hS : Shape b Zt P ((ρ₁ : R₁ →+* U).comp c₁) Bk)
    (S₁ : Sys φ (ρ₁ : R₁ →+* U)) (S₂ : Sys φ ρ₂) (S₃ : Sys φ ρ₃)
    {c : Dm} (hc : c = ∏ j : Fin n, if b ≤ j.1 ∧ j.1 < b + 2 * D.b then φ (P.t j) else 1) (c0 : c ≠ 0)
    (d₁ : Dvs φ (ρ₁ : R₁ →+* U) ρ₂ σ₁ c) (d₂ : Dvs φ ρ₂ ρ₃ σ₂ c) (hp : (p : R₃) ∈ maximalIdeal R₃)
    (mul : ∀ (v : DistinguishedWildPrimes D) (g g' : Dec v.1.1), Bk.c v (g * g') = Bk.c v g * Bk.c v g') (one : ∀ v : DistinguishedWildPrimes D, Bk.c v 1 = 1)
    (cont : ∀ (v : DistinguishedWildPrimes D) i k, IsContinuousModMaximalIdealPow fun g : Dec v.1.1 => Bk.c v g i k) (chr : ∀ (v : DistinguishedWildPrimes D) i, IsChar fun g : Dec v.1.1 => Bk.δ v g i) :
    ∃ Q : Loc D.K n R₃, Q.map ρ₃ = P ∧ IsLoc Q ∧ Shape b Zt Q ((σ₂.comp σ₁).comp c₁) Bk := by
  classical
  obtain ⟨Q₁, Q', ⟨hQ, hQ'⟩, hD, et, ed, ee, ea⟩ := lifts (R₁ := R₁) f1 hm hP hS ρ₁ S₁.surj
  have l₁ := S₁.surj.isLocalHom
  have l₂ := S₂.surj.isLocalHom
  have l₃ := S₃.surj.isLocalHom
  have : IsLocalHom σ₁ := ⟨fun x u => isUnit_of_map_unit (ρ₁ : R₁ →+* U) x (show IsUnit (ρ₁ x) from e₁ x ▸ u.map ρ₂)⟩
  have : IsLocalHom σ₂ := ⟨fun x u => isUnit_of_map_unit ρ₂ x (e₂ x ▸ u.map ρ₃)⟩
  have : IsLocalHom c₁ := ⟨fun x u => isUnit_of_map_unit ((ρ₁ : R₁ →+* U).comp c₁) x (u.map (ρ₁ : R₁ →+* U))⟩
  have : IsLocalHom (σ₁.comp c₁) := RingHom.isLocalHom_comp _ _
  let T₂ : Fin n → R₂ := σ₁ ∘ Q₁.t
  have eT₂ : ρ₂ ∘ T₂ = P.t := funext fun j => (e₁ _).trans (et j)
  have dt (j : Fin n) (a : b ≤ j.1 ∧ j.1 < b + 2 * D.b) : φ (P.t j) ∣ c := by
    have := Finset.dvd_prod_of_mem (fun j : Fin n => if b ≤ j.1 ∧ j.1 < b + 2 * D.b then φ (P.t j) else 1) (Finset.mem_univ j)
    rw [hc]; simpa [a] using this
  have dW (u : Bool) (i k : Fin (2 * D.b + 1)) : φ (W P.t u (sh b i) (sh b k)) ∣ c := by
    rw [hc]; cases u <;>
    · simp only [W, wt, Bool.false_eq_true, if_false, if_true, map_prod, apply_ite φ, map_one, sh_val h]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_
      split_ifs <;> first | exact one_dvd _ | exact dvd_rfl | omega
  have eW₂ (u : Bool) (i k : Fin (n + 1)) : ρ₂ (W T₂ u i k) = W P.t u i k := by rw [map_W, eT₂]
  have nW (u : Bool) (i k : Fin (2 * D.b + 1)) : φ (W P.t u (sh b i) (sh b k)) ≠ 0 := fun z => c0 (zero_dvd_iff.1 (z ▸ dW u i k))
  have exY (v : WildPrime D.K) (g : Dec v.1) (i k : Fin (n + 1)) : ∃ Y : R₂, ρ₂ Y = (P.c v g).y i k ∧
      (i ≠ k → ¬ (IsInsideBlock D b v i ∧ IsInsideBlock D b v k) → Y = 0) ∧ (i = k → ¬ IsInsideBlock D b v i → Y = σ₁ (Q₁.δ v g i)) ∧
      ∀ (hv : v ∈ DistinguishedWildPrimes D) (i' k' : Fin (2 * D.b + 1)), sh b i' = i → sh b k' = k → W T₂ (up v.1) i k * Y = σ₁ (c₁ (Bk.c ⟨v, hv⟩ g i' k')) := by
    by_cases a : IsInsideBlock D b v i ∧ IsInsideBlock D b v k
    · obtain ⟨i', rfl⟩ := exists_sh h a.1
      obtain ⟨k', rfl⟩ := exists_sh h a.2
      have w1 : ρ₁ (W Q₁.t (up v.1) (sh b i') (sh b k')) = W P.t (up v.1) (sh b i') (sh b k') := by
        show (ρ₁ : R₁ →+* U) _ = _
        rw [map_W]; congr 1; exact funext et
      obtain ⟨Y, y1, y2⟩ := d₁ (W Q₁.t (up v.1) (sh b i') (sh b k')) (c₁ (Bk.c ⟨v, a.1.1⟩ g i' k')) ((P.c v g).y (sh b i') (sh b k'))
        ((congrArg (· * _) w1).trans (hS.c ⟨v, a.1.1⟩ g i' k')) (by rw [show (ρ₁ : R₁ →+* U) _ = _ from w1]; exact dW _ i' k')
      refine ⟨Y, y1, fun _ o => absurd a o, fun _ o => absurd a.1 o, fun hv i'' k'' ei ek => ?_⟩
      obtain rfl := sh_inj h ei; obtain rfl := sh_inj h ek
      rw [← y2, map_W]
    · rcases eq_or_ne i k with rfl | ne
      · refine ⟨σ₁ (Q₁.δ v g i), by rw [e₁, ed, hS.chr v g i (fun o => a ⟨o, o⟩)], fun o => absurd rfl o, fun _ _ => rfl,
          fun hv i' k' ei ek => absurd ⟨ei ▸ isInsideBlock_shift h ⟨v, hv⟩ i', ek ▸ isInsideBlock_shift h ⟨v, hv⟩ k'⟩ a⟩
      · exact ⟨0, by rw [map_zero, hS.isZeroOffBlockDiag₂ v g i k ne a], fun _ _ => rfl, fun o => absurd o ne,
          fun hv i' k' ei ek => absurd ⟨ei ▸ isInsideBlock_shift h ⟨v, hv⟩ i', ek ▸ isInsideBlock_shift h ⟨v, hv⟩ k'⟩ a⟩
  choose y hyρ hy0 hyd hyW using exY
  let Y : ∀ v : WildPrime D.K, Dec v.1 → Mat n R₂ := fun v g => Matrix.of (y v g)
  have Yb (v : WildPrime D.K) (g : Dec v.1) : IsZeroOffBlockDiag b v (Y v g) := fun i k => hy0 v g i k
  have YP (v : WildPrime D.K) (g : Dec v.1) : (Y v g).map ρ₂ = (P.c v g).y := by ext i k; exact hyρ v g i k
  have Q1d (v : WildPrime D.K) (i : Fin (n + 1)) := hQ.chr v i
  have Ymul (v : WildPrime D.K) (g g' : Dec v.1) : Y v (g * g') = triangularAlgebraMul T₂ (Y v g) (Y v g') := by
    ext i k
    by_cases a : IsInsideBlock D b v i ∧ IsInsideBlock D b v k
    · have hv := a.1.1
      obtain ⟨i', rfl⟩ := exists_sh h a.1
      obtain ⟨k', rfl⟩ := exists_sh h a.2
      refine S₂.cancel (w := W T₂ (up v.1) (sh b i') (sh b k')) (by rw [eW₂]; exact nW _ i' k') ?_ ?_
      · have := congrFun (congrFun (map_orderMul T₂ ρ₂ (Y v g) (Y v g')) (sh b i')) (sh b k')
        rw [YP, YP, eT₂] at this
        exact (hyρ v _ _ _).trans ((congrFun (congrFun (congrArg El.y ((hP.comp v).mul g g')) _) _).trans this.symm)
      · refine (hyW v _ _ _ hv i' k' rfl rfl).trans ?_
        rw [← triangleWeightedMatrix_apply, tm_omul_eq_mul, Matrix.mul_apply, mul ⟨v, hv⟩ g g', Matrix.mul_apply, map_sum, map_sum]
        refine Fintype.sum_of_injective _ (sh_inj h) _ _ (fun m hm => ?_) fun m => ?_
        · have o : ¬ IsInsideBlock D b v m := fun o => hm (exists_sh h o)
          rw [triangleWeightedMatrix_apply, triangleWeightedMatrix_apply, Yb v g _ _ (fun e => o (by rw [← e]; exact isInsideBlock_shift h ⟨v, hv⟩ i')) (fun q => o q.2), mul_zero, zero_mul]
        · rw [triangleWeightedMatrix_apply, triangleWeightedMatrix_apply, map_mul, map_mul]
          exact congrArg₂ (· * ·) (hyW v g _ _ hv i' m rfl rfl).symm (hyW v g' _ _ hv m k' rfl rfl).symm
    · rcases eq_or_ne i k with rfl | ne
      · have o : ¬ IsInsideBlock D b v i := fun o => a ⟨o, o⟩
        rw [orderMul_apply, Finset.sum_eq_single i (fun m _ hm => by rw [Yb v g i m hm.symm fun q => o q.1]; simp) (by simp)]
        show y v _ i i = cst T₂ i i i * y v g i i * y v g' i i
        rw [hyd v _ i i rfl o, hyd v g i i rfl o, hyd v g' i i rfl o, (Q1d v i).mul g g', map_mul, cst_left, one_mul]
      · rw [Yb v _ i k ne a, (Yb v g).zero_off_block_diag_mul_closed T₂ (Yb v g') i k ne a]
  have Yone (v : WildPrime D.K) : Y v 1 = 1 := by
    ext i k
    by_cases a : IsInsideBlock D b v i ∧ IsInsideBlock D b v k
    · have hv := a.1.1
      obtain ⟨i', rfl⟩ := exists_sh h a.1
      obtain ⟨k', rfl⟩ := exists_sh h a.2
      refine S₂.cancel (w := W T₂ (up v.1) (sh b i') (sh b k')) (by rw [eW₂]; exact nW _ i' k') ?_ ?_
      · refine (hyρ v _ _ _).trans ?_
        rw [(hP.comp v).one]
        simp only [Matrix.one_apply, apply_ite ρ₂, map_one, map_zero]
        simp [Matrix.one_apply]
      · refine (hyW v _ _ _ hv i' k' rfl rfl).trans ?_
        rw [one ⟨v, hv⟩]
        simp only [Matrix.one_apply, (sh_inj h).eq_iff]
        split_ifs with e
        · subst e; simp [W]
        · simp
    · rcases eq_or_ne i k with rfl | ne
      · show y v 1 i i = _
        rw [hyd v _ i i rfl fun o => a ⟨o, o⟩, (Q1d v i).tors 1 (one_tors _), map_one, one_apply_eq]
      · rw [Yb v _ i k ne a, one_apply_ne ne]
  have Ycont (v : WildPrime D.K) (i k) : IsContinuousModMaximalIdealPow fun g : Dec v.1 => Y v g i k := by
    by_cases a : IsInsideBlock D b v i ∧ IsInsideBlock D b v k
    · have hv := a.1.1
      obtain ⟨i', rfl⟩ := exists_sh h a.1
      obtain ⟨k', rfl⟩ := exists_sh h a.2
      refine cont_div ρ₂ S₂.surj (w := W T₂ (up v.1) (sh b i') (sh b k')) (S₂.inj _ (by rw [eW₂]; exact nW _ i' k')) ?_ ?_
      · simpa only [Y, Matrix.of_apply, hyW v _ _ _ hv i' k' rfl rfl] using ((cont ⟨v, hv⟩ i' k').map c₁).map σ₁
      · simpa only [Y, Matrix.of_apply, hyρ] using (isCont_coord_val_iff.1 (hP.comp v).cont).1 (sh b i') (sh b k')
    · rcases eq_or_ne i k with rfl | ne
      · simpa only [Y, Matrix.of_apply, hyd v _ i i rfl (fun o => a ⟨o, o⟩)] using (isCont_iff_continuous.1 (Q1d v i).cont).map σ₁
      · simpa only [fun g => Yb v g i k ne a] using IsContinuousModMaximalIdealPow.const (0 : R₂)
  let T₃ : Fin n → R₃ := σ₂ ∘ T₂
  have eT₃ : ρ₃ ∘ T₃ = P.t := funext fun j => (e₂ _).trans (congrFun eT₂ j)
  let Y₃ : ∀ v : WildPrime D.K, Dec v.1 → Mat n R₃ := fun v g => (Y v g).map σ₂
  let σ := σ₂.comp σ₁
  have eσ (x : R₁) : ρ₃ (σ x) = ρ₁ x := (e₂ _).trans (e₁ x)
  have Y3P (v : WildPrime D.K) (g : Dec v.1) : (Y₃ v g).map ρ₃ = (P.c v g).y := by
    ext i k; exact (e₂ _).trans (hyρ v g i k)
  have Y3m (v : WildPrime D.K) (g : Dec v.1) (i k) : (Y₃ v g - 1) i k ∈ maximalIdeal R₃ := fun u => hm (.c v g (.y i k)) (by
    have := u.map ρ₃
    simpa [ElementCoordinate.val, Loc.co, ← Y3P, apply_ite ρ₃, Matrix.one_apply] using this)
  have Obj42 (v : WildPrime D.K) (g g' : Dec v.1) : Y₃ v (g * g') = triangularAlgebraMul T₃ (Y₃ v g) (Y₃ v g') := by simp [Y₃, Ymul, map_orderMul, T₃]
  have Y3b (v : WildPrime D.K) (g : Dec v.1) : IsZeroOffBlockDiag b v (Y₃ v g) := fun i k ne a => by simp [Y₃, Yb v g i k ne a]
  have Pu (v : WildPrime D.K) (g : Dec v.1) (j : Fin n) : IsUnit (dprod j (σ ∘ Q₁.δ v g)) := unit_res (res_dprod (fun i u => by
    have := u.map ρ₃
    simp only [map_sub, map_one, Function.comp_apply, eσ, ed] at this
    exact hm (.par (.δ v g i)) this) j)
  have em (j : Fin n) (v : WildPrime D.K) (g : Dec v.1) : ρ₃ (minor T₃ j (Y₃ v g)) = minor P.t j (P.c v g).y := by
    rw [map_minor, eT₃, Y3P]
  have exE (v : WildPrime D.K) (g : Dec v.1) (j : Fin n) : ∃ E : R₃, ρ₃ E = (P.c v g).e j ∧
      (¬ InE D b v j.1 → E = minor T₃ j (Y₃ v g) * Ring.inverse (dprod j (σ ∘ Q₁.δ v g)) * σ ((Q₁.c v g).e j)) ∧
      (InE D b v j.1 → T₃ j * E = minor T₃ j (Y₃ v g) - σ (Q'.δ v g (Fin.castSucc j))) := by
    by_cases a : InE D b v j.1
    · obtain ⟨E, z1, z2⟩ := d₂ (T₂ j) (minor T₂ j (Y v g) - σ₁ (Q'.δ v g (Fin.castSucc j))) ((P.c v g).e j) (by
          rw [map_sub, map_minor, eT₂, YP, e₁, ea, El.a, show ρ₂ (T₂ j) = P.t j from congrFun eT₂ j]; ring)
        (by rw [show ρ₂ (T₂ j) = P.t j from congrFun eT₂ j]; exact dt j a.2)
      exact ⟨E, z1, fun o => absurd a o, fun _ => z2.trans (by rw [map_sub, map_minor]; rfl)⟩
    · refine ⟨_, ?_, fun _ => rfl, fun o => absurd o a⟩
      have hi := congrArg ρ₃ (Ring.inverse_mul_cancel _ (Pu v g j))
      rw [map_mul, map_one, map_dprod] at hi
      rw [show ρ₃ ∘ (σ ∘ Q₁.δ v g) = P.δ v g from funext fun i => (eσ _).trans (ed v g i)] at hi
      rw [map_mul, map_mul, em, eσ]
      linear_combination ρ₃ (Ring.inverse (dprod j (σ ∘ Q₁.δ v g))) * ee v g j a + (P.c v g).e j * hi
  choose E hEρ hEo hEi using exE
  let X : ∀ v : WildPrime D.K, Dec v.1 → El n R₃ := fun v g => ⟨Y₃ v g, E v g⟩
  have XP (v : WildPrime D.K) (g : Dec v.1) : (X v g).map ρ₃ = P.c v g := El.ext (Y3P v g) (funext (hEρ v g))
  have Xa (v : WildPrime D.K) (g : Dec v.1) (j : Fin n) (a : InE D b v j.1) : El.a T₃ (X v g) j = σ (Q'.δ v g (Fin.castSucc j)) := by
    simp only [El.a, X, hEi v g j a]; ring
  have nT (j : Fin n) (v : WildPrime D.K) (a : InE D b v j.1) : φ (ρ₃ (T₃ j)) ≠ 0 := by
    rw [show ρ₃ (T₃ j) = P.t j from congrFun eT₃ j]; exact fun z => c0 (zero_dvd_iff.1 (z ▸ dt j a.2))
  have Xmul (v : WildPrime D.K) (g g' : Dec v.1) : X v (g * g') = groupLaw₂ T₃ (X v g) (X v g') := by
    refine El.ext (Obj42 v g g') (funext fun j => ?_)
    show E v (g * g') j = _
    by_cases a : InE D b v j.1
    · refine S₃.cancel (nT j v a) ?_ ?_
      · rw [hEρ, (hP.comp v).mul g g', ← XP v g, ← XP v g']
        simp only [groupLaw₂, X, map_add, map_sub, map_mul, map_minor, map_defect, eT₃, El.map, Function.comp_apply,
          show ρ₃ (T₃ j) = P.t j from congrFun eT₃ j]
      · have k := a_groupMul T₃ (X v g) (X v g') j
        rw [Xa v g j a, Xa v g' j a, ← map_mul, ← (hQ'.chr v (Fin.castSucc j)).mul g g'] at k
        simp only [El.a, groupLaw₂, X] at k
        rw [hEi v _ j a, Obj42]
        simp only [groupLaw₂, X]
        linear_combination k
    · have el := congrArg σ (central_part_mul_of_diagonal hQ hD v g g' j)
      simp only [map_add, map_sub, map_mul, map_dprod] at el
      have dp : dprod j (σ ∘ Q₁.δ v (g * g')) = dprod j (σ ∘ Q₁.δ v g) * dprod j (σ ∘ Q₁.δ v g') := by
        simp only [dprod, ← Finset.prod_mul_distrib, Function.comp_apply]
        exact Finset.prod_congr rfl fun i _ => by rw [(Q1d v i).mul g g', map_mul]
      simp only [groupLaw₂, X, (Y3b v g).defect T₃ a, zero_add]
      rw [hEo v _ j a, hEo v g j a, hEo v g' j a, Obj42, minor_algebraMul_eq_mul_add_defect, (Y3b v g).defect T₃ a, mul_zero, add_zero, dp, Ring.mul_inverse_rev]
      show _ * σ ((Q₁.c v (g * g')).e j) = _
      rw [el, show σ (Q₁.t j) = T₃ j from rfl]
      linear_combination (minor T₃ j (Y₃ v g) * minor T₃ j (Y₃ v g') * Ring.inverse (dprod j (σ ∘ Q₁.δ v g')) * σ ((Q₁.c v g').e j)) *
          Ring.inverse_mul_cancel _ (Pu v g j) +
        (minor T₃ j (Y₃ v g) * minor T₃ j (Y₃ v g') * Ring.inverse (dprod j (σ ∘ Q₁.δ v g)) * σ ((Q₁.c v g).e j)) *
          Ring.inverse_mul_cancel _ (Pu v g' j)
  have Xone (v : WildPrime D.K) : X v 1 = 1 := by
    have y1 : Y₃ v 1 = 1 := by simp [Y₃, Yone]
    refine El.ext y1 (funext fun j => ?_)
    show E v 1 j = 0
    by_cases a : InE D b v j.1
    · refine S₃.cancel (nT j v a) ?_ ?_
      · rw [hEρ, (hP.comp v).one, map_zero]; rfl
      · rw [hEi v 1 j a, y1, minor_one, (hQ'.chr v _).tors 1 (one_tors _), map_one, sub_self, mul_zero]
    · rw [hEo v 1 j a, (hQ.comp v).one]; simp
  have Obj41 (v : WildPrime D.K) (i k) : IsContinuousModMaximalIdealPow fun g : Dec v.1 => Y₃ v g i k := (Ycont v i k).map σ₂
  have Econt (v : WildPrime D.K) (j : Fin n) : IsContinuousModMaximalIdealPow fun g : Dec v.1 => E v g j := by
    by_cases a : InE D b v j.1
    · refine cont_div ρ₃ S₃.surj (w := T₃ j) (S₃.inj _ (nT j v a)) ?_ ?_
      · simpa only [hEi v _ j a] using (continuous_minor_of_entries T₃ j (Obj41 v)).sub ((isCont_iff_continuous.1 (hQ'.chr v (Fin.castSucc j)).cont).map σ)
      · simpa only [hEρ] using (isCont_coord_val_iff.1 (hP.comp v).cont).2 j
    · simpa only [hEo v _ j a, dprod, Function.comp_apply] using ((continuous_minor_of_entries T₃ j (Obj41 v)).mul (ct_inv (continuous_fintype_prod fun i : {i : Fin (n + 1) // j.1 < i.1} =>
        (isCont_iff_continuous.1 (Q1d v i).cont).map σ) fun g => Pu v g j)).mul (((isCont_coord_val_iff.1 (hQ.comp v).cont).2 j).map σ)
  have mE (v : WildPrime D.K) (g : Dec v.1) (j : Fin n) : E v g j ∈ maximalIdeal R₃ := fun u => hm (.c v g (.e j)) (by
    simpa [hEρ, Loc.co, ElementCoordinate.val] using u.map ρ₃)
  have fin {v : WildPrime D.K} {d : Dec v.1 → R₃} (cd : IsContinuousModMaximalIdealPow d) (od : d 1 = 1) (md : ∀ g g', d (g * g') = d g * d g')
      (rd : ∀ g, d g - 1 ∈ maximalIdeal R₃) {g : Dec v.1} (hg : ↑g ∈ Tors v.1) (hd : ρ₃ (d g) = 1) : d g = 1 := by
    obtain ⟨m, m0, e⟩ := tors_pow cd od md rd hp hg
    exact S₃.one _ hd m m0 e
  let Q : Loc D.K n R₃ :=
    { w := σ (c₁ Bk.w)
      δ := fun v g i => if a : IsInsideBlock D b v i then σ (c₁ (Bk.δ ⟨v, a.1⟩ g ⟨i.1 - b, by have := a.2.2; have : D.N = 2 * D.b + 1 := rfl; omega⟩))
        else σ (Q₁.δ v g i)
      t := T₃, c := X }
  have Bδ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin (2 * D.b + 1)) (l : (sh b i : Fin (n + 1)).1 - b < D.N) :
      Bk.δ v g ⟨(sh b i : Fin (n + 1)).1 - b, l⟩ = Bk.δ v g i := by
    congr 1; apply Fin.ext; show (sh b i : Fin (n + 1)).1 - b = i.1; rw [sh_val h]; omega
  refine ⟨Q, ?_, ⟨fun v i => ?_, fun v => ⟨Xone v, Xmul v, isCont_coord_val_iff.2 ⟨Obj41 v, Econt v⟩⟩, fun v g hg => ⟨?_, fun j => ?_⟩⟩,
    ⟨rfl, fun v g i => ?_, fun v g i k => ?_, Y3b, fun v g i o => ?_, fun v g j hg o => ?_, fun j hj => ?_⟩⟩
  · refine Loc.ext ((eσ _).trans hS.w.symm) (funext fun v => funext fun g => funext fun i => ?_) eT₃ (funext fun v => funext fun g => XP v g)
    show ρ₃ (dite _ _ _) = _
    split_ifs with a
    · obtain ⟨i', rfl⟩ := exists_sh h a
      rw [eσ]
      refine Eq.trans ?_ (hS.δ ⟨v, a.1⟩ g i').symm
      rw [Bδ ⟨v, a.1⟩ g i', RingHom.comp_apply, RingHom.coe_coe]
    · rw [eσ, ed]
  · by_cases a : IsInsideBlock D b v i
    · refine ⟨fun g g' => ?_, isCont_iff_continuous.2 ?_, fun g hg => ?_⟩ <;> simp only [Q, dif_pos a]
      · rw [(chr ⟨v, a.1⟩ _).mul g g', map_mul, map_mul]
      · exact ((isCont_iff_continuous.1 (chr ⟨v, a.1⟩ _).cont).map c₁).map σ
      · rw [(chr ⟨v, a.1⟩ _).tors g hg, map_one, map_one]
    · refine ⟨fun g g' => ?_, isCont_iff_continuous.2 ?_, fun g hg => ?_⟩ <;> simp only [Q, dif_neg a]
      · rw [(Q1d v i).mul g g', map_mul]
      · exact (isCont_iff_continuous.1 (Q1d v i).cont).map σ
      · rw [(Q1d v i).tors g hg, map_one]
  · refine fin (d := fun g => (toMat T₃ (Y₃ v g)).det) (continuous_det_toMat _ (Obj41 v)) ?_ ?_ (fun g => res_det _ (Y3m v g)) hg ?_
    · simp [Y₃, Yone]
    · intro g g'; rw [Obj42, toMat_orderMul, det_mul]
    · rw [RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, eT₃, Y3P]; exact (hP.tors v g hg).1
  · refine fin (d := fun g => El.a T₃ (X v g) j) ((continuous_minor_of_entries T₃ j (Obj41 v)).sub ((IsContinuousModMaximalIdealPow.const _).mul (Econt v j))) ?_ ?_
      (fun g => ?_) hg ?_
    · simp [Xone, El.a, minor_one]
    · intro g g'; rw [Xmul, a_groupMul]
    · rw [El.a, sub_right_comm]; exact sub_mem (res_minor _ (Y3m v g) _) (Ideal.mul_mem_left _ _ (mE v g j))
    · simp only [El.a, X, map_sub, map_mul, em, hEρ, show ρ₃ (T₃ j) = P.t j from congrFun eT₃ j]; exact (hP.tors v g hg).2 j
  · show dite _ _ _ = _
    rw [dif_pos (isInsideBlock_shift h v i)]
    show σ (c₁ _) = _
    rw [Bδ v g i]; rfl
  · show W (σ₂ ∘ T₂) _ _ _ * σ₂ (y v.1 g (sh b i) (sh b k)) = _
    rw [← map_W, ← map_mul, hyW v.1 g _ _ v.2 i k rfl rfl]; rfl
  · show σ₂ (y v g i i) = dite _ _ _
    rw [dif_neg o, hyd v g i i rfl o]; rfl
  · show E v g j = 0
    rw [hEo v g j o, hD.tors v g j hg]; simp
  · show σ₂ (σ₁ (Q₁.t j)) = 0
    rw [hD.zero j hj, map_zero, map_zero]

end ArtinAllFieldsProofs.BlockDiagonalPoints
