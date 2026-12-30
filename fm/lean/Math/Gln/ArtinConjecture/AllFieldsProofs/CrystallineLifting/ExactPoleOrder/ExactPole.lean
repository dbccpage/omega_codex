import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExactPoleOrder.TopExteriorPower
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped TensorProduct Matrix
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L PadicHodge
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFieldsProofs.BaseRepresentationDeRham
namespace ArtinAllFieldsProofs.ExactPoleOrder
variable {p : ℕ} [Fact p.Prime]

def sFst (n i : ℕ) (hi : i ≤ n) : PeriodModule.Sub n i :=
  ⟨Finset.univ.map (Fin.castLEEmb hi), by simp⟩

theorem ordE_initialSegment_eq_castLE (n i : ℕ) (hi : i ≤ n) : PeriodModule.CauchyBinetCompoundMatrix.subsetOrderEnum (sFst n i hi) = Fin.castLE hi :=
  (Finset.orderEmbOfFin_unique (sFst n i hi).2 (fun x => by simp [sFst]) (Fin.strictMono_castLE hi)).symm

theorem pole (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : UnramifiedQuadraticBase C ≤ 𝒦) {w₀ : ℕ} {V : LRep p C.N}
    {χ : PadicHodge.Γ p → (Qp p)ˣ} (hχ : IsChi χ) {u : Fin C.N → PadicHodge.Γ p → (Qp p)ˣ}
    (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1)))
    (hsum : ∀ g ∈ H0 p, ∀ i j : Fin C.N, ((0 < i.val ∧ i.val < C.N - 1) ∨ (0 < j.val ∧ j.val < C.N - 1)) →
      (V g).val i j = if i = j then (twistedOrdinaryCharacter C χ u w₀ i g : Qp p) else 0)
    (hpole : ∃ x : Fin C.N → ArtinSoluble.P.BdRScalarExtension p, (∀ i, x i ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧
      (∀ g ∈ H0 p, (((twistedOrdinaryCharacter C χ u w₀ (Fin.last _) g)⁻¹ : (Qp p)ˣ) : Qp p) •
        ((V g).val.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) *ᵥ fun i => ArtinSoluble.P.DeRhamPeriods₂.ga g (x i)) = x) ∧
      (∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-(C.h 0 - C.h (Fin.last _)))) ∧
      ∃ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-(C.h 0 - C.h (Fin.last _)) + 1))
    {i : ℕ} (hi1 : 1 ≤ i) (hiN : i < C.N) :
    ∃ v0 : PeriodModule.Sub C.N i → ArtinSoluble.P.BdRScalarExtension p, WedgeTwistInvariantVector₂ C 𝒦 V χ u w₀ i v0 ∧
      ∃ s, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (v0 s) ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-(C.h 0 - C.h (Fin.last _)) + 1) := by
  classical
  obtain ⟨x, hxe, hxi, -, a, ha⟩ := hpole
  have hG := Soft.le_h0 h𝒦
  let al' := algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)
  let S0 := sFst C.N i hiN.le
  have hxi' : ∀ g ∈ H0 p, (V g).val.map al' *ᵥ (fun r => ArtinSoluble.P.DeRhamPeriods₂.ga g (x r)) =
      fun r => al' (twistedOrdinaryCharacter C χ u w₀ (Fin.last _) g : Qp p) * x r := fun g hg => funext fun r => by
    have e := congrFun (hxi g hg) r
    simp only [Pi.smul_apply, Algebra.smul_def] at e
    rw [← e, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  have hna : ¬ (0 < a.val ∧ a.val < C.N - 1) := fun hm => ha <| by
    have hd := PeriodModule.PeriodDataCongruence.deRhamBasis_character_mul _ _ 1 _ _ (PeriodModule.PeriodDataCongruence.deRhamBasis_character_inv _ 1 _ (Soft.deRhamType_psi_character hχ hu w₀ (Fin.last _) 1))
      (Soft.deRhamType_psi_character hχ hu w₀ a 1)
    refine ArtinSoluble.P.DeRhamPeriods₂.fil_le (char_per _ _ hd (Soft.h0_open C) (x := x a) fun g hg => ?_).1 ?_
    · have e := congrFun (hxi g hg) a
      simp only [Pi.smul_apply, Algebra.smul_def, Matrix.mulVec, dotProduct, Matrix.map_apply] at e
      rw [Fintype.sum_eq_single a (fun b hb => by rw [hsum g hg a b (.inl hm), if_neg hb.symm, map_zero, zero_mul]),
        hsum g hg a a (.inl hm), if_pos rfl, ← mul_assoc, ← map_mul] at e
      exact e
    · have hl : a ≠ Fin.last _ := fun e => by rw [e] at hm; simp [Const.N] at hm
      have : (1 : ℤ) ≤ C.κ * (a.val : ℤ) := by
        have h1 := C.κ_pos; have h2 := hm.1
        exact_mod_cast Nat.mul_pos h1 h2
      simp [Soft.htP, hl, Const.h]
      nlinarith [this, (Int.natCast_nonneg w₀)]
  let X : Matrix (Fin C.N) (Fin C.N) (ArtinSoluble.P.BdRScalarExtension p) := .of fun r c => if c.val = 0 then x r else if r = c then 1 else 0
  have hX : ∀ r c, X r c ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p := fun r c => by
    simp only [X, Matrix.of_apply]; split_ifs
    · exact hxe r
    · exact one_mem _
    · exact zero_mem _
  let v0 : PeriodModule.Sub C.N i → ArtinSoluble.P.BdRScalarExtension p := fun s => PeriodModule.cmp i X s S0
  refine ⟨v0, ⟨fun s => ?_, fun g hg => funext fun s => ?_⟩, ?_⟩
  · simp only [v0, PeriodModule.cmp, Matrix.det_apply]
    refine sum_mem fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · rw [one_smul]; exact prod_mem fun r _ => hX _ _
    · rw [Units.neg_smul, one_smul]; exact neg_mem (prod_mem fun r _ => hX _ _)
  · have hg0 := hG hg
    let d : Fin C.N → Qp p := fun c => twistedOrdinaryCharacter C χ u w₀ (Equiv.swap 0 (Fin.last _) c) g
    have hY : ∀ r (c : Fin C.N), c.val < i →
        ((V g).val.map al' * X.map (ArtinSoluble.P.DeRhamPeriods₂.ga g)) r c = X r c * al' (d c) := fun r c hc => by
      by_cases h0 : c.val = 0
      · have hc0 : c = 0 := Fin.ext h0
        subst hc0
        have e := congrFun (hxi' g hg0) r
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, X, Matrix.of_apply, h0, if_true, d,
          Equiv.swap_apply_left] at e ⊢
        rw [e, mul_comm]
      · have hcm : 0 < c.val ∧ c.val < C.N - 1 := ⟨Nat.pos_of_ne_zero h0, by omega⟩
        have h1 : c ≠ 0 := fun e => h0 (by rw [e]; rfl)
        have h2 : c ≠ Fin.last _ := fun e => by rw [e] at hcm; simp [Const.N] at hcm
        simp only [Matrix.mul_apply, Matrix.map_apply, X, Matrix.of_apply, h0, if_false, d,
          Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [Fintype.sum_eq_single c (fun b hb => by simp [hb]), if_pos rfl, map_one, mul_one, hsum g hg0 r c (.inr hcm)]
        by_cases hr : r = c
        · subst hr; simp [al']
        · simp [hr]
    have hcol : PeriodModule.cmp i ((V g).val.map al' * X.map (ArtinSoluble.P.DeRhamPeriods₂.ga g)) s S0 =
        al' (partialCharacterProduct C χ u w₀ i g : Qp p) * v0 s := by
      simp only [v0, PeriodModule.CauchyBinetCompoundMatrix.cmp_eq]
      rw [show ((V g).val.map al' * X.map (ArtinSoluble.P.DeRhamPeriods₂.ga g)).submatrix (PeriodModule.CauchyBinetCompoundMatrix.subsetOrderEnum s) (PeriodModule.CauchyBinetCompoundMatrix.subsetOrderEnum S0) =
          X.submatrix (PeriodModule.CauchyBinetCompoundMatrix.subsetOrderEnum s) (PeriodModule.CauchyBinetCompoundMatrix.subsetOrderEnum S0) * Matrix.diagonal (fun c => al' (d (PeriodModule.CauchyBinetCompoundMatrix.subsetOrderEnum S0 c))) from by
        ext r c
        rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.submatrix_apply,
          hY _ _ (by rw [ordE_initialSegment_eq_castLE]; exact c.isLt)], Matrix.det_mul, Matrix.det_diagonal,
        PeriodModule.CompoundMinorVanishing.prod_orderEmb_eq_prod_subset S0 (fun c => al' (d c)), ← map_prod, mul_comm]
      congr 1
      simp only [d, ← Units.coe_prod, partialCharacterProduct]
      congr 2
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext c
      simp only [S0, sFst, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨b, e⟩ => e ▸ b.isLt, fun h => ⟨⟨c.val, h⟩, Fin.ext rfl⟩⟩
    rw [PeriodModule.CauchyBinetCompoundMatrix.cmp_mul, Matrix.mul_apply] at hcol
    rw [PeriodModule.CompoundMinorVanishing.cmp_map] at hcol
    erw [PeriodModule.CompoundMinorVanishing.cmp_map (i := i) (ArtinSoluble.P.DeRhamPeriods₂.ga g : ArtinSoluble.P.BdRScalarExtension p →+* ArtinSoluble.P.BdRScalarExtension p) X] at hcol
    simp only [Matrix.map_apply] at hcol
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, PeriodModule.twistedExteriorPower₂, Matrix.smul_apply, smul_eq_mul, map_mul]
    simp only [mul_assoc, ← Finset.mul_sum]
    refine (congrArg (al' ((partialCharacterProduct C χ u w₀ i g)⁻¹ : (Qp p)ˣ) * ·) hcol).trans ?_
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  ·
    have hin : a.val = 0 ∨ a = Fin.last _ := by
      by_contra h; push Not at h
      refine hna ⟨Nat.pos_of_ne_zero h.1, ?_⟩
      have := Fin.val_ne_of_ne h.2
      have := a.isLt
      simp [Const.N] at *; omega
    let π : Fin i → Fin C.N := fun c => if c.val = 0 then a else Fin.castLE hiN.le c
    have ne : ∀ c c' : Fin i, c'.val ≠ 0 → π c = Fin.castLE hiN.le c' → c = c' := fun c c' h e => by
      simp only [π] at e
      split_ifs at e with h0
      · rcases hin with h' | h'
        · exact absurd (by rw [e] at h'; simpa using h') h
        · exfalso
          have := congrArg Fin.val e
          rw [h'] at this
          have h2 : C.N = 2 * C.b + 1 := rfl
          have h3 := c'.isLt; simp only [Fin.val_last, Fin.val_castLE] at this
          have h4 : i ≤ 2 * C.b := Nat.le_of_lt_succ (lt_of_lt_of_eq hiN h2)
          omega
      · exact Fin.ext (by simpa using congrArg Fin.val e)
    have πinj : Function.Injective π := fun c c' e => by
      by_cases h' : c'.val = 0
      · by_cases h : c.val = 0
        · exact Fin.ext (h.trans h'.symm)
        · exact (ne c' c h (by rw [← e]; simp [π, h])).symm
      · exact ne c c' h' (by rw [e]; simp [π, h'])
    let S : PeriodModule.Sub C.N i := ⟨Finset.univ.image π, by rw [Finset.card_image_of_injective _ πinj]; simp⟩
    have hex : ∀ r, ∃ c, π c = PeriodModule.CauchyBinetCompoundMatrix.subsetOrderEnum S r := fun r => by
      have := Finset.orderEmbOfFin_mem S.1 S.2 r
      exact (Finset.mem_image.1 this).imp fun c h => h.2
    choose e he using hex
    have einj : Function.Injective e := fun r r' h => PeriodModule.CauchyBinetCompoundMatrix.subsetOrderEnum_injective S (by rw [← he r, ← he r', h])
    let σ : Equiv.Perm (Fin i) := Equiv.ofBijective e (Finite.injective_iff_bijective.1 einj)
    let M : Matrix (Fin i) (Fin i) (ArtinSoluble.P.BdRScalarExtension p) := X.submatrix π (Fin.castLE hiN.le)
    have hM : M.det = x a := by
      rw [Matrix.det_of_lowerTriangular M (fun r c hrc => ?_), Finset.prod_eq_single ⟨0, hi1⟩]
      · simp [M, X, π]
      · intro c _ hc
        have h0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
        have h1 : ¬ (Fin.castLE hiN.le c).val = 0 := h0
        simp only [M, X, π, Matrix.submatrix_apply, Matrix.of_apply, h0, h1, if_false, if_true]
      · simp
      · change (r : Fin i) < c at hrc
        have h0 : c.val ≠ 0 := by have := Fin.lt_def.1 hrc; omega
        have : π r ≠ Fin.castLE hiN.le c := fun h => hrc.ne (ne r c h0 h)
        have h1 : ¬ (Fin.castLE hiN.le c).val = 0 := h0
        simp only [M, X, Matrix.submatrix_apply, Matrix.of_apply, h1, this, if_false]
    refine ⟨S, fun h => ha ?_⟩
    have e1 : v0 S = Equiv.Perm.sign σ • x a := by
      simp only [v0, PeriodModule.CauchyBinetCompoundMatrix.cmp_eq, S0]
      rw [ordE_initialSegment_eq_castLE, show X.submatrix (PeriodModule.CauchyBinetCompoundMatrix.subsetOrderEnum S) (Fin.castLE hiN.le) = M.submatrix σ id from by
        ext r c; simp [M, σ, he], Matrix.det_permute, hM, Units.smul_def, zsmul_eq_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [e1, hs] at h
    · simpa using h
    · simpa using neg_mem h

end ArtinAllFieldsProofs.ExactPoleOrder
