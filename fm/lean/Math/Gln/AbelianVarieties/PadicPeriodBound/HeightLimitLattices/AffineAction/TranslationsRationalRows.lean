import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.AffineMaps

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone MumfordTateTateForms Setup Arena
universe u v
namespace Ca

theorem lin_tr {R C F : Type} [Fintype R] [DecidableEq R] [CommRing F] (M : Matrix R R F) (r : R) (w : C → ℤ)
    (h : ∀ r', M r' r = (1 : Matrix R R F) r' r) :
    Aff.map (Int.castRingHom F) (Aff.tr (vecMulVec (Pi.single r 1) w)).1 * Aff.lin M =
      Aff.lin M * Aff.map (Int.castRingHom F) (Aff.tr (vecMulVec (Pi.single r 1) w)).1 := by
  refine Aff.ext ?_ ?_
  · simp [Aff.map, Aff.tr, Aff.lin]
  · ext r' c
    simp [Aff.map, Aff.tr, Aff.lin, Matrix.mul_apply, vecMulVec_apply, Pi.single_apply, h, Matrix.one_apply]

theorem exists_den {K I : Type} [Field K] [NumberField K] [Fintype I] (u : I → K) : ∃ (d : ℕ) (m : ℝ), d ≠ 0 ∧ (d : ℝ) ≤ m ∧
    ∀ x, Ent K m (u x * d) := by
  classical
  have : Algebra.IsAlgebraic ℤ K := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨y, y0, hy⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image u)
  refine ⟨y.natAbs, y.natAbs + ∑ p : I × (K →+* ℂ), ‖p.2 (u p.1 * y.natAbs)‖, Int.natAbs_ne_zero.2 y0,
    le_add_of_nonneg_right (by positivity), fun x => ⟨?_, fun σ => ?_⟩⟩
  · have := hy (u x) (by simp)
    rw [zsmul_eq_mul, mul_comm] at this
    rw [Nat.cast_natAbs]
    rcases abs_choice y with e | e <;> rw [e]
    · exact this
    · simpa using this.neg
  · exact le_add_of_nonneg_of_le (by positivity) (Finset.single_le_sum (f := fun p : I × (K →+* ℂ) => ‖p.2 (u p.1 * y.natAbs)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (x, σ)))

variable {K : IntermediateField ℚ ℂ} {g : ℕ} {Δ : PolarisedTorusThetaData K g} {J : Type} [Fintype J] {j : J → ℕ} {Cr : Carrier (g + g) j}
  {s : ℕ} {gap : ℝ} {E : Big Δ Cr s gap} {A : Arith} {Ar : Arena A E.S}

theorem extend_top_extraIndex_eq_zero {F : Type} [_root_.Zero F] (w : Idx (g + g) j → F) (k) : Function.extend Cr.top w 0 (Cr.sp k) = 0 :=
  Function.extend_apply' _ _ _ fun ⟨x, e⟩ => (Cr.top_co x).2 ⟨k, e.symm⟩
theorem update_extend_top_eq_self {F : Type} [_root_.Zero F] (w : Idx (g + g) j → F) (k) :
    Function.update (Function.extend Cr.top w 0) (Cr.sp k) 0 = Function.extend Cr.top w 0 :=
  Function.update_eq_self_iff.2 (extend_top_extraIndex_eq_zero w k).symm
theorem a_col (O : E.Eye) {r} (h : Cr.lv r = 0) (h' : r ≠ Cr.sp 0) (r') : O.a.1 r' r = (1 : Matrix _ _ ℂ) r' r := by
  obtain ⟨z, e⟩ := O.a_eq
  rw [e, mul_diagonal, Function.update_of_ne h', Cr.θ_zero _ _ _ _ (.inr h)]
  simp
theorem a_row (O : E.Eye) {r} (h : Cr.lv r = 0) (h' : r ≠ Cr.sp 0) (r') : O.a.1 r r' = (1 : Matrix _ _ ℂ) r r' := by
  obtain ⟨z, e⟩ := O.a_eq
  rw [e, mul_diagonal, Cr.θ_zero _ _ _ _ (.inl h), Matrix.one_apply]
  split_ifs with e'
  · subst e'; rw [Function.update_of_ne h']; simp
  · simp
theorem extraIndex_ne_of_ne {a b : Fin 3} (h : a ≠ b) : Cr.sp a ≠ Cr.sp b := Cr.sp.injective.ne h

theorem row_comm (O : E.Eye) (w : Idx (g + g) j → ℂ) {C : Type} :
    (addRow (C := C) (Cr.sp 1) (Function.extend Cr.top w 0)).1 * Aff.lin O.a.1 =
      Aff.lin O.a.1 * (addRow (Cr.sp 1) (Function.extend Cr.top (tensorPowerAction j Δ.per⁻¹ w) 0)).1 := by
  have h₁ : O.a.1 *ᵥ Pi.single (Cr.sp 1) 1 = Pi.single (Cr.sp 1) 1 := by
    ext r
    rw [mulVec_single_one, Matrix.col_apply, a_col O (Cr.level_sp_eq_zero 1) (extraIndex_ne_of_ne (by decide)), Matrix.one_apply, Pi.single_apply]
  have h₂ : Function.extend Cr.top w 0 ᵥ* O.a.1 = Function.extend Cr.top (tensorPowerAction j Δ.per⁻¹ w) 0 := by
    obtain ⟨z, e⟩ := O.a_eq
    rw [e, ← vecMul_vecMul, Cr.θ_top, Om', transpose_transpose]
    ext r
    rw [vecMul_diagonal]
    by_cases h : r = Cr.sp 0
    · rw [h, extend_top_extraIndex_eq_zero, zero_mul]
    · rw [Function.update_of_ne h]; simp
  refine Aff.ext ?_ (by simp [addRow, Aff.nil, Aff.lin])
  change (1 + vecMulVec _ _) * O.a.1 = O.a.1 * (1 + vecMulVec _ _)
  rw [update_extend_top_eq_self, update_extend_top_eq_self, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul, mul_vecMulVec, h₁, h₂, Matrix.one_mul, Matrix.mul_one]
end Ca

open Ca in
theorem opsQ (hT : MonomialMatrixTauStatement) (hS : SubStmt) : LatticeOperatorsStatement := by
  intro K _ g Δ J _ j Cr s gap E A Ar
  classical
  refine ⟨fun r k a h0 h1 => ?_, fun u => ?_⟩
  · have el := translation_mem_of_abs_le (S := E.S) (fun _ => Pi.single r 1) k a (single_le r (fun _ => 1) one_le_N)
    refine ⟨_, th_keeps hT Ar.W (dg (trc (fun _ => Pi.single r 1) k a))
      (fun i => Units.map (Aff.map (Int.castRingHom _)) (trc (S := E.S) (fun _ => Pi.single r 1) k a i)) (m := 1) 1 one_ne_zero
      (by simp) (fun i r₁ r₂ => ?_) (fun i r₁ c => ?_), fun O Lk x => ?_⟩
    · rw [Nat.cast_one, mul_one]
      refine ent_int _ ((1 : Matrix _ _ ℤ) r₁ r₂) ?_
      rw [Matrix.one_apply]; split_ifs <;> simp
    · refine ent_int _ (vecMulVec _ _ r₁ c) ?_
      simp only [vecMulVec_apply, Pi.single_apply]; split_ifs <;> simp
    · have Ls := hS Lk O.et
      have p := Ls.pol.1 _ el
      rw [Big.Eye.red, th_red hT Ls _ _ _ p fun i q => Aff.ext (by ext; exact map_intCast (O.V.σ i q) _) (by ext; exact map_intCast (O.V.σ i q) _)]
      refine sub_swap Ls p (Ls.pol.2.1 _) (Ls.pol.2.1 _) p (funext fun i => funext fun q => Units.ext ?_)
        (funext fun i => Units.ext (lin_tr _ r _ (a_col O h0 h1))) _
      change _ * (O.k i q).1 = (O.k i q).1 * _
      rw [O.k_eq]
      exact lin_tr _ r _ fun r' => Cr.θ_zero _ _ _ _ (.inr h0)
  · obtain ⟨d, m, d0, dm, hd⟩ := exists_den u
    have m0 : 0 ≤ m := (Nat.cast_nonneg d).trans dm
    have z0 : ∀ i, Ent (E.S.L i) m 0 := fun i => by simpa using ent_int (E.S.L i) (m := m) 0 (by simpa using m0)
    refine ⟨_, th_keeps hT Ar.W 1 (fun i => addRow (Cr.sp 1) (Function.extend Cr.top (fun x => (E.dat i).κ (u x)) 0))
      d d0 dm (fun i r₁ r₂ => ?_) (fun i _ _ => z0 i), fun O Lk x => ?_⟩
    · change Ent (E.S.L i) m ((1 + vecMulVec _ _ : Matrix _ _ (E.S.L i)) r₁ r₂ * (d : E.S.L i))
      have zd : Ent (E.S.L i) m d := by simpa using ent_int (E.S.L i) (m := m) d (by simpa using dm)
      rw [update_extend_top_eq_self, Matrix.add_apply, vecMulVec_apply, Matrix.one_apply, Pi.single_apply]
      split_ifs with e₁ e₂ e₂
      · rw [← e₁, e₂, extend_top_extraIndex_eq_zero]; simpa using zd
      · simpa using zd
      · by_cases hx : ∃ x, Cr.top x = r₂
        · obtain ⟨x, rfl⟩ := hx
          rw [Cr.top.injective.extend_apply, zero_add, one_mul, ← map_natCast (E.dat i).κ, ← map_mul]
          exact ⟨map_isIntegral_int _ (hd x).1, fun σ => (hd x).2 (σ.comp (E.dat i).κ)⟩
        · rw [Function.extend_apply' _ _ _ hx]; simpa using z0 i
      · simpa using z0 i
    · have Ls := hS Lk O.et
      have p := Ls.pol.2.2.1 (Cr.sp 1) (Function.extend Cr.top (fun x => (u x : ℂ)) 0)
      rw [Big.Eye.red, th_red hT Ls _ _ _ p fun i q => Aff.ext ?_ (by ext; exact map_zero (O.V.σ i q))]
      · exact sub_swap Ls p (Ls.pol.2.1 _) (Ls.pol.2.1 _) (Ls.pol.2.2.1 _ _) ((one_mul O.k).trans (mul_one _).symm)
          (funext fun i => Units.ext (row_comm O _)) _
      · ext r₁ r₂
        change O.V.σ i q ((1 + vecMulVec _ _ : Matrix _ _ _) r₁ r₂) = (1 + vecMulVec _ _ : Matrix _ _ _) r₁ r₂
        have : O.V.σ i q (Function.extend Cr.top (fun x => (E.dat i).κ (u x)) 0 r₂) =
            Function.extend Cr.top (fun x => (u x : ℂ)) 0 r₂ := by
          by_cases hx : ∃ x, Cr.top x = r₂
          · obtain ⟨x, rfl⟩ := hx
            rw [Cr.top.injective.extend_apply, Cr.top.injective.extend_apply, O.σ_eq, (E.dat i).ι_κ]
            exact (O.γ i q).commutes (u x)
          · rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]; exact map_zero _
        rw [update_extend_top_eq_self, update_extend_top_eq_self]
        simp only [Matrix.add_apply, vecMulVec_apply, map_add, map_mul, this, Matrix.one_apply, Pi.single_apply,
          apply_ite (O.V.σ i q), map_one, map_zero]

end HeightLimitLattices
