import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.StabiliserUpperBound

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms MumfordTateTateForms.Q Setup PeriodBoundGradedLattices.Arena HeightLimitLattices.Ca Tower.Sight
namespace Ca
variable {K : IntermediateField ℚ ℂ} {nn : ℕ} {Δ : Cusped K nn} {J : Type} [Fintype J] {j : J → ℕ} {Cr : Carrier nn j} {s : ℕ}
variable {A : Arith} {E : Big A Δ Cr s}
theorem a_col (O : E.Eye) {r} (h : Cr.lv r = 0) (h' : r ≠ Cr.sp 0) (r') : O.a.1 r' r = (1 : Matrix _ _ ℂ) r' r := by
  rw [O.a_eq, hat, mul_diagonal, Function.update_of_ne h', Cr.θ_zero _ _ _ _ (.inr h)]
  simp
theorem a_row (O : E.Eye) {r} (h : Cr.lv r = 0) (h' : r ≠ Cr.sp 0) (r') : O.a.1 r r' = (1 : Matrix _ _ ℂ) r r' := by
  rw [O.a_eq, hat, mul_diagonal, Cr.θ_zero _ _ _ _ (.inl h), Matrix.one_apply]
  split_ifs with e'
  · subst e'; rw [Function.update_of_ne h']; simp
  · simp
theorem row_comm (O : E.Eye) (w : Idx nn j → ℂ) {C : Type} :
    (addRow (C := C) (Cr.sp 1) (Function.extend Cr.top w 0)).1 * Aff.lin O.a.1 =
      Aff.lin O.a.1 * (addRow (Cr.sp 1) (Function.extend Cr.top (tensorPowerAction j Δ.Ωᵀ w) 0)).1 := by
  have h₁ : O.a.1 *ᵥ Pi.single (Cr.sp 1) 1 = Pi.single (Cr.sp 1) 1 := by
    ext r
    rw [mulVec_single_one, Matrix.col_apply, a_col O (Cr.level_sp_eq_zero 1) (spare_row_ne (by decide)), Matrix.one_apply, Pi.single_apply]
  have h₂ : Function.extend Cr.top w 0 ᵥ* O.a.1 = Function.extend Cr.top (tensorPowerAction j Δ.Ωᵀ w) 0 := by
    rw [O.a_eq, hat, ← vecMul_vecMul, Cr.θ_top]
    ext r
    rw [vecMul_diagonal]
    by_cases h : r = Cr.sp 0
    · rw [h, extend_top_apply_spare_row, zero_mul]
    · rw [Function.update_of_ne h]; simp
  refine Aff.ext ?_ (by simp [addRow, Aff.nil, Aff.lin])
  change (1 + vecMulVec _ _) * O.a.1 = O.a.1 * (1 + vecMulVec _ _)
  rw [update_extend_top_eq_self, update_extend_top_eq_self, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul, mul_vecMulVec, h₁, h₂, Matrix.one_mul, Matrix.mul_one]
end Ca

open Ca in
theorem opsQ (hS : LongChainAuxStatement) : LatticeOperatorsStatement := by
  intro K _ nn Δ J _ j Cr s A E u
  classical
  · obtain ⟨d, m, d0, dm, hd⟩ := exists_den u
    have m0 : 0 ≤ m := (Nat.cast_nonneg d).trans dm
    have z0 : ∀ i, Ent (E.Ar.X.L i) m 0 := fun i => by simpa using ent_int (E.Ar.X.L i) (m := m) 0 (by simpa using m0)
    refine ⟨_, Ca.th_keeps 1 (fun i => addRow (Cr.sp 1) (Function.extend Cr.top (fun x => (E.Sp i).κ (u x)) 0))
      d d0 dm (fun i r₁ r₂ => ?_) (fun i _ _ => z0 i), fun O Lk x => ?_⟩
    · change Ent (E.Ar.X.L i) m ((1 + vecMulVec _ _ : Matrix _ _ (E.Ar.X.L i)) r₁ r₂ * (d : E.Ar.X.L i))
      have zd : Ent (E.Ar.X.L i) m d := by simpa using ent_int (E.Ar.X.L i) (m := m) d (by simpa using dm)
      rw [Ca.update_extend_top_eq_self, Matrix.add_apply, vecMulVec_apply, Matrix.one_apply, Pi.single_apply]
      split_ifs with e₁ e₂ e₂
      · rw [← e₁, e₂, Ca.extend_top_apply_spare_row]; simpa using zd
      · simpa using zd
      · by_cases hx : ∃ x, Cr.top x = r₂
        · obtain ⟨x, rfl⟩ := hx
          rw [Cr.top.injective.extend_apply, zero_add, one_mul, ← map_natCast (E.Sp i).κ, ← map_mul]
          exact ⟨map_isIntegral_int _ (hd x).1, fun σ => (hd x).2 (σ.comp (E.Sp i).κ)⟩
        · rw [Function.extend_apply' _ _ _ hx]; simpa using z0 i
      · simpa using z0 i
    · have Ls := hS Lk fun i => (O.et i).1
      have p := Ls.pol.2.2.1 (Cr.sp 1) (Function.extend Cr.top (fun x => (u x : ℂ)) 0)
      rw [Big.Eye.red, Ca.th_red Ls _ _ _ p fun i q => Aff.ext ?_ (by ext; exact map_zero (O.V.σ i q))]
      · exact Ca.sub_swap Ls p (Ls.pol.2.1 _) (Ls.pol.2.1 _) (Ls.pol.2.2.1 _ _) ((one_mul O.k).trans (mul_one _).symm)
          (funext fun i => Units.ext (Ca.row_comm O _)) _
      · ext r₁ r₂
        change O.V.σ i q ((1 + vecMulVec _ _ : Matrix _ _ _) r₁ r₂) = (1 + vecMulVec _ _ : Matrix _ _ _) r₁ r₂
        have : O.V.σ i q (Function.extend Cr.top (fun x => (E.Sp i).κ (u x)) 0 r₂) =
            Function.extend Cr.top (fun x => (u x : ℂ)) 0 r₂ := by
          by_cases hx : ∃ x, Cr.top x = r₂
          · obtain ⟨x, rfl⟩ := hx
            rw [Cr.top.injective.extend_apply, Cr.top.injective.extend_apply, O.σ_eq, (E.Sp i).ι_κ]
            exact (O.γ i q).commutes (u x)
          · rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]; exact map_zero _
        rw [Ca.update_extend_top_eq_self, Ca.update_extend_top_eq_self]
        simp only [Matrix.add_apply, vecMulVec_apply, map_add, map_mul, this, Matrix.one_apply, Pi.single_apply,
          apply_ite (O.V.σ i q), map_one, map_zero]

end PeriodBoundGradedLattices
