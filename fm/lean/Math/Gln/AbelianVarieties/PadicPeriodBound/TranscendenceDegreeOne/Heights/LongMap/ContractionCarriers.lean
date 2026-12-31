import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.GradedReading
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.LegendreRelation

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {g δ J x x' : ℕ} [NeZero J] {S C : Type} [CommRing S] {t : Mx g S} {u : S} {B B' : Mx g ℤ}
theorem exists_equiv_option_isSome_iff (δ : ℕ) : ∃ e : Fin (2 * δ + 1) ≃ Option (Fin δ × Bool), ∀ s, (e s).isSome ↔ (s : ℕ) < 2 * δ :=
  ⟨finSuccEquivLast.trans (Equiv.optionCongr (equivOfCardEq (by simp [mul_comm]))), fun s => by
    induction s using Fin.lastCases <;> simp⟩
abbrev zs (δ : ℕ) := (exists_equiv_option_isSome_iff δ).choose
abbrev ContractionIndex (g δ : ℕ) := Fin δ → Fin (g + g) × Fin (g + g)
def contractionCarrierOf (f : ContractionIndex g δ) : ShapedRows g δ (2 * δ) (2 * δ) := ⟨(fun s => (zs δ s).map fun q => cond q.2 (f q.1).1 (f q.1).2, Fin.last _), rfl, fun s => by
  rw [Option.isSome_map]; exact (exists_equiv_option_isSome_iff δ).choose_spec s⟩
theorem contractionIndex_bijective : Bijective (contractionCarrierOf (g := g) (δ := δ)) := by
  refine ⟨fun f f' e => funext fun q => ?_, fun α => ?_⟩
  · have := fun b => congrFun (congrArg (·.1.1) e) ((zs δ).symm (some (q, b)))
    exact Prod.ext (by simpa [contractionCarrierOf] using this true) (by simpa [contractionCarrierOf] using this false)
  · choose F hF using fun q => Option.isSome_iff_exists.1 ((α.2.2 ((zs δ).symm (some q))).2 (((exists_equiv_option_isSome_iff δ).choose_spec _).1 (by simp)))
    refine ⟨fun q => (F (q, true), F (q, false)), shapedRow_ext (funext fun s => ?_)⟩
    obtain ⟨_ | ⟨q, _ | _⟩, rfl⟩ := (zs δ).symm.surjective s
    · have := (α.2.2 ((zs δ).symm none)).not.2 (((exists_equiv_option_isSome_iff δ).choose_spec _).not.1 (by simp))
      exact (by simp [contractionCarrierOf] : _ = none).trans (Option.not_isSome_iff_eq_none.1 this).symm
    all_goals simp [contractionCarrierOf, hF]
def z0 (g δ : ℕ) : ShapedRows g δ 0 δ := ⟨(fun _ => none, ⟨δ, by omega⟩), rfl, by simp⟩
theorem eq_unique_index (α : ShapedRows g δ 0 δ) : α = z0 g δ := shapedRow_ext (funext fun s => by simpa [z0] using α.2.2 s)
def zφ {S : Type} [CommRing S] (B : Mx g S) (f : ContractionIndex g δ) : S := ∏ q, B (f q).1 (f q).2
theorem zφ_sum (B t t' : Mx g S) (f' : ContractionIndex g δ) : ∑ f : ContractionIndex g δ, zφ B f * ∏ q, t (f q).1 (f' q).1 * t' (f q).2 (f' q).2 = zφ (tᵀ * B * t') f' := by
  simp only [zφ, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun q (b : Fin (g + g) × Fin (g + g)) => B b.1 b.2 * (t b.1 (f' q).1 * t' b.2 (f' q).2)]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type_right]
  simp only [mul_apply, Finset.sum_mul, transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem zφ_prim (u : IsUnit B) (b : Fin (g + g)) : ∃ lam : ContractionIndex g δ → ℤ, ∑ f, zφ B f * lam f = 1 :=
  ⟨_, (zφ_sum B 1 B⁻¹ fun _ => (b, b)).trans (by rw [transpose_one, one_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u)]; simp [zφ])⟩
def zw {S : Type} [CommRing S] (J : ℕ) [NeZero J] (B : Mx g S) (x' : ℕ) : LtJ g δ J → S := ∑ f, Pi.single (at' J ((contractionCarrierOf f).1, x')) (zφ B f)
def zn (J : ℕ) [NeZero J] (B : Mx g ℤ) (x x' : ℕ) : RowCopyMatrix g δ J := vecMulVec (Pi.single (at' J ((z0 g δ).1, x)) 1) (zw J B x')
theorem contractionRow_at (B : Mx g S) (f : ContractionIndex g δ) : zw J B x' (at' J ((contractionCarrierOf f).1, x')) = zφ B f := by
  rw [zw, Finset.sum_apply, Finset.sum_eq_single f (fun f' _ n => Pi.single_eq_of_ne (fun e => n (contractionIndex_bijective.1 (Subtype.ext (congrArg Prod.fst e))).symm) _) (by simp), Pi.single_eq_same]
theorem contractionRow_eq_zero_off (B : Mx g S) {r : LtJ g δ J} (h : ∀ f, r ≠ at' J ((contractionCarrierOf f).1, x')) : zw J B x' r = 0 := by
  rw [zw, Finset.sum_apply]; exact Finset.sum_eq_zero fun f _ => Pi.single_eq_of_ne (h f) _
theorem one_add_contraction_mul_tensor (e : u • (tᵀ * B'.map (↑) * t) = B.map (↑)) :
    ((1 + zn J B' x x' : RowCopyMatrix g δ J).map (↑) : Matrix _ _ S) * (tens (C := C) t u).a = (tens (C := C) t u).a * (1 + zn J B x x' : RowCopyMatrix g δ J).map (↑) := by
  have m : ∀ B : Mx g ℤ, ((1 + zn J B x x' : RowCopyMatrix g δ J).map (↑) : Matrix _ _ S) = 1 + vecMulVec (Pi.single (at' J ((z0 g δ).1, x)) 1) (zw J (B.map (↑)) x') := fun B => by
    ext r r'
    simp [zn, zw, zφ, vecMulVec_apply, one_apply, Pi.single_apply, Finset.sum_apply]
  have a : (tens (C := C) t u).a *ᵥ Pi.single (at' J ((z0 g δ).1, x)) 1 = u ^ δ • Pi.single (at' J ((z0 g δ).1, x)) 1 := by
    funext r
    rw [mulVec_single_one, col_apply, Pi.smul_apply]
    by_cases q : r = at' J ((z0 g δ).1, x)
    · rw [q, Pi.single_eq_same, smul_eq_mul]; exact (if_pos ⟨rfl, rfl⟩).trans (congrArg _ Finset.prod_const_one)
    · rw [Pi.single_eq_of_ne q, _root_.smul_zero]
      exact by_contra fun n => q (Prod.ext (congrArg Subtype.val (eq_unique_index ⟨r.1, (tens_ne n).2.2 (z0 g δ).2⟩)) (tens_ne (y := ⟨0, 0, 0⟩) n).1)
  have b : zw J (B'.map (↑)) x' ᵥ* (tens (δ := δ) (C := C) t u).a = u ^ δ • zw J (B.map (↑)) x' := by
    funext r
    rw [zw, sum_vecMul, Finset.sum_apply, Pi.smul_apply]
    simp only [single_vecMul, Pi.smul_apply, smul_eq_mul, row_apply]
    by_cases q : ∃ f, r = at' J ((contractionCarrierOf f).1, x')
    · obtain ⟨f', rfl⟩ := q
      have : ∀ f, (tens (C := C) t u).a (at' J ((contractionCarrierOf f).1, x')) (at' J ((contractionCarrierOf f').1, x')) = u ^ δ * u ^ δ * ∏ q, t (f q).1 (f' q).1 * t (f q).2 (f' q).2 := fun f => by
        refine (if_pos ⟨rfl, rfl⟩).trans ?_
        rw [← (zs δ).symm.prod_comp]
        refine congrArg₂ (· * ·) ((congrArg (u ^ ·) (two_mul δ)).trans (pow_add _ _ _)) ?_
        simp [contractionCarrierOf, at', Fintype.prod_prod_type]
      simp only [this, mul_left_comm _ (u ^ δ * u ^ δ), ← Finset.mul_sum]
      rw [zφ_sum, contractionRow_at, ← e, mul_assoc]
      simp [zφ, Finset.prod_mul_distrib]
    · rw [contractionRow_eq_zero_off _ (not_exists.1 q), mul_zero]
      refine Finset.sum_eq_zero fun f _ => mul_eq_zero_of_right _ (by_contra fun n => q ?_)
      obtain ⟨f', o⟩ := contractionIndex_bijective.2 ⟨r.1, (tens_ne n).2.1 (contractionCarrierOf f).2⟩
      exact ⟨f', Prod.ext (congrArg Subtype.val o).symm (tens_ne (y := ⟨0, 0, 0⟩) n).1.symm⟩
  rw [m, m, add_mul, mul_add, one_mul, mul_one, vecMulVec_mul, mul_vecMulVec, a, b, vecMulVec_smul, smul_vecMulVec]
theorem eq_of_contraction_entry_ne_zero {r r'} (h : (zn J B x x' : RowCopyMatrix g δ J) r r' ≠ 0) : r = at' J ((z0 g δ).1, x) ∧ ∃ f, r' = at' J ((contractionCarrierOf f).1, x') :=
  ⟨by_contra fun n => left_ne_zero_of_mul h (Pi.single_eq_of_ne n _), by_contra fun n => right_ne_zero_of_mul h (contractionRow_eq_zero_off _ (not_exists.1 n))⟩
theorem contraction_row_eq : (zn J B x x' : RowCopyMatrix g δ J) (at' J ((z0 g δ).1, x)) = zw J B x' := funext fun r => by simp [zn, vecMulVec_apply]
theorem exists_bound_contraction_entries (δ) (B : Mx g ℤ) : ∃ C : ℕ, ∀ (J : ℕ) [NeZero J] x x' r r', |(zn J B x x' : RowCopyMatrix g δ J) r r'| ≤ C := ⟨∑ f : ContractionIndex g δ, (zφ B f).natAbs, fun J _ x x' r r' => by
  by_cases h : (zn J B x x' : RowCopyMatrix g δ J) r r' = 0
  · rw [h, abs_zero]; positivity
  obtain ⟨rfl, f, rfl⟩ := eq_of_contraction_entry_ne_zero h
  rw [contraction_row_eq, contractionRow_at]; push_cast
  exact Finset.single_le_sum (f := fun f => |zφ B f|) (fun _ _ => abs_nonneg _) (Finset.mem_univ f)⟩
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory.FiniteVariables
variable {v : Win c.F} {σ τ : Type} [Fintype σ] [Fintype τ] {Γ : ℕ → Type} {Y : Vr Γ} {N M R R' s μ : ℕ → ℕ}
  {ν : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {B : σ → Prop} {h h' : c.IntegralMapPair} {i a x x' : ℕ} {e : BoxSides c.b c.V} {w : c.S.X (P v)}
theorem contraction_sq_eq_zero_and_bounded (B : Mx g ℤ) (o : x ≠ x') : ∀ᶠ j in c.UU, (zn (c.J j) B x x' * zn (c.J j) B x x' : RowCopyMatrix g δ _) = 0 ∧ ∀ r r', |(zn (c.J j) B x x' : RowCopyMatrix g δ _) r r'| < c.LP 1 j := by
  obtain ⟨C, b⟩ := exists_bound_contraction_entries δ B
  filter_upwards [c.J_top.eventually_gt_atTop x, c.J_top.eventually_gt_atTop x', c.Q_top.eventually_gt_atTop C] with j p p' q
  refine ⟨mul_nil fun r y r' u => by_contra fun u' => ?_, fun r r' => (b _ _ _ _ _).trans_lt (Nat.cast_lt.2 (q.trans_le (Nat.le_self_pow (by have := c.lam_ge; omega) _)))⟩
  obtain ⟨f, t⟩ := (eq_of_contraction_entry_ne_zero u).2
  exact o (congrArg Prod.snd ((at_inj p' p).1 ((eq_of_contraction_entry_ne_zero u').1.symm.trans t)))
theorem contraction_carrier_bound (B : Bool → Mx g ℤ) (o : x ≠ x') : IsSmallMatrixFamily (c := c) fun t j => 1 + zn (c.J j) (B t) x x' :=
  sl_of (((eventually_all.2 fun t => contraction_sq_eq_zero_and_bounded (c := c) (B t) o).and (bd_one (c := c))).mono fun j ⟨q, b⟩ t =>
    ⟨.of_mul_eq_one (1 - zn (c.J j) (B t) x x') (by rw [add_mul, mul_sub, mul_sub, (q t).1]; simp), fun r r' => le_trans (by
      have := (q t).2 r r'
      refine (abs_add_le _ _).trans ?_
      rw [one_apply]; split_ifs <;> simp only [abs_one, abs_zero] <;> omega) (b t).1⟩)
theorem one_add_contraction_intertwines (z : Φ.T) (o : BoxSides c.b (Fin n)) (j) : both v ℂ (fun _ j => 1 + zn (c.J j) Φ.E x x') j ⊗ₖ (1 : Matrix ((c.Gx.mul o.ix).ι j) _ ℂ) * rd v z o j =
    rd v z o j * both v ℂ (fun t j => 1 + zn (c.J j) (cond t Φ.E (StandardIntegerMatrix g)) x x') j ⊗ₖ (1 : Matrix ((c.Gx.mul o.ix).ι j) _ ℂ) := by
  have f : ∀ (S C : Type) [CommRing S] (t : Mx g S) (u : S) (B B' : Mx g ℤ), u • (tᵀ * B'.map (↑) * t) = B.map (↑) →
      (Aff.lin ((1 + zn (c.J j) B' x x').map (↑)) : Aff (c.LevelRowIndex j) C S) * tens t u = tens t u * Aff.lin ((1 + zn (c.J j) B x x').map (↑)) := fun S C _ t u B B' e =>
    (map_mul Aff.lin _ _).symm.trans ((congrArg Aff.lin (one_add_contraction_mul_tensor (C := C) e)).trans (map_mul Aff.lin _ _))
  obtain ⟨l₁, -⟩ := MumfordTateTateForms.LU.leg c.std.2.1 z.2 (StandardIntegerMatrix g) (fun _ _ => rfl) ((Matrix.of fun i i' ξ => Φ.per (Φ.sec z ξ) i i').map MumfordTateTateForms.tc) fun _ _ => rfl
  have q : Ωs z = (2 * Real.pi * Complex.I : ℂ) • (Matrix.of fun i i' ξ => Φ.per (Φ.sec z ξ) i i').map MumfordTateTateForms.tc := by ext i i' d; exact MumfordTateTateForms.coeff_taylorSeries_const_mul _ _ d
  have k : ∀ T : Matrix ((FrameProductIndex v).ι j) ((FrameProductIndex v).ι j) ℂ, S₁ (FrameProductIndex v) z o j * T ⊗ₖ (1 : Matrix ((c.Gx.mul o.ix).ι j) _ ℂ) = T ⊗ₖ (1 : Matrix ((c.Gx.mul o.ix).ι j) _ ℂ) * S₁ (FrameProductIndex v) z o j := fun T => by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul, mul_one, mul_one]
  rw [readingMatrix_eq_sheet, mul_assoc, k, ← mul_assoc, ← mul_assoc, ← sheetMatrix_C_eq_kronecker_one (ι := FrameProductIndex v) (κ := FrameProductIndex v) (both v ℂ _), ← sheetMatrix_C_eq_kronecker_one (ι := FrameProductIndex v) (κ := FrameProductIndex v) (both v ℂ _), ← shM_mul, ← shM_mul]
  refine congrArg (· * _) (sheetMatrix_congr fun σ => ?_)
  rw [both_hom, both_hom, Cx.fl, both, both, ← mul_kronecker_mul, ← mul_kronecker_mul, ← affineActionMatrix_mul, ← affineActionMatrix_mul, ← permutationMatrix_conj (θ_unit j _) (f _ _ _ _ Φ.E Φ.E (by
    rw [(c.X j).r_E, smul_smul, ← map_mul, mul_inv_cancel, map_one, _root_.one_smul])), ← f _ _ _ _ Φ.E (StandardIntegerMatrix g) (by
    rw [q, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, l₁]
    exact (algebraMap_smul (PS n ℂ) (2 * Real.pi * Complex.I : ℂ)⁻¹ _).trans (inv_smul_smul₀ Complex.two_pi_I_ne_zero _))]
  rfl
theorem contraction_mem_carriers (hC : 2 * c.h ≤ c.C) (z : CarrierHypotheses v) (L : L0 v e s M) (o : x ≠ x') (m : w ∈ CarrierDomain v e s M) (q : matrixMovePoint v (fun _ j => 1 + zn (c.J j) Φ.E x x') w ∈ K₁ v) :
    matrixMovePoint v (fun _ j => 1 + zn (c.J j) Φ.E x x') w ∈ CarrierDomain v e s M := by
  obtain ⟨-, y, a⟩ := m
  have u := (contraction_carrier_bound (c := c) (fun _ => Φ.E) o).1
  have u' := (contraction_carrier_bound (c := c) (cond · Φ.E (StandardIntegerMatrix g)) o).1
  refine ⟨q, _, (bijOn_family_low_of_unimodular hC z.I L.1 u').2.2.1 a.1, fun α => ?_⟩
  obtain ⟨t, -, V, -⟩ := α.val hC z.I L.1 a.1.1 a.1.1
  have b := α.bt hC z.I L.1 u (c.Gx.mul α.o.ix)
  have r := (α.E.act_red (θ := fun j => both v K (fun _ j => 1 + zn (c.J j) Φ.E x x') j ⊗ₖ (1 : Matrix ((c.Gx.mul α.o.ix).ι j) _ K)) b
    (off_eq (.of_forall fun j => by exact (both_kron _ j).symm))).2 (c.S.cp 1 (ind c.S w))
  have r' : α.E.act _ (α.pl w) = α.pl _ := r.trans (congrArg _ ((operator_on_copy_one (q_both u) _).trans (congrArg _ (z.Mo.to1 _ w u))))
  refine .trans ?_ r'
  rw [← a.2 α, α.see_eq_act_reduction V, α.see_eq_act_reduction ((cst' _ _ y a.1.1.1 (quasiInvertible_both_of_unimodular u')).2 t V)]
  exact α.read hC z.I L.1 L.2.2 b (.of_forall fun j => (one_add_contraction_intertwines _ _ j).trans (congrArg _ (both_kron _ j).symm)) t

end TranscendenceDegreeOne.E.Ca
