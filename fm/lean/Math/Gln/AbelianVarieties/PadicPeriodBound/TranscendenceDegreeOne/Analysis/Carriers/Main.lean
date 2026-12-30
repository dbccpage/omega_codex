import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.NestingStep

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory.FiniteVariables
variable {v : Win c.F} {σ σ' σ₁ σ₂ τ : Type} [Fintype σ] [Fintype σ'] [Fintype σ₁] [Fintype σ₂] [Fintype τ] {Γ Δ : ℕ → Type} {Y : Vr Γ} {Y' : Vr Δ} {N N' m M R R' D s μ : ℕ → ℕ}
  {ν ν' : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {B : σ → Prop} {h h' : c.IntegralMapPair} {p : σ → LetterRow g δ × ℕ} {X X' : Set ℕ} {f f' : ℕ → ℕ} {b i a x x' : ℕ} {y y' : Lt}
variable {e e' e₀ : BoxSides c.b c.V} {s' s₀ M' : ℕ → ℕ} {w w' : c.S.X (P v)} {q : SignedMove}
attribute [local instance] Und.met Und.had Und.cone
theorem ns (z : CarrierHypotheses v) (L' : LevelScaleCondition v (2 * δ) e' s' M' R' R') (i : ℕ) (hi : i ≤ 2 * δ) : NestingStageCondition v e' s' M' R' i := by
  induction i with
  | zero => exact nestingStageCondition_zero z L'
  | succ i ih =>
    intro e s M R L o μ μ' x x' B k k' q n
    obtain ⟨e₀, s₀, D, m, L₀, t⟩ := L.step z
    exact nesting_step_succ z L' hi L₀ t L o k k' q n freshCopy_injective freshCopy_bounds B (ih (by omega)) (by omega)
attribute [local irreducible] km cr lf matrixMovePoint Cx.o₂ sh
theorem nest (z : CarrierHypotheses v) : Nest v := by
  rintro e s M R e' s' M' R' _ μ μ' L L' o i hi rfl k k' q x x' y₀ y y' n a u a'
  have L : LevelScaleCondition v i e s M R R' := LevelScaleCondition.mono L (by omega)
  have L' : LevelScaleCondition v (2 * δ) e' s' M' R' R' := LevelScaleCondition.mono L' (by omega)
  rw [kap_eq z.H z.I] at a a'
  have m : _ ∈ CarrierDomain v e s M := ⟨rowCarrier_mem_hull z p1_inj, _, a⟩
  have m' : _ ∈ CarrierDomain v e' s' M' := ⟨rowCarrier_mem_hull z p1_inj, _, a'⟩
  obtain rfl := carrier_unique z L.l0 a (isCarrier_carrier m)
  obtain rfl := carrier_unique z L'.l0 a' (isCarrier_carrier m')
  obtain rfl := (up_iff_eq_lift z L.1 L'.1 o a.1.1 _).1 u
  have A := ns z L' i hi e s M R L o μ μ' x x' True k k' q n
  have J := c.J_top.eventually_gt_atTop (x + x')
  have t : IsSmallMatrixFamily (c := c) fun _ _ => 1 + arr ⟨i, i, x'⟩ ⟨i, i, x⟩ fun r' r => if r' = r then 1 else 0 := sl_nil ((J.and (boundedMultiplier_one (c := c))).mono fun j q t =>
    ⟨arrowMatrix_mul_arrowMatrix_eq_zero (by omega : x' < _) (by omega : x < _) n, fun r r' => lt_of_le_of_lt (by rw [arr]; split_ifs <;> simp) (q.2 t)⟩)
  have ce : Cen (c := c) _ := ⟨t.1, .of_forall fun _ _ _ _ _ _ => cen_add⟩
  have r := rl1 z L.l0 L'.1 o
  refine ⟨A.perp, (A.congr (transport_isometry t.1) ((r.km z p1_inj m ce t).2.symm.trans (.trans (congrArg (fun w => lf e' (cr e s M w)) (carrier_congr_of_rows_eq z.H z.I t (sh_sl boundedMultiplier_one (const_notMem_singleton_of_ne n)) (inj p1_inj) (J.mono fun j l _ α => ?_)))
    (r.km z p1_inj m (sh_cen boundedMultiplier_one (const_notMem_singleton_of_ne n)) (sh_sl boundedMultiplier_one (const_notMem_singleton_of_ne n))).2)) (((rl0 z L'.l0).km z p1_inj m' ce t).2.symm.trans
      (congrArg (cr e' s' M') (carrier_congr_of_rows_eq z.H z.I t sl_one (inj p1_inj) (J.mono fun j l _ α => ?_))))).sum⟩
  · rw [sh_row (by omega : x < _) (by omega : x' < _), if_pos (Set.mem_singleton _), one_add_row, arrowMatrix_row_eq_single α α (m := 1) fun β => by simp [Subtype.ext_iff, eq_comm]]; rfl
  · rw [one_add_row, arrow_row_eq_zero_of_ne (by omega : x' < _) (by omega : x < _) n.symm, add_zero, ← one_row]; rfl
theorem carrierProperty_holds (T : BasicLawsStatement) (U : MovesAndCarriersStatement) (G : PartsDef34) (Mo : CarrierOrthogonalityProperty) (O : CarrierOrthogonality) : CarrierStatement := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [T k A dg 𝒮 𝒮₁, U k A dg 𝒮 𝒮₁, G k A dg 𝒮 𝒮₁, Mo k A dg 𝒮 𝒮₁, O k A dg 𝒮 𝒮₁] with C T U G Mo O K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ v I
  have z : CarrierHypotheses v := ⟨G _ _ _ c.toRc e₁ e₂ e₃ e₄, I, Mo _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v I, O _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v I,
    T _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v I, U _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v I⟩
  exact ⟨down z, chainToWeightZero_upward z, nest z⟩

end TranscendenceDegreeOne.E.Ca
