import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.IntegralShears
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.PeriodGrowth

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {ν : ExponentialSizeIndexSets c.b} {j : ℕ} {R R' : Type} [CommRing R] [CommRing R']
open MumfordTateTateForms.LU (JGr)
abbrev aΩ (c : Cx A Φ K l k δ Ax) (z : Φ.T) (j : ℕ) : LevelMatrix₂ c j (PS n ℂ) := (tens (C := c.Co j) (Ωs z) (.C (2 * Real.pi * Complex.I)⁻¹)).a
variable (v) in
structure Ext : Prop where
  tw : ∀ {o m et}, Cx.Ord o m → Le' (c := c) 3 (m ·) et → Le' (c := c) 1 (c.wt (Rc.pw v 1) ·) et → Bud c.b et → ∀ h {B : ℝ}, 1 ≤ B → ∀ {t t' : ∀ j, LevelMatrix₂ c j (PS n ℂ)},
    (∀ᶠ j in c.UU, t j * t' j = 1 ∧ ∀ W r r', JGr B W (t j r r') ∧ JGr B W (t' j r r')) → IsInvertibleWithSmallEntries et (ρ v o h t)
  Ω : ∀ z, ∃ B, 1 ≤ B ∧ ∀ j, ∃ a', aΩ c z j * a' = 1 ∧ ∀ W r r', JGr B W (aΩ c z j r r') ∧ JGr B W (a' r r')
  θ : ∀ j σ, IsUnit (Cx.θ (c := c) j σ)
  lo : ∀ e s h y, Thin v e s → IntegralMapPairCondition h → y ∈ Lo s e → Tm v e h y ∈ Lo s e
section
variable {ι κ : ExponentialSizeIndexSets c.b} {et r : ℕ → ℝ} (E : ScalePairCondition (c := c) et r) {t t' : ComplexMatrixFamily κ ι}
theorem off_eq (h : ∀ᶠ j in c.UU, t j = t' j) : Off et r t t' := .of_up (h.mono fun j a => (MumfordTateTateForms.N.Rel.of_rank _ _ _).mono (by simp [a]) le_rfl)
theorem addCommGroup₂ (a : Tame et t) (h : ∀ᶠ j in c.UU, t j = t' j) : E.act t = E.act t' := (E.act_off _ _ a (off_eq h)).2.symm
theorem act_act_eq_of_mul_eq {a b a' b' : ComplexMatrixFamily ι ι} (p : Tame et a) (q : Tame et b) (p' : Tame et a') (q' : Tame et b') (h : ∀ᶠ j in c.UU, a j * b j = a' j * b' j) (y) :
    E.act a (E.act b y) = E.act a' (E.act b' y) := by rw [← (E.act_mul _ _ p q).2, addCommGroup₂ E (p.mul q) h, (E.act_mul _ _ p' q').2]
end
variable {o : BoxSides c.b (Fin n)} {h h' : ∀ j, c.Gx.ι j → LevelMatrix₂ c j (c.Zn j)} {t t' : ∀ j, LevelMatrix₂ c j (PS n ℂ)} {X Y : ∀ j, Set (c.LevelRowIndex j)} {z : Φ.T}
theorem ρ_mul (J : c.Jets) (u : ∀ σ, IsUnit (h j σ)) (u' : ∀ σ, IsUnit (h' j σ)) : ρ v o (h * h') (t * t') j = ρ v o h' t' j * ρ v o h t j := by
  rw [ρ, ρ, ρ, ← J.shM_mul]; ext y x; unfold shM; beta_reduce; rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, representation_mul_rev (u _) (u' _)]
theorem ρ_int (h : c.IntegralMapPair) : ρ v o (fun j _ => (h true j).map (↑)) (fun j => (h false j).map (↑)) j = both v ℂ h j ⊗ₖ 1 := by
  ext y x
  have e : (h false j).map (Int.cast : ℤ → PS n ℂ) = ((h false j).map (Int.cast : ℤ → ℂ)).map MvPowerSeries.C := by ext1; simp
  have : pq v ((h true j).map (↑)) ((h false j).map (Int.cast : ℤ → PS n ℂ)) y.1 x.1 = .C (both v ℂ h j y.1 x.1) := by
    rw [pq, e, ← map_linear_action, ← permutationMatrix_map (R := ℂ) MvPowerSeries.C]; exact (map_mul (MvPowerSeries.C : ℂ →+* PS n ℂ) _ _).symm
  rw [ρ, shM, this, show jm _ _ = _ from jetHom_C _ _, kroneckerMap_apply, Matrix.smul_apply, one_apply, one_apply]
  simp only [Prod.ext_iff, ite_and, smul_eq_mul]
  split_ifs <;> simp
variable {et r : ℕ → ℝ} (E : ScalePairCondition (c := c) et r)
theorem fixed_copy_of_fixed_by_shears {y} (f : Fxd (ν := c.Gx.mul o.ix) X Y (c.S.cp 1 y)) : (Tame et (ρ v o h t) → (∀ᶠ j in c.UU, (∀ σ, Pat (X j) (Y j) (h j σ)) ∧ Pat (X j) (Y j) (t j)) →
    E.act (ρ v o h t) (E.red (c.S.cp 1 y)) = E.red (c.S.cp 1 y)) ∧ (Tame et (S₁ (FrameProductIndex v) z o) → E.act (S₁ (FrameProductIndex v) z o) (E.red (c.S.cp 1 y)) = E.red (c.S.cp 1 y)) :=
  ⟨fun a p => fix_span E f (shearSpanCondition_copies y) a (p.mono fun j p => Submodule.span_mono (by
      rintro _ ⟨h, t, σ, F, p, q, rfl⟩; exact ⟨h, t, _, p, q, fun _ => False.elim, rfl⟩) (ρ_span o p.1 p.2)),
    fun a => fix_span E f (shearSpanCondition_copies y) a (.of_forall fun j => Submodule.subset_span ⟨1, 1, _, .one, .one, fun _ => False.elim, by
      rw [pq_one, Matrix.map_one _ (map_zero _) (map_one _)]⟩)⟩
theorem sh_comm' {w} (D : JD c z w) : ∃ B, B * Cx.Sh (j := j) z o 1 = 1 ∧ ∀ σ F f,
    Commute (B * single σ σ (1 : ℂ) ⊗ₖ jH (o.e j) F * Cx.Sh z o 1) (((D.mo o).ψ j f).map ιc) := by
  let χ := blockMatrixHom (jH (S := ℂ) (o.e j)) (c.Gx.ι j)
  have e : Cx.Sh (j := j) z o 1 = χ (c.SheetFrameMatrix z j) := by ext y x; rw [Cx.Sh, one_mul]; rfl
  obtain ⟨B, b⟩ := D.unit j
  refine ⟨χ B⁻¹.1, by rw [e, ← map_mul, ← b, B.inv_mul, map_one], fun σ F f => ?_⟩
  have p : single σ σ (1 : ℂ) ⊗ₖ jH (o.e j) F = χ (diagonal (Pi.single σ F)) := by
    ext y x; change _ = jH _ (diagonal _ y.1 x.1) y.2 x.2
    rw [diagonal_single, kroneckerMap_apply, single_apply, single_apply]; split_ifs <;> simp
  have q : ((D.mo o).ψ j f).map ιc = χ (B⁻¹.1 * diagonal (D.T j · f) * B) := by
    rw [mul_assoc, b, ← D.sheet, ← mul_assoc, ← b, B.inv_mul, one_mul]
    ext y x; change ιc (jm _ _ _ _) = jm _ _ _ _
    rw [jm, jm, map_apply, ← MvPowerSeries.coeff_map, map_mul, MvPowerSeries.map_monomial, map_one]
  rw [e, p, q, ← map_mul, ← map_mul, ← b]
  refine Commute.map ?_ χ
  simp only [Commute, SemiconjBy, mul_assoc, B.mul_inv_cancel_left]
  rw [← mul_assoc (diagonal _), ← mul_assoc (diagonal _), (commute_diagonal _ _).eq]
theorem fix_val (J : c.Jets) (m : z ∈ c.Z) {w Ψ e} {y : CarrierSpace v e} {x} (i : IsJet z o w Ψ) (V : c.bk.Val Ψ y x) (f : Fxd X Y x) (s : IsInvertibleWithSmallEntries et (S₁ (FrameProductIndex v) z o)) (a : Tame et (ρ v o h t))
    (p : ∀ j, (∀ σ, Pat (X j) (Y j) (h j σ)) ∧ Pat (X j) (Y j) (t j)) : E.act (ρ v o h t) (E.act (S₁ (FrameProductIndex v) z o) (E.red x)) = E.act (S₁ (FrameProductIndex v) z o) (E.red x) := by
  obtain ⟨D⟩ := J.ex z m w
  have T := (s.2.1.mul a).mul s.1
  rw [act_act_eq_of_mul_eq E a s.1 s.1 T (s.2.2.mono fun j u => by rw [← mul_assoc, ← mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), one_mul]),
    fix_span E f (cm_val V) T (((J.jet D o).2 Ψ i).mono fun j e => ?_)]
  obtain ⟨B, b, q⟩ := sh_comm' (j := j) (o := o) D
  rw [inv_eq_left_inv (B := (1 : Matrix ((FrameProductIndex v).ι j) _ ℂ) ⊗ₖ B) (by rw [← mul_kronecker_mul, b, one_mul, one_kronecker_one])]
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (LinearMap.mulLeftRight ℂ ((1 : Matrix ((FrameProductIndex v).ι j) _ ℂ) ⊗ₖ B, (1 : Matrix ((FrameProductIndex v).ι j) _ ℂ) ⊗ₖ Cx.Sh z o 1)) (ρ_span o (p j).1 (p j).2))
  rintro _ ⟨_, ⟨h, t, σ, F, p, p', rfl⟩, rfl⟩
  refine ⟨h, t, _, p, p', ?_, by
    rw [LinearMap.mulLeftRight_apply, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]⟩
  rintro _ ⟨f, rfl⟩; rw [e]; exact q σ F f
theorem gr_one {B : ℝ} (p : 1 ≤ B) (W r r') : JGr B W ((1 : LevelMatrix₂ c j (PS n ℂ)) r r') := fun β _ => by
  refine le_trans ?_ (one_le_pow₀ p)
  rw [one_apply]; split_ifs; · rw [MvPowerSeries.coeff_one]; split_ifs <;> simp
  simp
theorem gr_neg {B : ℝ} {W} {b : LevelMatrix₂ c j (PS n ℂ)} {r r'} (h : JGr B W (b r r')) : JGr B W ((-b) r r') := fun β d => by simpa using h β d
theorem gr_sh {B : ℝ} (p : 1 ≤ B) {L} (u : RelationUniquenessCondition L) {W} {b : LevelMatrix₂ c j (PS n ℂ)} (h : ∀ r r', JGr B W (b r r')) (r r') : JGr (2 * B) W ((1 + b * er c j (PS n ℂ) L) r r') := fun β d => by
  have a := gr_one p W r r' β d
  have : ‖MvPowerSeries.coeff β ((b * er c j (PS n ℂ) L) r r')‖ ≤ B ^ (β.degree + 1) := by
    by_cases m : ∃ s : Fin (c.J j), L s r'.2
    · rw [mul_relationMatrix_apply u r m.choose_spec]; exact h _ _ β d
    · rw [mul_er₀ r m]; simpa using (norm_nonneg _).trans a
  rw [Matrix.add_apply, map_add, mul_pow]
  exact (norm_add_le _ _).trans ((add_le_add a this).trans ((two_mul _).symm.trans_le
    (mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two β.degree.succ_ne_zero) ((norm_nonneg _).trans a))))

end TranscendenceDegreeOne.E.Ca
