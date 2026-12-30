import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseOverField
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.FrameAtMostPrimes
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.InducedPointsReductions
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsAndExchanges

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Sy
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S (one)
open MumfordTateTateForms.LG TranscendenceDegreeOne.E.Cx Rc Lf
open JetTheory (NameSampleSpace Ren nm)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {F M β ν R : Type} [Fintype F] [Fintype M] [Fintype β] [Fintype ν] [DecidableEq F] [DecidableEq M] [DecidableEq β] [DecidableEq ν] [CommRing R]
abbrev bg (M β ν : Type) [DecidableEq M] [DecidableEq β] [DecidableEq ν] (T : Matrix F F R) := ((T ⊗ₖ (1 : Matrix M M R)) ⊗ₖ (1 : Matrix β β R)) ⊗ₖ (1 : Matrix ν ν R)
def SignSplittingMatrixCondition (θ : Matrix (((F × M) × β) × ν) (((F × M) × β) × ν) R) : Prop := ∃ θ₀ : Matrix (M × β × ν) (M × β × ν) R,
  ∀ y x, θ y x = if y.1.1.1 = x.1.1.1 then θ₀ (y.1.1.2, y.1.2, y.2) (x.1.1.2, x.1.2, x.2) else 0
theorem SignSplittingMatrixCondition.comm {θ} (h : SignSplittingMatrixCondition (F := F) (M := M) (β := β) (ν := ν) θ) (T : Matrix F F R) : bg M β ν T * θ = θ * bg M β ν T := by
  obtain ⟨θ₀, h⟩ := h
  let e : ((F × M) × β) × ν ≃ F × M × β × ν := ⟨fun y => (y.1.1.1, y.1.1.2, y.1.2, y.2), fun y => (((y.1, y.2.1), y.2.2.1), y.2.2.2), fun _ => rfl, fun _ => rfl⟩
  have a : θ = ((1 : Matrix F F R) ⊗ₖ θ₀).submatrix e e := by ext y x; simp [h, e, one_apply]
  have b : bg M β ν T = (T ⊗ₖ (1 : Matrix (M × β × ν) _ R)).submatrix e e := by
    ext y x; rw [← one_kronecker_one, ← one_kronecker_one]; simp only [e, submatrix_apply, kroneckerMap_apply, Equiv.coe_fn_mk, mul_assoc]
  rw [a, b, submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
theorem enlargedMatrix_map_intCast (T : Matrix F F ℤ) : bg M β ν (T.map ((↑) : ℤ → R)) = (bg M β ν T).map (↑) := by
  ext y x; simp [one_apply, apply_ite (Int.cast : ℤ → R)]
theorem enlargedMatrix_diagonal (s : F → R) : bg M β ν (diagonal s) = diagonal fun y => s y.1.1.1 := by
  simp only [bg, ← diagonal_one, diagonal_kronecker_diagonal, mul_one]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {M : ExponentialSizeIndexSets c.b} {e : BoxSides c.b c.V} {v : Win c.F} {T : Mat (fun _ => ℤ) c.Fx c.Fx} {r : ℕ → Ren}
section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily}
variable (S M e T r) in
def sy (y : S.X (c.SideAuxiliaryType M e)) : S.X (c.SideAuxiliaryType M e) := o₂ S e (k1 (fun j => (T j).map (↑)) M) (S.ren r y)
def IntegralMatrixCondition (T : Mat (fun _ => ℤ) c.Fx c.Fx) : Prop := ∀ j, IsUnit (T j) ∧ ∀ x y, |T j x y| ≤ 1
theorem copy_eq_copy_one_of_rename_fixed {ι ν : ExponentialSizeIndexSets c.b} {ρ : Rg CoverAuxTypeFamily ν} {y : S.X ι} (h : ∀ q : ∀ j, ν.ι j, S.ren (fun j => ρ j (q j)) y = y) : S.cp ρ y = S.cp 1 y :=
  have P := piecesStatement_holds _ _ _ S
  dist_le_zero.1 ((P.le _ _ _ _ 0 (P.cp ρ y) (P.cp 1 y)).1 (.of_forall fun q => dist_le_zero.2 ((h q).trans ((lw S).rename_one₂ _ (.of_forall fun _ => rfl) y).symm)))
theorem symmetry_one_eq_rename (y) : sy M e 1 r S y = S.ren r y := by
  simp only [sy, o₂, o₁, k1, Pi.one_apply, Matrix.map_one _ Int.cast_zero Int.cast_one, one_kronecker_one, (lw S).op_one]
theorem sign_symmetry_splitting {y} (s : ∀ j, c.Fx.ι j → ℤ) (q : S.AsymptoticMatrixCondition (k1 (k1 (k1 (ι := c.Fx) (κ := c.Fx) (fun j => (diagonal (s j)).map (↑)) M) c.β) e.ix)) (h : Spl S e y) :
    sy M e (fun j => diagonal (s j)) 1 S y = y :=
  (mapsIntoStatement_holds _ _ _ S).eq _ _ _ 1 _ (((mapsIntoStatement_holds _ _ _ S).split _ _).1 h) (.of_forall fun j => ⟨rfl, fun i => if h : i < _ then (s j ((equivFin _).symm ⟨i, h⟩) : R j) else 0, by
    dsimp only [k1]; rw [diagonal_map Int.cast_zero]; refine .trans (congrArg _ (funext fun x => ?_)) (enlargedMatrix_diagonal _).symm; simp⟩) q le_rfl
variable (u : IntegralMatrixCondition T)
include u
theorem IntegralMatrixCondition.q : S.AsymptoticMatrixCondition (ι := c.Fx) (κ := c.Fx) fun j => (T j).map (↑) := (lw S).quasiIso_of_unit _ (fun j => ((u j).1.unit⁻¹).1.map (↑)) (.of_forall fun j => by
  have m := fun a b : Matrix (c.Fx.ι j) (c.Fx.ι j) ℤ => Matrix.map_mul (L := a) (M := b) (f := Int.castRingHom (R j))
  simp only [Int.coe_castRingHom] at m
  simp only [← m, IsUnit.mul_val_inv, IsUnit.val_inv_mul, Matrix.map_one _ Int.cast_zero Int.cast_one, and_self])
theorem IntegralMatrixCondition.b : S.AsymptoticMatrixCondition (k1 (k1 (k1 (ι := c.Fx) (κ := c.Fx) (fun j => (T j).map (↑)) M) c.β) e.ix) := qi1 (qi1 (qi1 u.q _) _) _
theorem IntegralMatrixCondition.iso : Iso (sy M e T r S) := ((lw S).op_iso _ u.b).1.comp ((lw S).rename_iso r)
theorem IntegralMatrixCondition.op {θ : Mat R (c.SideAuxiliaryType M e) (c.SideAuxiliaryType M e)} (d : ∀ j, SignSplittingMatrixCondition (θ j)) (y) : sy M e T r S (S.op θ y) = S.op θ (sy M e T r S y) := by
  by_cases q : S.AsymptoticMatrixCondition θ
  · rw [sy, (lw S).rename_operator_comm _ _ q]; exact op_sq u.b q q u.b (.of_eq (.of_forall fun j => (d j).comm _)) _
  · simp only [UltrafilterModuleSystem.op, dif_neg q]; exact u.iso.zero
theorem IntegralMatrixCondition.gt {ρ p} {t : Mat c.cov.S M M} {t' : Mat c.cov.S (c.Fx.mul M) (c.Fx.mul M)} (E : ∀ j, t' j = (1 : Matrix _ _ (c.cov.S j)) ⊗ₖ t j) (h : ∃ θ, RepresentsInCoordinates S ρ e p t' θ) (y) :
    sy M e T r S (gt S ρ e p t' y) = gt S ρ e p t' (sy M e T r S y) := by
  obtain ⟨θ, h⟩ := h
  have d : ∀ j (η : Matrix ((c.Fx.ι j × M.ι j) × c.β.ι j) ((c.Fx.ι j × M.ι j) × c.β.ι j) _) (G : M.ι j → M.ι j → c.β.ι j → c.cov.S j),
      (∀ a i x, (if a.1 = i.1 then G a.2 i.2 x else 0) = ∑ x', c.yo j (η (a, x') (i, x)) * c.cov.fr j x') → SignSplittingMatrixCondition (truncatedMulMatrix (e.e j) (e.e j) (η.map (MvPolynomial.map (ρ j)))) := fun j η G z => by
    let o : c.Fx.ι j := (c.eF j).symm 1
    refine ⟨fun y x => truncatedMulMatrix (e.e j) (e.e j) (η.map (MvPolynomial.map (ρ j))) (((o, y.1), y.2.1), y.2.2) (((o, x.1), x.2.1), x.2.2), fun y x => ?_⟩
    have : η y.1 x.1 = if y.1.1.1 = x.1.1.1 then η ((o, y.1.1.2), y.1.2) ((o, x.1.1.2), x.1.2) else 0 :=
      co_eq c (p := fun x' => η (y.1.1, x') x.1) (p' := fun x' => if y.1.1.1 = x.1.1.1 then η ((o, y.1.1.2), x') ((o, x.1.1.2), x.1.2) else 0) (by
        refine (z y.1.1 x.1.1 x.1.2).symm.trans ?_
        split_ifs
        · simpa only [if_true] using z (o, y.1.1.2) (o, x.1.1.2) x.1.2
        · simp [yo]) y.1.2
    simp only [truncatedMulMatrix, map_apply, this]; split_ifs <;> simp
  rw [gt_spec h, sy, sy, ← gate_rename h.2.2.1 h.2.2.2.1]
  refine ((leftQuotient_operator h.2.2.1 h.2.2.2.1 h.2.2.1 h.2.2.2.1 (.of_eq (h.2.2.2.2.mono fun j ⟨f, z⟩ => SignSplittingMatrixCondition.comm ?_ _)) (.of_eq (h.2.2.2.2.mono fun j ⟨f, z⟩ => SignSplittingMatrixCondition.comm ?_ _)) u.b).2 _).symm
  · refine d j _ (fun m m' x => (if m = m' then f else 0) * c.cov.fr j x) fun a i x => .trans ?_ ((z a x).1 i)
    simp [Prod.ext_iff, ite_and]
  · refine d j _ (fun m m' x => f * t j m m' * c.cov.fr j x ^ p j) fun a i x => .trans ?_ ((z a x).2 i)
    simp [E, one_apply]
theorem IntegralMatrixCondition.ex (y) : Cx.ex S e M (sy (one c.b) e T r S y) = sy M e T r S (Cx.ex S e M y) := by
  have E := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (S := S) (ι := (c.SideAuxiliaryType (one c.b) e).mul M) (κ := c.SideAuxiliaryType M e) fun _ => exE _ _ _ _
  refine (congrArg _ (cp1 u.b _).symm).trans ((op_sq u.b E E (qi1 u.b M) (.of_eq (.of_forall fun j => ?_)) _).symm.trans
    (congrArg _ ((congrArg _ (renaming_copy_lift _ _).symm).trans ((lw S).rename_operator_comm _ _ E _).symm)))
  rw [MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, MumfordTateTateForms.N.mul_functionMatrix]; ext y x
  simp only [exE, submatrix_apply, kroneckerMap_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, id, one_apply_eq, mul_one]; ring
theorem IntegralMatrixCondition.wid {y : S.X (M.mul e.ix)} (a : ∀ h : ∀ j, (c.AffineMapsAtLevel j)ˣ, S.ren (fun j => c.π j (h j)) y = y) (b : S.ren r y = y) : sy M e T r S (wid S e y) = wid S e y := by
  have E := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (S := S) (ι := (c.Fx.mul (M.mul e.ix)).mul c.β) (κ := c.SideAuxiliaryType M e) fun _ =>
    ⟨fun x => (((x.1.1, x.1.2.1), x.2), x.1.2.2), fun y => ((y.1.1.1, y.1.1.2, y.2), y.1.2), fun _ => rfl, fun _ => rfl⟩
  have E' := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (S := S) (ι := (M.mul e.ix).mul c.Fx) (κ := c.Fx.mul (M.mul e.ix)) fun _ => Equiv.prodComm _ _
  have q := qi1 (S := S) u.q (M.mul e.ix)
  have i : ind S y = S.op _ (S.cp 1 y) := congrArg _ (copy_eq_copy_one_of_rename_fixed fun q => a _)
  refine (congrArg _ (((lw S).rename_operator_comm _ _ E _).trans (congrArg _ (renaming_copy_lift _ _)))).trans ((op_sq u.b E E (qi1 q c.β) (.of_eq (.of_forall fun j => ?_)) _).trans
    (congrArg _ ((cp1 q _).trans (congrArg _ ?_))))
  · rw [MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, MumfordTateTateForms.N.mul_functionMatrix]; ext y x
    rw [k1, k1, k1, k1, k1, ← one_kronecker_one]
    simp only [submatrix_apply, kroneckerMap_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, id]; ring
  · rw [i]
    refine (congrArg _ (((lw S).rename_operator_comm _ _ E' _).trans (congrArg _ (renaming_copy_lift _ _)))).trans ((op_sq q E' E' ((lw S).quasiIso_kronecker _ _ .one u.q) (.of_eq (.of_forall fun j => ?_)) _).trans
      (congrArg _ (((lw S).copies_operator_compat 1 1 _ _ .one u.q (.of_forall fun _ _ _ _ => rfl) _).trans (by rw [(lw S).op_one, b]))))
    rw [MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, MumfordTateTateForms.N.mul_functionMatrix]; ext y x; exact mul_comm _ _
end
theorem integralMatrixCondition_one : IntegralMatrixCondition (c := c) 1 := fun _ => ⟨isUnit_one, fun x y => by rw [Pi.one_apply, one_apply]; split_ifs <;> simp⟩
theorem permutation_matrix_unimodular (h : ∀ j, c.AffineMapsAtLevel j) : IntegralMatrixCondition fun j => c.pm ℤ (h j) := fun _ => ⟨isUnit_permutationMatrix _, fun x y => by simp only [pm, mx]; split_ifs <;> simp⟩
theorem sign_matrix_unimodular (s : ∀ j, c.Fx.ι j → ℤˣ) : IntegralMatrixCondition fun j => diagonal fun x => (s j x : ℤ) := fun j => ⟨isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => Units.isUnit _), fun x y => by
  simp only [diagonal_apply]; split_ifs; exacts [(Int.isUnit_iff_abs_eq.1 (Units.isUnit _)).le, by simp]⟩
theorem IntegralMatrixCondition.red (u : IntegralMatrixCondition T) (y) : c.red v (sy M e T r c.S y) = sy M e T r (NodeModuleSystem v) (c.red v y) := by
  have q := u.b (S := NodeModuleSystem v) (M := M) (e := e)
  have := c.g.toGlobalLocalConeSystem.red_cast v (ι := c.SideAuxiliaryType M e) (κ := c.SideAuxiliaryType M e) (fun j => bg _ _ _ (T j)) ((congrArg (NodeModuleSystem v).AsymptoticMatrixCondition (funext fun j => enlargedMatrix_map_intCast _)).mp q) (c.S.ren r y)
  refine (congrArg (fun t => c.red v (c.S.op t _)) (funext fun j => enlargedMatrix_map_intCast _)).trans (this.trans ?_)
  exact congrArg₂ (NodeModuleSystem v).op (funext fun j => (enlargedMatrix_map_intCast _).symm) ((c.g.r.hD v).ren _ r y)
theorem IntegralMatrixCondition.mem (u : IntegralMatrixCondition T) {H y} (m : y ∈ c.BoundedElements₂ H _) : sy M e T r c.S y ∈ c.BoundedElements₂ H _ := by
  have q := u.b (S := c.S) (M := M) (e := e)
  have := (c.g.toGlobalLocalConeSystem.cast_mem (c.heightBound_admissible H) (ι := c.SideAuxiliaryType M e) (κ := c.SideAuxiliaryType M e) (fun j => bg _ _ _ (T j)) 0 ((congrArg c.S.AsymptoticMatrixCondition (funext fun j => enlargedMatrix_map_intCast _)).mp q) (.of_forall fun j x y => by
    have := (u j).2 x.1.1.1 y.1.1.1
    simp only [kroneckerMap_apply, one_apply, zero_mul, Real.exp_zero]; split_ifs <;> simp; exact_mod_cast this) (c.S.ren r y)).2 (c.g.toGlobalLocalConeSystem.rename_mem₂ _ _ r y m)
  exact (congrArg (fun t => c.S.op t _ ∈ _) (funext fun j => enlargedMatrix_map_intCast _)).mpr this
theorem spl_of {y : c.S.X (c.SideAuxiliaryType M e)} (h : ∀ s : ∀ j, c.Fx.ι j → ℤˣ, sy M e (fun j => diagonal fun x => (s j x : ℤ)) 1 c.S y = y) : Spl c.S e y := by
  let ψ (j) : (c.Fx.ι j → ℤˣ) →* Matrix ((c.SideAuxiliaryType M e).ι j) ((c.SideAuxiliaryType M e).ι j) K :=
    ⟨⟨fun s => diagonal fun x => ((s x.1.1.1 : ℤ) : K), by simp⟩, fun s s' => by simp [diagonal_mul_diagonal]⟩
  have L := mapsIntoStatement_holds _ _ _ c.S
  refine (L.split _ _).2 (L.mono _ _ _ _ (L.stab (fun j => ((1 : _ →* CoverAuxTypeFamily j).prod (ψ j).toHomUnits).range) y fun γ => ?_) (.of_forall ?_))
  · choose s z using fun j => (γ j).2
    refine .trans (congrArg₂ c.S.op (funext fun j => ?_) (congrArg (c.S.ren · y) (funext fun j => z j ▸ rfl))) (h s)
    rw [← z j]; dsimp only [k1]; rw [diagonal_map Int.cast_zero]; exact (enlargedMatrix_diagonal (R := K) (M := M.ι j) (β := c.β.ι j) (ν := e.ix.ι j) fun x => ((s j x : ℤ) : K)).symm
  · rintro j ⟨_, _⟩ ⟨rfl, f, rfl⟩
    have : (diagonal (f ∘ fun x : (c.SideAuxiliaryType M e).ι j => (equivFin _ x.1.1.1 : ℕ))) = ∑ x : c.Fx.ι j, (f (equivFin _ x) / 2 : K) • (ψ j 1 - ψ j (Pi.mulSingle x (-1))) := by
      refine Matrix.ext fun a a' => ?_
      by_cases z : a = a'
      · subst z
        rw [Matrix.sum_apply, Finset.sum_eq_single a.1.1.1 (fun x _ o => by simp [ψ, Pi.mulSingle_eq_of_ne o.symm]) (by simp)]
        simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, Pi.mulSingle_eq_same, Pi.one_apply, Function.comp, smul_eq_mul]
        push_cast; ring
      · simp [ψ, Matrix.sum_apply, z]
    change diagonal _ ∈ Submodule.span _ _
    rw [this]
    exact sum_mem fun x _ => Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span ⟨_, ⟨1, rfl⟩, rfl⟩) (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))

end TranscendenceDegreeOne.E.Sy
