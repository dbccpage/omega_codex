import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.TwistedInducedPoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ConjugateMoves

open Filter Topology Matrix Fintype NumberField
open MvPolynomial hiding funext
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.De
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
open JetTheory (NameSampleSpace Ren coord iv nm)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {a : BoxSides c.b c.V} {ι κ ν μ : ExponentialSizeIndexSets c.b} {y : Lt} {w : c.S.X (P v)} {x : c.S.X (c.SideAuxiliaryType (P v) a)} {T T' : Mat c.cov.S (P v) (P v)}
theorem eventually_exists_choice {l : Filter ℕ} {P : ℕ → Type} [∀ j, Nonempty (P j)] {r : ∀ j, P j → Prop} (h : ∀ᶠ j in l, ∃ y, r j y) : ∃ f : ∀ j, P j, ∀ᶠ j in l, r j (f j) :=
  ⟨fun j => epsilon (r j), h.mono fun _ => epsilon_spec⟩
theorem map_one_add_arrowMatrix {J : ℕ} [NeZero J] {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (m : LetterRow g δ → LetterRow g δ → R) :
    (1 + arr (J := J) y y m).map f = 1 + arr y y fun p q => f (m p q) := by ext; simp [arr, one_apply, apply_ite f]
abbrev γZ (v : Win c.F) : IntegerMatrixFamily (P v) (P v) := fun j => gamM v j ℤ
theorem ci_γ {R : ℕ → Type} [∀ j, CommRing (R j)] : ci R (γZ v) = fun j => gamM v j _ := funext fun j => gamM_map v j _
theorem intCast_oneKronecker {R : ℕ → Type} [∀ j, CommRing (R j)] (t : IntegerMatrixFamily κ μ) : ci R (o1 ι t) = o1 ι (ci R t) := by funext j; ext; simp [one_apply]
theorem substitution_intMatrix_eq_kronecker_one {𝔞 : ℕ → Type} [∀ j, CommRing (𝔞 j)] (r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν) (t : IntegerMatrixFamily κ μ) : vi r (o1 ι (ci 𝔞 t)) = k1 ν (o1 ι (ci _ t)) := by rw [← intCast_oneKronecker, viaRepresentation_int_matrix, intCast_oneKronecker]
theorem qo {t : Mat (ConstantFieldFamily K) κ μ} (q : c.S.AsymptoticMatrixCondition t) : c.S.AsymptoticMatrixCondition (o1 ι t) := lw.quasiIso_kronecker _ _ q1 q
theorem o₂_1 {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} (x : S.X ((ι.mul c.β).mul a.ix)) : o₂ S a (fun _ => 1) x = x := by
  simp only [o₂, o₁, one_kronecker_one]; exact lw.op_one x
theorem op_oneKronecker_induced {t : Mat (ConstantFieldFamily K) κ ι} (q : c.S.AsymptoticMatrixCondition t) (w) : c.S.op (o1 c.Fx t) (ind c.S w) = ind c.S (c.S.op t w) := by
  have := Ca.op_ind (c := c) (fun _ => 1) q w
  simp only [pm_one, show ∀ j, PeriodBoundGradedLattices.unitOrOne₂ (1 : c.AffineMapsAtLevel j) = 1 from fun _ => Units.ext (coe_toUnit_of_isUnit isUnit_one), inv_one, map_one] at this
  exact this.trans (congrArg _ (congrArg _ (renaming_one_apply w)))
theorem chart_of_good_cover (al : Alg v) (G : c.cov.Good a) : IsGhostChartMultiple v a y (fun j => gamM v j _) ∧ ∀ w, mv a (onP v fun j => gamM v j _) (cn c.S a w) = cn c.S a (c.S.op (ι := P v) (κ := P v) (fun j => gamM v j _) w) := by
  have q : c.S.AsymptoticMatrixCondition (ι := P v) (κ := P v) _ := qU al.gam
  obtain ⟨θ, R, e⟩ := rep_cst (e := a) (qo (ι := c.Fx) q)
  replace R := R.congr (t' := onP v fun j => gamM v j _) (.of_forall fun j => by rw [kron_hom, gamM_map, Matrix.map_one _ (map_zero _) (map_one _)])
  obtain ⟨Ψ, -⟩ := full_ex' G
  refine ⟨⟨⟨θ, R⟩, .of_forall fun j => ?_⟩, fun w => (R.mv_eq (c.bk.into _ _ _ (c.bk.const Ψ _ G)).1).trans ((congrFun e _).trans
    ((op_kroneckerOne_copies (qk (qo q)) 1 _).trans (congrArg _ ((op_kroneckerOne_copies (qo q) 1 _).trans (congrArg _ (op_oneKronecker_induced q w))))))⟩
  have := (G.2 j).1
  have z : (1 + arr y y 0 : Matrix (c.LevelRowIndex j) _ (FractionRing (c.cov.S j))) = 1 := by ext; simp [arr]
  exact ⟨1, fun _ => 0, one_ne_zero, fun _ => z.symm ▸ (isUnit_one : IsUnit (1 : Matrix (c.LevelRowIndex j) _ _)), by dsimp only; rw [z, map_one, gamM_map, one_smul]; exact (Matrix.mul_one _).symm.trans (congrArg _ (affM_one v j).symm)⟩
abbrev kq (v : Win c.F) (j : ℕ) := (v j).k
theorem red_ci {t : IntegerMatrixFamily κ ι} (q : (NodeModuleSystem v).AsymptoticMatrixCondition (ci (kq v) t)) (x) : c.red v (c.S.op (ci _ t) x) = (NodeModuleSystem v).op (ci _ t) (c.red v x) := by
  have := (c.g.r.hD v).op _ _ (ci _ t)
  simp only [ci_map] at this
  exact (this q).2 x
theorem reduction_matrixOfMap (f : ∀ j, (ι.mul ν).ι j ≃ κ.ι j) (ρ) (x : c.S.X ι) : c.red v (c.S.op (fun j => mx _ (f j)) (c.S.cp ρ x)) = (NodeModuleSystem v).op (fun j => mx _ (f j)) ((NodeModuleSystem v).cp ρ (c.red v x)) := by
  have := red_ci (v := v) (t := fun j => mx _ (f j)) (by rw [intCast_indexMatrix]; exact quasiInvertible_of_equiv f) (c.S.cp ρ x)
  simp only [intCast_indexMatrix] at this
  exact this.trans (congrArg _ (c.g.toGlobalLocalConeSystem.red_cp _ _ _ _ _))
theorem reduction_extendPoint (w : c.S.X ι) : c.red v (cn c.S a w) = cn (NodeModuleSystem v) a (c.red v w) := (c.g.toGlobalLocalConeSystem.red_cp _ _ _ _ _).trans (congrArg _ ((c.g.toGlobalLocalConeSystem.red_cp _ _ _ _ _).trans
  (congrArg _ (reduction_matrixOfMap (ν := c.Fx) (κ := c.Fx.mul ι) (fun _ => Equiv.prodComm _ _) _ w))))
theorem reduction_move_of_representsInCoordinates {h : Cx.ChartAuxiliaryType v} (p : ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v h) θ) (f : Fam a x) : (∃ θ, Rep a (tw' v h) θ) ∧ tb v a h (c.red v x) = c.red v (mv a (tw' v h) x) := by
  obtain ⟨s₁, s₂, q₁, q₂, e⟩ := epsilon_spec p
  generalize E : epsilon (RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v h)) = θ at *
  have m : ∀ {R : Type} [CommRing R] (ρ : 𝓞 K →+* R) (θ : c.ChartMatrixType (FrameProductIndex v) (FrameProductIndex v)) j, (truncatedMulMatrix (a.e j) (a.e j) (θ j)).map ρ = truncatedMulMatrix _ _ ((θ j).map (MvPolynomial.map ρ)) := fun ρ θ j => by
    ext y x; simp only [truncatedMulMatrix, Matrix.map_apply]; rw [← coeff_map, map_mul, map_monomial, ρ.map_one]
  have r : ∀ (θ : c.ChartMatrixType (FrameProductIndex v) (FrameProductIndex v)) t, a.HasLittleODegrees θ → (NodeModuleSystem v).AsymptoticMatrixCondition (mo (ρq v) a θ) → (∀ᶠ j in c.UU, ∃ f, ∀ b i x, f * t j b i * c.cov.fr j x = ∑ x', c.yo j (θ j (b, x') (i, x)) * c.cov.fr j x') →
      (∃ θ, Rep a t θ) ∧ ∀ x, Fam a x → c.red v (mv a t x) = (NodeModuleSystem v).op (mo (ρq v) a θ) (c.red v x) := fun θ t s q e => by
    have := (c.g.r.hD v).op (c.SideAuxiliaryType (P v) a) (c.SideAuxiliaryType (P v) a) fun j => truncatedMulMatrix _ _ (θ j)
    simp only [m] at this
    have R : Rep a t fun j => (θ j).map (MvPolynomial.map (algebraMap _ K)) := ⟨fun ε p => (s ε p).mono fun j s y x u => le_trans (Nat.cast_le.2
      (degreeOf_le_iff.2 fun _ m => monomial_le_degreeOf _ (support_map_subset _ _ m))) (s y x u), (this q).1, e⟩
    exact ⟨⟨_, R⟩, fun x f => (congrArg _ (R.mv_eq f)).trans ((this q).2 x)⟩
  obtain ⟨⟨_, R⟩, b⟩ := r _ (tw' v h) s₂ q₂ (e.mono fun j => .imp fun f e b i x => by simpa only [Pi.one_apply, pow_one] using (e b x).2 i)
  obtain ⟨-, d⟩ := r _ (fun j => (1 : Matrix _ _ K).map (c.oK j)) s₁ q₁ (e.mono fun j => .imp fun f e b i x => by rw [← (e b x).1 i]; simp [one_apply])
  obtain ⟨_, R', o⟩ := rep_cst (e := a) (q1 (S := c.S) (ι := FrameProductIndex v))
  have f' := (R.fam f.1).2 f
  refine ⟨⟨_, R⟩, inj q₁ ?_⟩
  rw [← d _ f', R'.mv_eq f', o, o₂_1, b x f, tb, gt, E]
  exact @Function.invFun_eq _ _ ⟨0⟩ _ _ ((lw.op_iso _ q₁).2 _)
open MumfordTateTateForms.AW WittVector Lg
def e1 (α β : Type) : (α × Unit) × β ≃ α × β := (Equiv.prodPUnit _).prodCongr (.refl _)
theorem flat₂ (J : c.Jets) {θ} (R : Rep a (onP v T) θ) {x : c.S.X (c.SideAuxiliaryType (one c.b) a)} (f : Fam a x) : mv a (onP v T) (ex c.S a (P v) x) = ex c.S a (P v) x := by
  obtain ⟨Ψ, F⟩ := full_ex' f.1
  obtain ⟨z, V⟩ := F.ex f
  have V' := val_o J (val_w (μ := P v) V) (quasiInvertible_of_equiv (ι := (c.Fx.mul (one c.b)).mul (P v)) (κ := FrameProductIndex v) fun _ => e1 _ _)
  change c.bk.Val _ (c.S.op (k1 _ (k1 _ _)) _) _ at V'
  rw [kroneckerOne_indexMatrix, kroneckerOne_indexMatrix, kroneckerOne_indexMatrix, wA, mm] at V'
  obtain ⟨q, b⟩ := sub (ι := ((c.Fx.mul (one c.b)).mul (P v)).mul _) (κ := ((c.Fx.mul (one c.b)).mul (P v)).mul _) (s := vi Ψ.ψ (o1 _ T)) (t := onM Ψ (onP v T))
    (fun _ => (e1 _ _).prodCongr (.refl _)) (fun _ => (e1 _ _).prodCongr (.refl _)) (fun j y x => congrArg (fun s => Ψ.ψ j (s * T j y.1.2 x.1.2) y.2 x.2) (if_congr (Equiv.prodPUnit _).injective.eq_iff.symm rfl rfl)) (.inr (R.val f.1 F).1)
  have := R.mv_val F V'
  rw [← b, (module_property_of_commute V fun j _ _ => (Commute.all _ _).map (Ψ.ψ j)).wV q.1] at this
  exact F.inj this V'
theorem chart_matrix_one (C s j) : (o1 (κ := P v) (μ := P v) c.Fx (tu v C s) j).map constantCoeff = 1 := by
  rw [kron_hom, tauM_map, mkAffine_map, Matrix.map_one _ (map_zero _) (map_one _)]; simp only [universalWitt_map_constantCoeff, mkA_zero, tauM_one, one_kronecker_one]
theorem kroneckerOne_mul_cyclic {R : ℕ → Type} [∀ j, CommRing (R j)] (ψ : ∀ j, c.IntegralFunctionSubring j →+* Matrix (ν.ι j) (ν.ι j) (R j)) (w : Mat R ν κ) (t : Mat R ι ι) (j) :
    k1 ν t j * cy a ψ ι w j = cy a ψ ι w j * k1 κ (k1 a.ix (k1 c.β t)) j := by
  ext y x
  rw [mul_apply, mul_apply]
  simp [cy, sum_prod_type, one_apply, mul_comm]
theorem cyclic_copy_fixed_of_fixed {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {ψ : ∀ j, c.IntegralFunctionSubring j →+* Matrix (ν.ι j) (ν.ι j) (R j)} {w : Mat R ν κ} (q : S.AsymptoticMatrixCondition (cy a ψ ι w)) {t : Mat R (ι.mul μ) (ι.mul μ)}
    (p : S.AsymptoticMatrixCondition t) {z} (h : o₂ S a t (wA S μ z) = wA S μ z) : S.op (k1 ν t) (wV S μ (S.op (cy a ψ ι w) (S.cp 1 z))) = wV S μ (S.op (cy a ψ ι w) (S.cp 1 z)) := by
  obtain ⟨⟨-, q'⟩, b⟩ := sub (S := S) (s := k1 μ (cy a ψ ι w)) (t := cy a ψ (ι.mul μ) w) (fun _ => (eV _ _ _).trans ((eA _ _ _ _).prodCongr (.refl _))) (fun _ => eV _ _ _)
    (fun j y x => by by_cases e : y.2 = x.2 <;> simp [cy, eV, eA, Prod.ext_iff, one_apply, e]) (.inl (qk q))
  have E : wV S μ (S.op (cy a ψ ι w) (S.cp 1 z)) = S.op (cy a ψ (ι.mul μ) w) (S.cp 1 (wA S μ z)) := by
    rw [wV, ← op_kroneckerOne_copies q, b, wA, copy_op_reindex, ← moduleEmbedding_copy (μ := μ), wV, mm]
  rw [E, De.sq (qk p) q' q' (qk (qk (qk p))) (nrE (.of_forall (kroneckerOne_mul_cyclic ψ w t))), op_kroneckerOne_copies (qk (qk p))]
  exact congrArg _ (congrArg _ h)

end TranscendenceDegreeOne.E.De
