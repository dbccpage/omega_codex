import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.GeneralAffineMap
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.InducedPoints
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.MatricesOfFunctions
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FramesAndShears
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TwistedProducts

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
  {v : Win c.F} {e : BoxSides c.b c.V} {s M : ℕ → ℕ} {ι κ ν μ : ExponentialSizeIndexSets c.b} {y : Lt} {j : ℕ} {R : Type} [CommRing R]
variable (c y j) in
def yR (x : c.LevelRowIndex j) : Prop := y.Has x.1 ∧ x.2 = Fin.ofNat _ y.c
theorem blockRelation_at (α : y.σ g δ) : yR c y j (y.at _ α) := ⟨α.2, rfl⟩
theorem yR.ex {x} (h : yR c y j x) : ∃ α : y.σ g δ, x = y.at _ α := ⟨⟨_, h.1⟩, Prod.ext rfl h.2⟩
theorem block_tensor_matrix {C : Type} (t : Mx g R) (u) : AffineBlockCondition (yR c y j) (tens (C := C) t u).a := fun r r' z => by_contra fun h => z (by
  rw [tens_a] at h
  obtain ⟨⟨a, b⟩, h⟩ := ite_ne_right_iff.1 h
  exact propext (and_congr ((has_iff_of_piMatrix_ne_zero y r.1.2 (right_ne_zero_of_mul h)).trans (by rw [b])) (by rw [a])))
theorem isBlock_one_add_arrowMatrix (m : LetterRow g δ → LetterRow g δ → R) : AffineBlockCondition (yR c y j) (1 + arr y y m) := fun r r' z => by
  rw [Matrix.add_apply, one_apply_ne fun h => z (congrArg _ h), arr, if_neg fun h => z (propext (iff_of_true ⟨h.1, h.2.2.1⟩ ⟨h.2.1, h.2.2.2⟩)), add_zero]
def OmU (c : Cx A Φ K l k δ Ax) : Prop := Complex.I ∈ (algebraMap K ℂ).range ∧
  ∀ (z : Φ.T) j, IsUnit ((tens (Ωs z) (.C (2 * Real.pi * Complex.I)⁻¹) : c.LevelAffineMap j _).a)
abbrev ConstantFieldFamily (K : IntermediateField ℚ ℂ) (_ : ℕ) : Type := K
abbrev IntegerMatrixFamily (κ ι : ExponentialSizeIndexSets c.b) := Mat (fun _ => ℤ) κ ι
theorem ci_map {R' α β : Type} [CommRing R'] (f : R →+* R') (t : Matrix α β ℤ) : (t.map (Int.castRingHom R)).map f = t.map (Int.castRingHom R') := by ext; simp
theorem intCast_kroneckerOne {R : ℕ → Type} [∀ j, CommRing (R j)] (t : IntegerMatrixFamily κ ι) : ci R (k1 ν t) = k1 ν (ci R t) := by funext j; ext; simp [one_apply]
theorem intCast_indexMatrix {R : ℕ → Type} [∀ j, CommRing (R j)] (f : ∀ j, ι.ι j → κ.ι j) : ci (ι := ι) (κ := κ) R (fun j => mx _ (f j)) = fun j => mx _ (f j) := funext fun _ => MumfordTateTateForms.N.map_functionMatrix _ _
variable (v) in
def IsLowQuasiInvertible (t : IntegerMatrixFamily κ ι) : Prop := Lw (c := c.toRc) IntegerSizeFamily (De.WindowHeight v) t ∧ c.S.AsymptoticMatrixCondition (ci (ConstantFieldFamily K) t)
theorem IsLowQuasiInvertible.k1 {t : IntegerMatrixFamily κ ι} (h : IsLowQuasiInvertible v t) : IsLowQuasiInvertible v (k1 ν t) := ⟨h.1.of fun j y x => (_root_.em (y.2 = x.2)).symm.imp (fun n => by simp [n]) fun q => ⟨y.1, x.1, by simp [one_apply, q]⟩, by rw [intCast_kroneckerOne]; exact qk h.2⟩
theorem reindex_matrix_property (f : ∀ j, ι.ι j ≃ κ.ι j) : IsLowQuasiInvertible (ι := ι) (κ := κ) v fun j => mx _ (f j) := ⟨low_of_abs_le_one fun j y x => by rw [mx]; split_ifs <;> simp, by rw [intCast_indexMatrix]; exact quasiInvertible_of_equiv f⟩
section
variable {et r : ℕ → ℝ} (E : ScalePairCondition (c := c) et r) (B : Bud c.b et) (L : Le' (c := c) 1 (De.WindowHeight v) et)
include E B L
theorem IsLowQuasiInvertible.tame_and_act_reduction_of_isLowQuasiInvertible {t : IntegerMatrixFamily κ ι} (h : IsLowQuasiInvertible v t) : Tame et (ci _ t) ∧ ∀ x, E.act (ci _ t) (E.red x) = E.red (c.S.op (ci _ t) x) ∧ (x ∈ c.g.K.K et ι → c.S.op (ci _ t) x ∈ c.g.K.K et κ) := by
  obtain ⟨⟨C, h⟩, q⟩ := h
  have p : ∀ j, 0 ≤ De.WindowHeight v j := fun j => (sq_nonneg _).trans (c.heightBound_admissible _ j)
  have p' : ∀ j, 0 < et j := fun j => lt_of_lt_of_le (by have := c.b.ge j; positivity) (B j)
  have u : (fun j => PeriodBoundConeSystems.up (ci (fun _ => 𝓞 K) t j)) = ci (ConstantFieldFamily K) t := funext fun j => ci_map _ _
  have hs : ∀ᶠ j in c.UU, HasEntriesOfHouseLe ((|C| + 1) * De.WindowHeight v j) (ci (fun _ => 𝓞 K) t j) := h.mono fun j h y x σ => le_trans (le_of_eq ((congrArg _ (eq_intCast ((σ.comp (algebraMap (𝓞 K) K)).comp (Int.castRingHom _)) _)).trans (Complex.norm_intCast _)))
    ((h y x).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (p j))))
  have T := E.low _ _ (fun j => (c.heightBound_admissible _ j).trans (le_mul_of_one_le_left (p j) (by simp))) (squeeze_zero' (.of_forall fun j => div_nonneg (by have := p j; positivity) (p' j).le)
    ((L.and c.τ_pos).mono fun j a => (div_le_div_iff₀ (p' j) (Nat.cast_pos.2 a.2)).2 (by rw [mul_assoc]; gcongr; simpa using a.1))
    ((tendsto_natCast_atTop_atTop.comp c.τ_top).const_div_atTop (|C| + 1))) (u ▸ q) hs
  simp only [PeriodBoundConeSystems.up, ci_map] at T
  refine ⟨T, fun x => ⟨(E.act_red T (.of_up (.of_forall fun j => ?_))).2 x, fun m => u ▸ (c.g.toGlobalLocalConeSystem.int_mem et _ _ _ (|C| + 1) B (u ▸ q) ((hs.and (L.and c.τ_pos)).mono fun j a y x σ =>
    (a.1 y x σ).trans (Real.exp_le_exp.2 ?_)) x).2 m⟩⟩
  · rw [ci_map]; exact (TruncationEvaluationBound.up_nhds _ _).self_of_nhds
  · gcongr; exact (le_mul_of_one_le_right (p j) (by simpa using Nat.succ_le_of_lt a.2.2)).trans a.2.1
variable {σ : ComplexMatrixFamily ν ν} (T : ∀ ι, Tame et (o1 ι σ)) {x x' : c.S.X (ι.mul ν)} (m : x ∈ c.g.K.K et _) (h : E.red x' = E.act (o1 ι σ) (E.red x))
include T m h
theorem op_int_matrix_eq_of_op_eq {t t' : IntegerMatrixFamily ι ι} (q : IsLowQuasiInvertible v t) (q' : IsLowQuasiInvertible v t') (a : c.S.op (k1 ν (ci _ t)) x' = c.S.op (k1 ν (ci _ t')) x') : c.S.op (k1 ν (ci _ t)) x = c.S.op (k1 ν (ci _ t')) x := by
  have f : ∀ {t : IntegerMatrixFamily ι ι}, IsLowQuasiInvertible v t → E.act (o1 ι σ) (E.red (c.S.op (k1 ν (ci _ t)) x)) = E.red (c.S.op (k1 ν (ci _ t)) x') ∧ c.S.op (k1 ν (ci _ t)) x ∈ c.g.K.K et _ := fun {t} q => by
    obtain ⟨a, b⟩ := (q.k1 (ν := ν)).tame_and_act_reduction_of_isLowQuasiInvertible E B L
    simp only [intCast_kroneckerOne] at a b
    refine ⟨?_, (b x).2 m⟩
    rw [← (b _).1, ← (b _).1, h, ← (E.act_mul _ _ (T ι) a).2, ← (E.act_mul _ _ a (T ι)).2]
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← dist_eq_zero, ← ((E.red_iso _).2 _ (f q).2 _ (f q').2).1, ← (E.act_iso _ (T ι)).1.dist_eq, (f q).1, (f q').1, a, dist_self]
theorem reduction_moduleEmbedding_eq_act (le : ∀ j, et j ≤ r j) (o : Lil c.b et r) : wV c.S μ x ∈ c.g.K.K et _ ∧ E.red (wV c.S μ x') = E.act (o1 _ σ) (E.red (wV c.S μ x)) := by
  obtain ⟨a, b⟩ := (reindex_matrix_property (v := v) (ι := (ι.mul ν).mul μ) (κ := (ι.mul μ).mul ν) fun _ => eV _ _ _).tame_and_act_reduction_of_isLowQuasiInvertible E B L
  simp only [intCast_indexMatrix] at a b
  refine ⟨(b _).2 (c.g.toGlobalLocalConeSystem.cp_mem _ _ _ _ B _ m), ?_⟩
  have d := fun x => ((E.cp_iso (ι.mul ν) μ 1).2 x).symm
  refine ((b _).1.symm.trans (congrArg _ (d _))).trans (.trans ?_ (congrArg _ ((b _).1.symm.trans (congrArg _ (d _))).symm))
  rw [h, E.cp_act _ _ _ (T ι), ← (E.act_mul _ _ (T _) a).2, ← (E.act_mul _ _ a ((tame_iff_sight_tame B le o).2 (((tame_iff_sight_tame B le o).1 (T ι)).kron_one μ).1)).2]
  exact congrArg (E.act · _) (funext fun j => sub_eq _ _ fun y x => by rw [o1, o1, ← one_kronecker_one]; exact mul_right_comm _ _ _)
end
section
variable {Ψ : c.cov.CoverModuleFamily ν} {x x' : c.S.X ((ι.mul c.β).mul e.ix)} {z z'} (J : c.Jets) (h : c.bk.Val Ψ x z)
variable (Ψ e) in
def Inj : Prop := ∀ (ι : ExponentialSizeIndexSets c.b) (x x' : c.S.X ((ι.mul c.β).mul e.ix)) z, c.bk.Val Ψ x z → c.bk.Val Ψ x' z → x = x'
include h
theorem val_w : c.bk.Val Ψ (wA c.S μ x) (wV c.S μ z) := c.bk.cp Ψ 1 x z h
theorem module_property_of_commute {𝔞 : ℕ → Type} [∀ j, CommRing (𝔞 j)] {r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν} (m : ∀ j a f, Commute (r j a) (Ψ.ψ j f)) : IsModuleOverImage r z :=
  il.mono _ _ _ _ (c.bk.hom Ψ Ψ x z z h h) (.of_forall fun j _ ⟨a, b, d⟩ => Submodule.subset_span ⟨a, _, m j b, d.symm⟩)
include J
theorem val_o {t : Mat (ConstantFieldFamily K) κ ι} (q : c.S.AsymptoticMatrixCondition t) : c.bk.Val Ψ (o₂ c.S e t x) (c.S.op (k1 ν t) z) := (J.cst e Ψ t x (c.bk.into Ψ x z h).1.1 q).2 z h
theorem val_iff {t t' : Mat (ConstantFieldFamily K) κ ι} (q : c.S.AsymptoticMatrixCondition t) (q' : c.S.AsymptoticMatrixCondition t') : (o₂ c.S e t x = o₂ c.S e t' x → c.S.op (k1 ν t) z = c.S.op (k1 ν t') z) ∧
    (Inj e Ψ → c.S.op (k1 ν t) z = c.S.op (k1 ν t') z → o₂ c.S e t x = o₂ c.S e t' x) :=
  ⟨fun a => val_uniq (val_o J h q) (a ▸ val_o J h q'), fun i a => i _ _ _ _ (val_o J h q) (a ▸ val_o J h q')⟩
end
abbrev TwistAuxType (c : Cx A Φ K l k δ Ax) (R : Type) (j : ℕ) := c.Gx.ι j → PS n R
abbrev rS (R : Type) [CommRing R] (o : BoxSides c.b (Fin n)) : MatrixRingHomFamily (TwistAuxType c R) (fun _ => R) (c.Gx.mul o.ix) := fun j => (rN _ R (o.e j)).toRingHom
def pA (R : Type) [CommRing R] (j : ℕ) : Matrix (c.Fx.ι j) (c.Fx.ι j) (TwistAuxType c R j) := fun y x σ => c.pm _ (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))⁻¹.1 y x
abbrev tA (v : Win c.F) (u : ∀ j, Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (TwistAuxType c R j)) : Mat (TwistAuxType c R) (FrameProductIndex v) (FrameProductIndex v) := fun j => pA R j ⊗ₖ tq v j (.lin (u j))
theorem permMatrix_inv_mul (h : c.AffineMapsAtLevel j) : c.pm R (PeriodBoundGradedLattices.unitOrOne₂ h)⁻¹.1 * c.pm R h = 1 := by
  rw [permutationMatrix_mul_eq, show PeriodBoundGradedLattices.unitOrOne₂ (PeriodBoundGradedLattices.unitOrOne₂ h)⁻¹.1 = (PeriodBoundGradedLattices.unitOrOne₂ h)⁻¹ from Units.ext (coe_toUnit_of_isUnit (Units.isUnit _))]; simp [JetModuleSystems.S.functionMatrix_id₂]
theorem pi_mat {Γ α β : Type} {a a' : Matrix α β (Γ → R)} (h : ∀ σ, a.map (Pi.evalRingHom _ σ) = a'.map (Pi.evalRingHom _ σ)) : a = a' :=
  Matrix.ext fun y x => funext fun σ => congrFun₂ (h σ) y x
theorem kron_hom {R' α β γ δ : Type} [CommRing R'] (f : R →+* R') (a : Matrix α β R) (a' : Matrix γ δ R) : (a ⊗ₖ a').map f = a.map f ⊗ₖ a'.map f := by ext; simp
structure TwistedInducedPointData (v : Win c.F) (y : Lt) (w : c.S.X (P v)) (x : c.S.X (c.SideAuxiliaryType (P v) e)) where
  o : BoxSides c.b (Fin n)
  u : ∀ j, (Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (TwistAuxType c K j))ˣ
  bl : ∀ j, AffineBlockCondition (yR c y j) (u j).1
  z : c.S.X ((FrameProductIndex v).mul (c.Gx.mul o.ix))
  q : c.S.AsymptoticMatrixCondition (vi (rS K o) (tA v fun j => u j))
  z_eq : z = c.S.op (vi (rS K o) (tA v fun j => u j)) (c.S.cp 1 (ind c.S w))
  one : ∀ t t' : IntegerMatrixFamily (FrameProductIndex v) (FrameProductIndex v), IsLowQuasiInvertible v t → IsLowQuasiInvertible v t' → c.S.op (k1 _ (ci _ t)) z = c.S.op (k1 _ (ci _ t')) z → o₂ c.S e (ci _ t) x = o₂ c.S e (ci _ t') x
  wide : ∀ (μ : ExponentialSizeIndexSets c.b) (t t' : IntegerMatrixFamily ((FrameProductIndex v).mul μ) ((FrameProductIndex v).mul μ)), IsLowQuasiInvertible v t → IsLowQuasiInvertible v t' → c.S.op (k1 _ (ci _ t)) (wV _ μ z) = c.S.op (k1 _ (ci _ t')) (wV _ μ z) →
    o₂ c.S e (ci _ t) (wA _ μ x) = o₂ c.S e (ci _ t') (wA _ μ x)
theorem thin_eventually_height_le (hC : 2 * c.h ≤ c.C) (I : c.WindowInRange v) (T : Thin v e s) : ∀ᶠ j in c.UU, De.WindowHeight v j ≤ s j := by
  filter_upwards [T.2.1, I.wt, (c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0, c.τ_pos, c.bd_eq fun j => c.wt (pw v 1) j * c.τ j] with j a b p q d
  have a : c.wt (pw v 1) j * c.τ j ^ c.C ≤ s j := by exact_mod_cast a
  exact d.trans_le (Nat.cast_le.2 (max_le ((Nat.pow_le_pow_right q hC).trans ((Nat.le_mul_of_pos_left _ (b.1 ▸ mul_pos (pow_pos (v j).p.2.pos _) p)).trans a))
    ((Nat.mul_le_mul_left _ (Nat.le_self_pow c.C_pos.ne' _)).trans a)))
theorem near₂ {K Γ L F ι : Type} [Field K] [NumberField K] {σ : K →+* ℂ} [Fintype Γ] [DecidableEq Γ] [Fintype L] [DecidableEq L] [Fintype F] [Fintype ι] [DecidableEq ι] {e : Fin n → ℕ}
    (p : ∀ i, 0 < e i) (i : Complex.I ∈ σ.range) (Θ : ∀ (R : Type) [CommRing R], Matrix F F R → Matrix L L R → Matrix ι ι R)
    (h : ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R') a u, (Θ R a u).map f = Θ R' (a.map f) (u.map f)) (a : Matrix F F (Γ → PS n K)) {G : Matrix L L (Γ → PS n ℂ)}
    (u : IsUnit G) (r : ℝ) : ∃ u : (Matrix L L (Γ → PS n K))ˣ, (∀ y x, G y x = 0 → u.1 y x = 0) ∧
      MumfordTateTateForms.N.Up 0 r (via (rN Γ ℂ e).toRingHom (Θ _ (a.map (pmap σ)) G) - (via (rN Γ K e).toRingHom (Θ _ a u.1)).map σ) := by
  obtain ⟨θ, d, m⟩ : ∃ θ d, ∀ {R : Type} [CommRing R] (f : MvPolynomial (L × L ⊕ F × F) K →+* R) (b : L × L ⊕ F × F → R), (∀ i, f (X i) = b i) →
      Matrix.map θ f = Θ R (of fun y x => b (.inr (y, x))) (of fun y x => b (.inl (y, x))) ∧
      (IsUnit (f d) ↔ IsUnit (of fun y x => b (.inl (y, x)))) := by
    refine ⟨Θ _ (of fun y x => X (.inr (y, x))) (of fun y x => X (.inl (y, x))), (of fun y x => X (.inl (y, x))).det, fun f b e => ?_⟩
    obtain rfl := funext e
    exact ⟨h _ _ f _ _, by rw [RingHom.map_det, ← isUnit_iff_isUnit_det]; rfl⟩
  obtain ⟨b, b₁, b₂⟩ : ∃ b : L × L ⊕ F × F → Γ → PS n ℂ, (of fun y x => b (.inl (y, x))) = G ∧ (of fun y x => b (.inr (y, x))) = a.map (pmap σ) :=
    ⟨Sum.elim (fun p => G p.1 p.2) fun p => pmap σ (a p.1 p.2), rfl, rfl⟩
  obtain ⟨E, E'⟩ := m ((aeval (R := ℂ) b).toRingHom.comp (MvPolynomial.map σ)) b fun i => by
    rw [RingHom.comp_apply, map_X]; exact aeval_X b i
  obtain ⟨a', k₁, k₂, k₃⟩ := near e p i b θ r (d := d) (E'.2 (by rwa [b₁]))
  obtain ⟨D, D'⟩ := m (aeval (R := K) a').toRingHom a' (aeval_X _)
  rw [E, D, b₁, b₂, show (of fun y x => a' (.inr (y, x))) = a from Matrix.ext fun y x => k₁ _ _ (congrFun₂ b₂ y x)] at k₃
  obtain ⟨w, e⟩ := D'.1 k₂
  exact ⟨w, fun y x q => (congrFun₂ e y x).trans (k₁ _ _ ((congrFun₂ b₁ y x).trans (q.trans (map_zero _).symm))), by rwa [e]⟩
theorem inv_aux_of_eq_tensor (z : Φ.T) (o : BoxSides c.b (Fin n)) {G : (Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (PS n ℂ))ˣ} (h : G.1 = (tens (Ωs z) (.C (2 * Real.pi * Complex.I)⁻¹) : c.LevelAffineMap j _).a) :
    (shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o (fl v z) j)⁻¹ = via (rS ℂ o j) (pA ℂ j ⊗ₖ tq v j (.lin (G⁻¹.1.map (Pi.constRingHom _ _)))) := by
  refine inv_eq_left_inv ?_
  rw [show shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o (fl v z) j = via (rS ℂ o j) (of fun y x σ => fl v z j σ y x) from
    Matrix.ext fun y x => (jetBlockDiagonal_apply (o.e j) (fun σ => fl v z j σ y.1 x.1) y.2 x.2).symm, ← via_mul]
  refine Eq.trans (congrArg _ (pi_mat (a' := 1) fun σ => ?_)) (blockMatrixHom (rS ℂ o j) ((FrameProductIndex v).ι j)).map_one
  rw [Matrix.map_mul, kron_hom, affineActionMatrix_map, lin_map, Matrix.map_one _ (map_zero _) (map_one _)]
  change c.pm _ (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))⁻¹.1 ⊗ₖ tq v j (.lin G⁻¹.1) * fl v z j σ = 1
  rw [show fl v z j σ = c.pm _ (θ j σ) ⊗ₖ tq v j (.lin G.1) by rw [h]; rfl, ← mul_kronecker_mul, permMatrix_inv_mul, ← affineActionMatrix_mul, ← map_mul, G.mul_inv, map_one, affineActionMatrix_one, one_kronecker_one]
theorem tw_near (O : OmU c) (z : Φ.T) (o : BoxSides c.b (Fin n)) (j) (r : ℝ) : ∃ u : (Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (TwistAuxType c K j))ˣ, AffineBlockCondition (yR c y j) u.1 ∧
    MumfordTateTateForms.N.Up 0 r ((shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o (fl v z) j)⁻¹ - (via (rS K o j) (pA K j ⊗ₖ tq v j (.lin u.1))).map (algebraMap K ℂ)) := by
  obtain ⟨G, h⟩ := O.2 z j
  obtain ⟨u, a, b⟩ := near₂ (o.pos j) O.1 (fun _ _ a u => a ⊗ₖ tq v j (.lin u)) (fun _ _ _ _ f a u => by rw [kron_hom, affineActionMatrix_map, lin_map]) (pA K j)
    (G⁻¹.isUnit.map (Pi.constRingHom (c.Gx.ι j) _).mapMatrix) r
  rw [show (pA K j).map (pmap (algebraMap K ℂ)) = pA ℂ j from Matrix.ext fun y x => funext fun σ => congrFun₂ (permutationMatrix_map (MvPowerSeries.map (algebraMap K ℂ)) (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))⁻¹.1) y x] at b
  exact ⟨u, fun r r' q => a _ _ ((AffineBlockCondition.inv (by rw [h]; exact block_tensor_matrix _ _)).map _ r r' q), by rw [inv_aux_of_eq_tensor z o h]; exact b⟩
theorem tw_ex (J : c.Jets) (O : OmU c) (hC : 2 * c.h ≤ c.C) (I : c.WindowInRange v) (T : Thin v e s) (L : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam)) (α : At (c := c) s M) {w x}
    (h : Car (v := v) (e := e) s M w x) : Nonempty (TwistedInducedPointData v y w x) := by
  obtain ⟨F, D, -, a, -⟩ := J.at' v I e s M T L α
  obtain ⟨-, i, l₁, l₂, o, -, B, le⟩ := α.ok
  have l₃ : ∀ᶠ j in c.UU, (s j * c.τ j ^ 3 : ℕ) ≤ 1 * α.et j ∧ De.WindowHeight v j * c.τ j ^ 1 ≤ α.et j ∧ c.wt (pw v 1) j * (c.τ j : ℝ) ^ 1 ≤ α.et j := by
    filter_upwards [l₁, l₂, c.τ_pos, thin_eventually_height_le hC I T] with j a b p d
    have p : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 p
    have f : ∀ i ≤ 4, s j * (c.τ j : ℝ) ^ i ≤ α.et j := fun i l => le_trans (by gcongr) (a.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ p)).trans b))
    exact ⟨by simpa using f 3 (by omega), le_trans (by gcongr) (f 1 (by omega)), by simpa using ((le_max_right _ _).trans d).trans (by simpa using f 0 (by omega))⟩
  have l₄ : Le' (c := c) 1 (De.WindowHeight v) α.et := l₃.mono fun _ a => a.2.1
  obtain ⟨t₁, t₂, -⟩ := J.tame v I _ α.mem α.o α.m α.et D l₂ (l₃.mono fun _ a => a.2.2) B
  obtain ⟨z, -, V, -⟩ := J.val _ α.mem _ e _ _ i F x x h.1.1 h.1.1
  have m := J.low _ α.mem _ e _ _ _ _ i F D l₂ B x z V (boundCone_subset B 1 (l₃.mono fun _ a => a.1) _ h.1.2)
  have n : Inj e α.Ψ := fun ι x x' z p p' => by
    obtain ⟨_, _, q, q', d⟩ := J.val _ α.mem _ e _ _ i F x x' (c.bk.into _ _ _ p).1 (c.bk.into _ _ _ p').1
    rw [← dist_eq_zero, ← d, val_uniq q p, val_uniq q' p', dist_self]
  choose u b k using fun j => tw_near (v := v) (y := y) O α.z α.o j (-α.r j)
  obtain ⟨q, f⟩ := α.E.act_red (θ := vi (rS K α.o) (tA v fun j => u j)) t₂.2.1 (.of_up (.of_forall k))
  have r : α.E.red (c.S.op (vi (rS K α.o) (tA v fun j => u j)) (c.S.cp 1 (ind c.S w))) = α.E.act (o1 _ fun j => Sh α.z α.o (1 : (c.X j).S)) (α.E.red z) := by
    refine (f _).symm.trans ((congrArg _ ((h.2 α).symm.trans (a x z V))).trans ?_)
    obtain ⟨d, d'⟩ := α.E.act_mul _ _ t₂.2.1 (t₂.1.mul (t₁ _).1)
    rw [funext (J.rd_eq v α.z α.o), ← d']
    refine congrFun (α.E.act_off _ _ d (.of_up (t₂.2.2.mono fun j p => ?_))).2.symm _
    rw [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 p)]; exact (TruncationEvaluationBound.up_nhds _ _).self_of_nhds
  exact ⟨⟨α.o, u, b, _, q, rfl, fun t t' p p' d => (val_iff J V p.2 p'.2).2 n (op_int_matrix_eq_of_op_eq α.E B l₄ (fun ι => (t₁ ι).1) m r p p' d), fun μ t t' p p' d =>
    have := reduction_moduleEmbedding_eq_act (μ := μ) α.E B l₄ (fun ι => (t₁ ι).1) m r le o
    (val_iff J (val_w V) p.2 p'.2).2 n (op_int_matrix_eq_of_op_eq α.E B l₄ (fun ι => (t₁ ι).1) this.1 this.2 p p' d)⟩⟩

end TranscendenceDegreeOne.E.De
