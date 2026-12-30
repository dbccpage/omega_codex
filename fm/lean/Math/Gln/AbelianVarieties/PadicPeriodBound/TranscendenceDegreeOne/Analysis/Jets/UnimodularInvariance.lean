import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Tameness
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.TaylorCoefficientHeight
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.ConstantMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.ThinScales
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.ActionOnJets

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms.LU UltrafilterModuleSystem MumfordTateTateForms.AW
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ : ExponentialSizeIndexSets c.b}
namespace Cx
variable {z : Φ.T} {w : ℕ → Ax → PS n K} {o : BoxSides c.b (Fin n)} {m s M : ℕ → ℕ} {et H : ℕ → ℝ} {v : Win c.F} {e : BoxSides c.b c.V} {Ψ : c.cov.CoverModuleFamily (c.Gx.mul o.ix)} {h : c.IntegralMapPair}
theorem low' (hz : z ∈ c.Z) (h : IsJet z o w Ψ) (F : Fil e o) (O : Ord o m) (L : Le' (c := c) 3 (m ·) H) (B : Bud c.b H) {y : c.S.X ((ι.mul c.β).mul e.ix)} {x}
    (V : c.bk.Val Ψ y x) (q : y ∈ c.g.K.K H _) : x ∈ c.g.K.K H _ := by
  obtain ⟨D⟩ := nonempty_jetsOnAllBranches hz w
  haveI := Fact.mk c.std.1
  have L₁ : ∀ᶠ j in c.UU, (m j : ℝ) ≤ H j ∧ (m j * c.τ j : ℝ) ≤ H j := (L.and c.τ_pos).mono fun j a => have p : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 a.2
    ⟨(le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ p)).trans a.1, (mul_le_mul_of_nonneg_left (le_self_pow₀ p three_ne_zero) (Nat.cast_nonneg _)).trans a.1⟩
  obtain ⟨C, hC⟩ := pow_ht (fun i => (D.y₀ i : ℂ)) fun i => (D.y₀ i).2
  obtain ⟨θ, d, a⟩ := int_sc (H := fun j => C * H j) (t := (D.full o).cyc ι e (D.tw e o)) (by
    filter_upwards [D.cyc_eq F ι, F.le, O, L₁] with j a b O L
    refine (hC (m j)).imp fun N p => ⟨p.1, fun y x => ?_⟩
    rw [a]
    split_ifs
    · rw [JetsOnAllBranches.tm, show ∀ f : Fin n → ℕ, (∏ i, .X i ^ f i : PS n K) = .monomial (Finsupp.equivFunOnFinite.symm f) 1 from fun f => by
        simp [MvPowerSeries.monomial_one_eq, Finsupp.prod_fintype]]
      refine small_coeff_mul_monomial ?_ (mul_le_mul_of_nonneg_left L.1 C.cast_nonneg)
      simp only [map_prod, map_pow, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
      exact p.2 _ _ fun i => (x.1.2 _).2.le.trans (((Nat.div_pos_iff.1 (b i ▸ (tiles e o).pos j i)).2).trans (O.2.2 i))
    · exact small_mul_zero)
  obtain ⟨q₁, e₁⟩ := op_sc (D.qi F ι) (a.mono fun _ a => ⟨a.1, a.2.1⟩)
  have k₁ := (c.g.hK.int_mem H _ _ θ C B q₁ (a.mono fun _ a => a.2.2) _).2 (c.g.hK.cp_mem H _ (tiles e o).ix 1 B y q)
  have V' := D.val F (c.bk.into _ _ _ V).1
  rw [← e₁] at V'
  obtain ⟨C', hC'⟩ := reg_ht c.st c.std.2.2.2.1 (c.X 0) z (c.Z_finite_nonempty_le.2.2 z hz) (fun i : Fin c.d₀ => rawAuxFunction Φ ^ (i : ℕ)) fun i => pow_mem rawAuxFunction_mem_regular _
  obtain ⟨θ', d', a'⟩ := int_sc (H := fun j => (C' * (n + 1) * (n + 2 + 4 * c.lam) : ℕ) * H j) (ι := ι.mul (c.β.mul o.ix)) (κ := ι.mul (c.Gx.mul o.ix))
    (t := fun j => (1 : Matrix (ι.ι j) (ι.ι j) K) ⊗ₖ via (jH (o.e j)) (D.s j)) (by
    filter_upwards [O, O.log, L₁] with j O g L
    refine (hC' (n * m j)).imp fun N p => ⟨p.1, fun y x => ?_⟩
    rw [kroneckerMap_apply, one_apply, via, D.s_eq]
    split_ifs
    · rw [one_mul]
      refine small_coeff_mul_monomial (D.a_eq _ ▸ p.2 _ _ (deg_mon O.2.2 _ _)) (le_trans ?_ (mul_le_mul_of_nonneg_left L.2 (Nat.cast_nonneg _)))
      exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul_left C' (show n * m j + 1 ≤ (n + 1) * m j by nlinarith [O.1])) g).trans_eq (by ring)
    all_goals simpa using small_mul_zero (K := K) (D := N))
  refine img_low c.g.m θ' _ B c.d_pos (.of_forall fun j => (card_β ι _ j).2) (a'.mono fun _ a => a.2.2)
    (θ' := fun j => (1 : Matrix (ι.ι j) (ι.ι j) K) ⊗ₖ ((d' j)⁻¹ • via (jH (o.e j)) (D.s' j))) ((a'.and (D.hom h)).mono fun j ⟨a, b⟩ => ?_)
    (c.bk.hom _ _ _ _ _ V' V) (c.bk.hom _ _ _ _ _ V V') k₁
  rw [a.2.1, ← kronecker_smul]
  exact ⟨by rw [← mul_kronecker_mul, Matrix.smul_mul, Matrix.mul_smul, b.2.2, smul_inv_smul₀ a.1, one_mul, one_kronecker_one],
    ⟨rfl, _, fun f => by rw [Matrix.smul_mul, Matrix.mul_smul, b.1], rfl⟩, rfl, _, fun f => by rw [Matrix.smul_mul, Matrix.mul_smul, b.2.1], rfl⟩
theorem both_hs (u : IntegralMapPairCondition h) : ∃ C : ℕ, ∀ᶠ j in c.UU, HasEntriesOfHouseLe (C * (c.wt (Rc.pw v 1) j * c.τ j : ℕ)) (both v (𝓞 K) h j) := by
  refine ⟨1 + 2 * (4 * (3 * c.lam)), ?_⟩
  filter_upwards [u, c.eventually_card_entries_mul_le_exp 1, c.N_two] with j u E N x y σ
  change ‖(both v (𝓞 K) h j).map (σ.comp (algebraMap _ K)) x y‖ ≤ _
  rw [both_hom, both, kroneckerMap_apply, pm, mx]
  split_ifs
  · rw [one_mul]
    refine (seminorm_affineActionMatrix_le (normRingSeminorm ℂ) (norm_one (α := ℂ)).le (B := Real.exp (4 * (3 * c.lam) * c.τ j * 2 : ℕ)) (Real.exp_pos _).le (fun a b => le_trans ?_ (two_exp _))
      (mul_le_mul_of_nonneg_right ((mul_one _).symm.trans_le E) (Real.exp_pos _).le) (by rw [← Real.exp_add]; exact Real.one_le_exp (by positivity)) _ _).trans_eq ?_
    · refine (Complex.norm_intCast _).trans_le ?_
      exact_mod_cast ((u false).2 a b).trans (by rw [pow_mul', pow_mul]; exact_mod_cast Nat.pow_le_pow_left N.1 2)
    · rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  · simpa using (Real.exp_pos _).le
theorem both_kron {R R' ν : Type} [CommRing R] [CommRing R'] [DecidableEq ν] (f : R →+* R') (j) :
    (both v R h j ⊗ₖ (1 : Matrix ν ν R)).map f = both v R' h j ⊗ₖ (1 : Matrix ν ν R') := (kron_map f _).trans (congrArg (· ⊗ₖ (1 : Matrix ν ν R')) (both_hom f j))
theorem both_tame (u : IntegralMapPairCondition h) {r} (E : ScalePairCondition (c := c) et r) (ν : ExponentialSizeIndexSets c.b) (L : Le' (c := c) 3 (c.wt (Rc.pw v 1) ·) et) (L' : Le' (c := c) 1 (c.b.H₀ · ^ 2) et) :
    Tame (ι := (FrameProductIndex v).mul ν) (κ := (FrameProductIndex v).mul ν) et fun j => both v ℂ h j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) ℂ) := by
  obtain ⟨C, s⟩ := both_hs (v := v) u
  have := E.low (ι := (FrameProductIndex v).mul ν) (κ := (FrameProductIndex v).mul ν) (fun j => both v (𝓞 K) h j ⊗ₖ 1) (fun j => c.b.H₀ j ^ 2 + C * (c.wt (Rc.pw v 1) j * c.τ j : ℕ))
    (fun _ => le_add_of_nonneg_right (by positivity)) (littleO_of_eventually_le (fun _ => by positivity) (1 + C) ?_)
    ((c.lw.quasiIso_kronecker _ _ (quasiInvertible_both_of_unimodular (v := v) u) (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := ν))).nr (UltrafilterModuleSystem.AreNearMatrices.of_eq (.of_forall fun j => (both_kron _ j).symm))) (s.mono fun _ s => hs_kron s (le_add_of_nonneg_left (sq_nonneg _)))
  · exact this.congr (.of_forall fun j => both_kron ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)) j)
  filter_upwards [L, L', c.τ_pos] with j L L' p
  have p : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 p
  have a := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p (show 2 ≤ 3 by omega)) (Nat.cast_nonneg _)).trans L) (C.cast_nonneg (α := ℝ))
  exact ⟨by push_cast at a ⊢; linarith, lt_of_lt_of_le (by have := c.b.ge j; positivity) L'⟩
theorem both_comm (u : Cen h) (z) (o : BoxSides c.b (Fin n)) : ∀ᶠ j in c.UU, Commute (rd v z o j) (both v ℂ h j ⊗ₖ (1 : Matrix ((c.Gx.mul o.ix).ι j) _ ℂ)) :=
  (u.1.and u.2).mono fun j u => by
  have f : ∀ (S C : Type) [CommRing S] t r i, Commute (Aff.lin ((h i j).map (↑)) : Aff (c.LevelRowIndex j) C S) (tens t r) := fun S C _ t r i => (u.2 S t r i).map Aff.lin
  rw [readingMatrix_eq_sheet]
  refine Commute.mul_left ?_ (by rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul, mul_one, mul_one])
  rw [← sheetMatrix_C_eq_kronecker_one (ι := FrameProductIndex v) (κ := FrameProductIndex v) (both v ℂ h), Commute, SemiconjBy, ← shM_mul, ← shM_mul]
  refine sheetMatrix_congr fun σ => ?_
  rw [both_hom, fl, both, ← mul_kronecker_mul, ← mul_kronecker_mul, ← affineActionMatrix_mul, ← affineActionMatrix_mul, (f ..).eq, permutationMatrix_conj (θ_unit j _) (f ..).eq]
variable (hC : 2 * c.h ≤ c.C) (I : c.WindowInRange v) (T : Thin v e s)
include I T hC
theorem unimodular_action_mem_low_iff (u : IntegralMapPairCondition h) (y) : o₂ c.S e (both v K h) y ∈ Lo s e ↔ y ∈ Lo s e := by
  obtain ⟨Ψ, -⟩ := full_ex' (T.good hC I)
  obtain ⟨C, a⟩ := both_hs (v := v) u
  have q : (fun j => PeriodBoundConeSystems.up ((both v (𝓞 K) h j ⊗ₖ 1) ⊗ₖ 1) : Mat (fun _ => K) (c.SideAuxiliaryType (P v) e) (c.SideAuxiliaryType (P v) e)) = fun j => (both v K h j ⊗ₖ 1) ⊗ₖ 1 :=
    funext fun j => (kron_map _ _).trans (congrArg (· ⊗ₖ (1 : Matrix (e.ix.ι j) (e.ix.ι j) K)) (both_kron _ j))
  have := c.g.hK.int_mem _ (c.SideAuxiliaryType (P v) e) (c.SideAuxiliaryType (P v) e) (fun j => (both v (𝓞 K) h j ⊗ₖ 1) ⊗ₖ 1) C (c.heightBound_admissible (s * c.τ ^ 3))
    ((c.lw.quasiIso_kronecker _ _ (c.lw.quasiIso_kronecker _ _ (quasiInvertible_both_of_unimodular (v := v) u) (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := c.β))) (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := e.ix))).nr (UltrafilterModuleSystem.AreNearMatrices.of_eq (.of_forall fun j => (congrFun q j).symm)))
    ((a.and (T.ge I)).mono fun j a => hs_kron (hs_kron a.1 le_rfl) (mul_le_mul_of_nonneg_left (le_max_of_le_right (Nat.cast_le.2
      (a.2.2.1.trans (Nat.le_mul_of_pos_right _ (pow_pos a.2.2.2 3))))) C.cast_nonneg)) y
  exact and_congr (cst' Ψ _ y (T.good hC I) (quasiInvertible_both_of_unimodular u)).1 ((congrArg (c.S.op · y ∈ _) q).symm.to_iff.trans this)
end Cx

end TranscendenceDegreeOne.E
