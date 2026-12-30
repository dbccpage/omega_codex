import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.ChartsAndReduction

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
  {v : Win c.F} {a : BoxSides c.b c.V} {ι κ ν μ : ExponentialSizeIndexSets c.b} {y : Lt} {x : c.S.X (c.SideAuxiliaryType (P v) a)} {T : Mat c.cov.S (P v) (P v)}
open MumfordTateTateForms.AW WittVector Lg
theorem flat₁ (H : c.Regs) (I : c.WindowInRange v) (G : c.cov.Good a) (D : ChartModuleData a y T) {θ} (R : Rep a (onP v T) θ) : mv a (onP v T) (cn c.S a (M := P v) (run v 0 (2 * k) (c.sg fun _ => y.at _) 0)) =
    cn c.S a (c.S.op (ι := P v) (κ := P v) (ci _ (γZ v)) (run v 0 (2 * k) (c.sg fun _ => y.at _) 0)) := by
  obtain ⟨q, V⟩ := D.val R D.eq (c.bk.const D.Ψ (ind c.S (M := P v) (run v 0 (2 * k) (c.sg fun _ => y.at _) 0)) G)
  have o : vi D.r (fun _ => 1 : Mat _ (P v) (P v)) = fun _ => 1 := funext fun j => (blockMatrixHom _ _).map_one
  rw [op_induced_eq_of_op_eq (t' := fun _ => 1) q (by rw [viaRepresentation_one]; exact q1) fun q _ => ?_, viaRepresentation_one, lw.op_one] at V
  · exact D.full.inj V (c.bk.const _ _ G)
  obtain ⟨p, p'⟩ := quasiIsometry_factors_of_mul q
  rw [(quasiInvertible_via_mul p p').2, o, lw.op_one, viaRepresentation_int_matrix] at *
  refine (congrArg _ (bS_eq (iso_op_copies_of_quasiIso p') (lw.cp_iso _) fun i l => (H.hon v I _ _ (by omega) _ _ (relation_zero_of_eventually_injective at_inj).sm').2.span { ν := _, 𝔞 := D.𝔞, r := D.r } D.G p'
    (eventually_abs_rowForm_le_pow.mono fun j s α => ⟨s _ _, vecMul_zero _, ?_⟩))).trans (op_kroneckerOne_copies p.of_kron1 _ _)
  rw [single_vecMul_eq_row₂, pi_eq_sum_univ' (((D.G j _).a - 1) _)]
  refine sum_mem fun z _ => ?_
  by_cases h : yR c y j z
  · obtain ⟨γ, rfl⟩ := h.ex
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl, funext fun _ => by simp [Rc.sg, Pi.single_apply]⟩)
  · rw [show ((D.G j _).a - 1) _ z = 0 from (congrFun₂ (add_sub_cancel_left _ _) _ _).trans (if_neg fun b => h ⟨b.2.1, b.2.2.2⟩), zero_smul]; exact zero_mem _
variable (c y) in
def sY (j : ℕ) (z : Zz (c.LevelRowIndex j) (c.toRc.Co j)) : ℕ := if yR c y j z.1 then 2 * k else 0
theorem integralJetMatrix_one {V R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] {d : ∀ j, V j → ℕ} (t : HighOrderJetData c.b d) :
    t.integralJetMatrix R (o1 (κ := κ) (μ := κ) ι fun _ => 1) = fun _ => 1 := by rw [HighOrderJetData.integralJetMatrix, viaRepresentation_one, ci_one]
section
variable {𝔞 : ℕ → Type} [∀ j, CommRing (𝔞 j)] {C : ℕ} (t : HighOrderJetData c.b (eu v C)) (r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν) {m : ∀ j, ℕ → LetterRow g δ → LetterRow g δ → 𝔞 j}
theorem ρ_C (j b) : t.ρ r j (MvPolynomial.C b) = r j b ⊗ₖ 1 := Matrix.ext fun y x => by
  rw [HighOrderJetData.ρ_apply, J_C, Matrix.smul_apply, kronecker_apply, one_apply, one_apply]
  by_cases e : y.2 = x.2
  · rw [if_pos e, if_pos e, smul_eq_mul, mul_one, mul_one]
  · rw [if_neg e, if_neg e, smul_eq_mul, mul_zero, map_zero, mul_zero]; rfl
abbrev ChartAuxType (c : Cx A Φ K l k δ Ax) (C : ℕ) (𝔞 : ℕ → Type) [∀ j, CommRing (𝔞 j)] (j : ℕ) := MvPolynomial (Lg.WittShearVariables (Zz (c.LevelRowIndex j) (c.toRc.Co j)) (2 * k) C) (𝔞 j)
variable (v y C 𝔞) in
def ωu (j : ℕ) : c.LevelAffineMap j (Wt v j (ChartAuxType c C 𝔞 j)) := Aff.map (WittVector.map (MvPolynomial.map (Int.castRingHom _))) (mkA (un (v j).p.1 (2 * k) C (sY c y j)))
variable (v y C m) in
def uu : GroupElementFamily₂ c (ChartAuxType c C 𝔞) := fun j i => .lin ((1 + arr y y (m j i)).map MvPolynomial.C) * gh v (ωu v y 𝔞 C j) i * .lin ((1 + arr y y (m j i))⁻¹.map MvPolynomial.C)
theorem inv_C {L R σ : Type} [Fintype L] [DecidableEq L] [CommRing R] {G : Matrix L L R} (u : IsUnit G) : G.map (MvPolynomial.C (σ := σ)) * G⁻¹.map MvPolynomial.C = 1 := by
  rw [← Matrix.map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), Matrix.map_one _ (map_zero _) (map_one _)]
theorem tau_conj {j} {R : Type} [CommRing R] (h : c.LevelAffineMap j (Wt v j R)) {G G' : ℕ → Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) R} (i : ∀ b < 2 * k, G' b * G b = 1) :
    tauM v j h * (gamM v j R * affM v j fun b => .lin (G b)) = (gamM v j R * affM v j fun b => .lin (G b)) * affM v j fun b => .lin (G b) * gh v h b * .lin (G' b) := by
  rw [← Matrix.mul_assoc, tauM_gamM, Matrix.mul_assoc, Matrix.mul_assoc, ← affM_mul, ← affM_mul]
  exact congrArg (fun s => gamM v j R * s) (affM_congr v j fun b l => by rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, ← map_mul Aff.lin (G' b), i b l, map_one, mul_one])
theorem eq_of_isUnit_one_add {j} (i : ∀ i < 2 * k, IsUnit (1 + arr (J := c.J j) y y (m j i))) {T} (e : T = ta v (γZ v) fun j i => .lin (1 + arr y y (m j i))) :
    ext (o1 (κ := P v) (μ := P v) c.Fx (tu v C (sY c y))) (o1 c.Fx T) j = ml (ext (o1 c.Fx fun _ => 1) (o1 c.Fx T)) (o1 c.Fx (aM v (uu v y C m))) j := by
  have : (T j).map MvPolynomial.C = gamM v j (ChartAuxType c C 𝔞 j) * affM v j fun i => .lin ((1 + arr y y (m j i)).map MvPolynomial.C) :=
    (one_smul _ _).symm.trans ((congrArg (· • _) (map_one _)).symm.trans ((map_smul_gamma_mul_affine (v := v) MvPolynomial.C 1 fun _ _ => rfl).trans (by rw [one_smul, e]))) |>.symm
  simp only [ext, ml, o1, aM, kron_hom, ← mul_kronecker_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  rw [this, tauM_map]
  exact congrArg (fun s => _ ⊗ₖ s) (tau_conj _ fun b l => mul_eq_one_comm.1 (inv_C (i b l)))
theorem cm_r (j a b) : Commute (r j a) (r j b) := (Commute.all _ _).map (r j)
theorem nilpotent_case_of_eventually_isUnit_one_add {ρ : MatrixRingHomFamily (ChartAuxType c C 𝔞) (ConstantFieldFamily K) ν} (hρ : ∀ j y, ρ j (X y ^ t.n j y) = 0) (I : c.WindowInRange v) (ht : ∀ j i, t.n j i = (c.τ j + 1) * (eu v C j i + 1)) (i : ∀ᶠ j in c.UU, ∀ i < 2 * k, IsUnit (1 + arr (J := c.J j) y y (m j i))) :
    Nil y ρ (uu v y C m) 2 := by
  filter_upwards [i, I.bd, IsSmallAgainst.pow c.τ_top one_lt_two (C * (C + 1) * 2 ^ (2 * k) + 1), c.Q_top.eventually_gt_atTop 0] with j i b e p r l z s
  have o := (v j).p.2.pos
  refine nil_ker _ (y := fun i : Fin C => X (.inr i) ^ pw v r j) (t := (c.τ j + 1) * (C + 1) * pw v (2 * k - 1 - r) j) (fun i => ?_) (((isBlock_one_add_arrowMatrix _).map _).conj (inv_C (i r l)) (fun z s => ?_) z s) ?_
  · obtain ⟨w, e⟩ := Nat.exists_eq_add_of_le (show t.n j (.inr i) ≤ pw v r j * ((c.τ j + 1) * (C + 1) * pw v (2 * k - 1 - r) j) by
      rw [ht, mul_left_comm, ← pow_add, Nat.add_sub_cancel' (by omega), mul_assoc, add_one_mul C]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (pow_pos o _) _))
    rw [← pow_mul, e, pow_add, map_mul, hρ, zero_mul]
  · simp only [gh, ωu, affineCoordinate_map, affine_component_mk, gh_map, un, sY, if_pos s, map_add, ghostComponent_wittVar_eq_zero _ l, map_zero, zero_add, map_sum, map_mul, map_teichmuller, ghostComponent_teichmuller, map_pow, map_X]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · have b : pw v (2 * k - 1 - r) j ≤ 2 ^ (2 * k) * c.Q j ^ (2 * k - 1 - r) := (Nat.pow_le_pow_left b.1.2 _).trans (by rw [mul_pow]; gcongr <;> omega)
    rw [Fintype.card_fin]
    calc _ ≤ C * ((c.τ j + 1) * (C + 1) * (2 ^ (2 * k) * c.Q j ^ (2 * k - 1 - r))) := by gcongr
      _ = c.Q j ^ (2 * k - 1 - r) * (C * (C + 1) * 2 ^ (2 * k) * (c.τ j ^ 1 + 1)) := by ring
      _ < _ := by gcongr; exact lt_of_lt_of_le (by gcongr; omega) e
end
theorem nil_K (J : c.Jets) (I : c.WindowInRange v) (D : ChartModuleData a y T) {θ} (R : Rep a (onP v T) θ) (f : Fam a x) (h : SecondCarrierLaw y x) {C} (t : HighOrderJetData c.b (eu v C)) (ht : ∀ j i, t.n j i = (c.τ j + 1) * (eu v C j i + 1)) :
    o₂ c.S a (t.integralJetMatrix _ (o1 (κ := P v) (μ := P v) c.Fx (tu v C (sY c y)))) (wA _ _ (mv a (onP v T) x)) = wA _ _ (mv a (onP v T) x) := by
  obtain ⟨z, V⟩ := D.full.ex f
  obtain ⟨q, V'⟩ := D.val R D.eq V
  have p : c.S.AsymptoticMatrixCondition (t.integralJetMatrix _ (o1 (κ := P v) (μ := P v) c.Fx (tu v C (sY c y)))) := qU (.of_forall (isUnit_jet_of_constantCoeff_eq_one t (chart_matrix_one C _)))
  have := (jets_related_of_op_eq (z := z) (θ' := o1 c.Fx fun _ => 1) q p (by rw [integralJetMatrix_one]; exact q1) fun q₁ q₂ => ?_).2
  · rw [integralJetMatrix_one] at this
    exact ((val_iff J (val_w V') p q1).2 (fun _ _ _ _ => D.full.inj) this).trans (o₂_one _)
  obtain ⟨q₃, E⟩ := qC (θ' := vi (t.ρ D.r) (ml (ext (o1 c.Fx fun _ => 1) (o1 c.Fx (ta v (γZ v) D.G))) (o1 c.Fx (aM v (uu v y C D.m))))) q₁ (D.unit.mono fun j i => by rw [vi, vi, eq_of_isUnit_one_add i rfl])
  have d : ∀ j b, D.r j (D.φ j b) = D.Ψ.ψ j b := fun j b => by rw [D.ψ_eq]; rfl
  let Ψ : c.cov.CoverModuleFamily ((c.β.mul a.ix).mul t.ix) := ⟨fun j => (t.ρ D.r j).comp (MvPolynomial.C.comp (D.φ j)), fun j b => (ρ_C t D.r j _).trans (by
    rw [d, D.Ψ.lin, smul_kronecker, one_kronecker_one])⟩
  rw [← E, (quasiInvertible_via_mul q₂ (quasiIsometry_factors_of_mul q₃).2).2]
  exact congrArg _ (h _ _ _ _ _ ⟨Ψ, c.bk.dup D.Ψ Ψ x z (fun j b => (ρ_C t D.r j _).trans (by rw [d])) V, fun j _ _ => cm_r (t.ρ D.r) j _ _⟩ (quasiIsometry_factors_of_mul q₃).2 (nilpotent_case_of_eventually_isUnit_one_add t (HighOrderJetData.ρ_nil t) I ht D.unit))
theorem key (J : c.Jets) (al : Alg v) (N : SplitPointsProperty v a) (p : CarrierPropertyBundle x) (h : IsGhostChartMultiple v a y T) (τ : Type) [Fintype τ] (d : τ → ℕ) (W u) (b : HullContext.DepthCondition k d) (n : New v (Base (c := c)) W)
    (r : ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v u) θ) : 0 ≤ ip (tb v a u (dq v a T x)) (wid (NodeModuleSystem v) a (nb v a d W)) := by
  obtain ⟨D⟩ := nonempty_chartData₂ p.fam.1 h
  obtain ⟨θ, R⟩ := h.1
  obtain ⟨⟨_, R'⟩, e⟩ := reduction_move_of_representsInCoordinates r ((R.fam p.fam.1).2 p.fam)
  have z := (o1_mul (ι := c.Fx) (κ := P v) (μ := P v) (fun j => tauM v j (u j)) T).symm
  rw [dq, e, ← R'.mv_mul R p.fam]
  exact (N _ ((congrArg (fun t => Sp v a (mv a t x)) z).mpr (D.sp J al p ((R'.mul R).congr (.of_forall (congrFun z))) (D.tw u)))).1 τ d W b n
theorem reduction_comm_auxMap (x : c.S.X ((ι.mul c.β).mul a.ix)) : c.red v (wA c.S μ x) = wA (NodeModuleSystem v) μ (c.red v x) :=
  reduction_matrixOfMap (ι := (ι.mul c.β).mul a.ix) (ν := μ) (κ := ((ι.mul μ).mul c.β).mul a.ix) (fun _ => eA _ _ _ _) 1 x
theorem atom_one_eq : Cx.letterAtom v 1 y = run v 0 (2 * k) (c.sg fun _ => y.at _) 0 := by
  rw [Cx.letterAtom]; congr 1; exact funext₃ fun _ _ _ => by simp [letterCount₂, Nat.mod_one]
theorem exists_datum_on_cyclic_copy (J : c.Jets) (I : c.WindowInRange v) (D : ChartModuleData a y T) {θ} (R : Rep a (onP v T) θ) (p : Fam a x) (f : SecondCarrierLaw y x) {ψ} {w : Mat (kq v) ν μ} (q : (NodeModuleSystem v).AsymptoticMatrixCondition (cy a ψ (FrameProductIndex v) w)) (C) :
    ∃ τ : HighOrderJetData c.b (eu v C), τ.JetsToModulesProperty ((NodeModuleSystem v).op (cy a ψ _ w) ((NodeModuleSystem v).cp 1 (dq v a T x))) (o1 (κ := P v) (μ := P v) c.Fx (tu v C (sY c y))) (o1 c.Fx fun _ => 1) := by
  obtain ⟨τ, ht⟩ := exists_highOrderJetData (c := c) (eu v C) (2 * k + 3) (card_wittVariables_small C) (((wt_lt I).and (I.wt.and (c.Q_top.eventually_gt_atTop C))).mono fun j a i => by
    cases i
    · exact (Nat.mul_lt_mul_of_le_of_lt a.1.2.2 ((a.2.1.2.trans a.2.1.1.symm).trans_lt a.1.1) (by omega)).trans_eq (pow_succ' _ _).symm
    · exact (Nat.mul_le_mul a.2.2.le a.1.2.1).trans_lt ((pow_succ' _ _).symm.trans_lt (Nat.pow_lt_pow_right a.1.2.2 (by omega))))
  have p' : (NodeModuleSystem v).AsymptoticMatrixCondition (τ.integralJetMatrix _ (o1 (κ := P v) (μ := P v) c.Fx (tu v C (sY c y)))) := qU (.of_forall (isUnit_jet_of_constantCoeff_eq_one τ (chart_matrix_one C _)))
  have n := congrArg (c.red v) (nil_K J I D R p f τ ht)
  change c.red v (c.S.op (k1 _ (k1 _ _)) _) = _ at n
  rw [← intCast_kroneckerOne, ← intCast_kroneckerOne, red_ci (by rw [intCast_kroneckerOne, intCast_kroneckerOne]; exact qk (qk p')), intCast_kroneckerOne, intCast_kroneckerOne, reduction_comm_auxMap] at n
  refine ⟨τ, ⟨p', by rw [integralJetMatrix_one]; exact q1⟩, (cyclic_copy_fixed_of_fixed q p' n).trans ?_⟩
  rw [integralJetMatrix_one, k1_one, lw.op_one]; rfl
theorem nil_q (J : c.Jets) (I : c.WindowInRange v) {a₀ q} (L : Lift v a a₀ q) (D : ChartModuleData a y T) {θ} (R : Rep a (onP v T) θ) (p : Fam a x) (f : SecondCarrierLaw y x) (st : St (NodeModuleSystem v) (ρq v) a (pmM (P v) fun _ => Keeps y) (dq v a T x))
    (o : c.CommutativeCoefficients₂ (c.pl v).K) (μ : ExponentialSizeIndexSets c.b) (ψ) (w : Mat _ o.ν μ) (C : ℕ) (ε : ∀ j, Fin C → o.𝔞 j) (u : ∀ j, c.LevelAffineMap j (Wt v j (o.𝔞 j))) (t : Mat _ ((FrameProductIndex v).mul o.ν) ((FrameProductIndex v).mul o.ν))
    (i : IsInducedFromFullModule (NodeModuleSystem v) (ρq v) a ψ w) (b : (NodeModuleSystem v).AsymptoticMatrixCondition t) (d : ∀ᶠ j in c.UU, (∀ f x, Commute (o.r j x) (ψ j f)) ∧ (∀ i, ε j i ^ (C * qK v j) = 0) ∧
      t j = thr (o.r j) ((1 : Matrix (c.Fx.ι j) (c.Fx.ι j) (o.𝔞 j)) ⊗ₖ tauM v j (u j)) ∧ ∀ α : y.σ g δ, (u j).a (y.at _ α) = Pi.single (y.at _ α) 1 ∧
        ∀ s, (u j).b (y.at _ α) s ∈ Ideal.span (Set.range fun i => WittVector.teichmuller _ (ε j i))) :
    (NodeModuleSystem v).op t ((NodeModuleSystem v).op (cy a ψ _ w) ((NodeModuleSystem v).cp 1 (dq v a T x))) = (NodeModuleSystem v).op (cy a ψ _ w) ((NodeModuleSystem v).cp 1 (dq v a T x)) := by
  obtain ⟨q, i⟩ := L.mod a _ _ _ _ ψ w p.1 i
  haveI : ∀ j, Nonempty (MvPolynomial (WittShearVariables (Zz (c.LevelRowIndex j) (c.toRc.Co j)) (2 * k) C) ℤ →+* o.𝔞 j) := fun j => ⟨(Int.castRingHom _).comp constantCoeff⟩
  obtain ⟨φ, e⟩ := eventually_exists_choice (d.mono fun j d => universalTau_spec (ε := ε j) (h := u j) (s := sY c y) fun ⟨z, z'⟩ => by
    by_cases s : yR c y j z
    · obtain ⟨α, rfl⟩ := s.ex
      refine Ideal.mem_sup_right ?_
      cases z'; exacts [by simp [(d.2.2.2 α).1, one_apply, Pi.single_apply, eq_comm], (d.2.2.2 α).2 _]
    · exact Ideal.mem_sup_left (mem_verschiebungIdeal_iff.2 fun _ l => by simp [sY, s] at l))
  obtain ⟨b', E⟩ := qC (S := NodeModuleSystem v) (θ' := vi (fun j => (o.r j).comp (φ j)) (o1 (κ := P v) (μ := P v) c.Fx (tu v C (sY c y)))) b ((d.and e).mono fun j d => by rw [o1_map, d.1.2.2.1, d.2.1]; rfl)
  obtain ⟨τ, rv⟩ := exists_datum_on_cyclic_copy J I D R p f q C
  replace i := i _ _ st rfl
  generalize (NodeModuleSystem v).op (cy a ψ _ w) _ = z at i rv ⊢
  have m : IsModuleOverImage (S := NodeModuleSystem v) (ι := FrameProductIndex v) o.r z := il.mono _ _ _ _ i (d.mono fun j d _ ⟨b, r, e⟩ =>
    Submodule.subset_span ⟨b, 1, ⟨1, isUnit_one, keeps_one, by rw [pm_one, one_kronecker_one]⟩, _, fun f => d.1 f r, e.symm⟩)
  have := spec rv (IsModuleOverImage.comp m φ) b' (by rw [viaRepresentation_one]; exact q1) ((d.and e).mono fun j d i => by
    cases i
    · exact .inl fun y x => ⟨degreeOf_one_kronecker_le (degreeOf_universalTau_le · · _) y x, degreeOf_one_kronecker_le (fun y x => by dsimp only; rw [one_apply]; split_ifs <;> simp) y x⟩
    · exact .inr (by rw [RingHom.comp_apply, map_pow, d.2.2]; exact (congrArg (o.r j) (d.1.2.1 _)).trans (map_zero _)))
  rw [viaRepresentation_one, lw.op_one] at this
  exact (congrFun E z).symm.trans this
theorem deep (J : c.Jets) (H : c.Regs) (I : c.WindowInRange v) (Gh : ∀ (σ : Type) [Fintype σ] (e : c.Fm σ) f, c.Sm' e f → Ind (c := c.toRc) (fun j => (v j).p) e → GhS v e f) {a₀ q} (L : Lift v a a₀ q)
    (N : SplitPointsProperty v a) (p : CarrierPropertyBundle x) (f : SecondCarrierLaw y x) (m : ∀ h : ∀ j, ΓK c y j, FX x (pK h)) (h : IsGhostChartMultiple v a y T) : Deep v a y T (dq v a T x) := by
  have G := p.fam.1
  have al := (H.alg v I).1
  obtain ⟨D⟩ := nonempty_chartData₂ G h
  obtain ⟨θ, R⟩ := h.1
  have s := D.sp J al p R D.eq
  have st : St (NodeModuleSystem v) (ρq v) a (pmM (P v) fun _ => Keeps y) (dq v a T x) := by
    convert (L.st a G).2 _ (ΓK c y) _ ((R.fam G).2 p.fam) fun h => kroneckerOne_apply_move_eq J (m h) (quasiIsometry_group_matrix h) R p.fam using 1
    exact funext fun j => Set.ext fun t => exists_congr fun u => and_congr_right fun b => and_congr_left' ⟨fun d => ⟨b.unit, d, rfl⟩, fun ⟨_, d, e⟩ => e ▸ d⟩
    rfl
  refine ⟨⟨?_, fun x b => (congrArg _ (flat₂ J R b)).trans (reduction_matrixOfMap (ι := c.SideAuxiliaryType (one c.b) a) (ν := P v) (κ := c.SideAuxiliaryType (P v) a)
    (fun _ => (eA _ _ _ _).trans (((e1 _ _).prodCongr (.refl _)).prodCongr (.refl _))) 1 x)⟩, ⟨st, ((c.g.r.hD v).tw _ _ 1 _ (fun _ _ _ _ => rfl) s.2.1).symm.trans (congrArg _ s.2.1),
    fun r b => (c.g.toGlobalLocalConeSystem.reduce_rename₂ _ _ _ _).symm.trans (congrArg _ (s.2.2.1 r b))⟩, nil_q J I L D R p.fam f st, fun σ _ d ρ b i => ⟨(N _ s).2 σ d ρ b i, fun τ _ d' W u b' n r => ?_⟩⟩
  · rw [dq, atom_one_eq, flat₁ H I G D R, reduction_extendPoint, ci_γ]
    exact congrArg _ ((Gh _ _ _ (relation_zero_of_eventually_injective at_inj).sm' (independent_rowForm at_inj)).run 0 _ (by omega))
  · rintro _ (rfl | rfl)
    · exact key J al N p h τ d' W u b' n r
    · have := key J al N (carrier_condition_of_injective_letters H I G i d) (chart_of_good_cover (y := y) al G).1 τ d' W u b' n r
      rw [dq, (chart_of_good_cover (y := y) al G).2, reduction_extendPoint] at this
      exact this.trans_eq (congrArg (fun z => ip (tb v a u (cn (NodeModuleSystem v) a z)) _) ((Gh _ _ _ (relation_zero_of_eventually_injective i).sm' (independent_rowForm i)).wd 0 d fun α => (zero_add _).trans_le (b α)))
end De
open De
theorem deep_of (o : All De.OmU) (j : JetProperty) (t : BasicLawsStatement) (r : PartsDef34) (s : NodeLiftStatement) (w : SplitPointsStatement) : DeepLevelStatement := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [o k A dg 𝒮 𝒮₁, j k A dg 𝒮 𝒮₁, t k A dg 𝒮 𝒮₁, r k A dg 𝒮 𝒮₁, s k A dg 𝒮 𝒮₁, w k A dg 𝒮 𝒮₁, eventually_ge_atTop 5]
    with C o j t r s w L _ _ _ _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅
  replace r := r _ _ _ c.toRc e₁ e₂ e₃ e₄
  replace j := j _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅
  filter_upwards [r.gh, Rc.most_in, (s _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅).1, w _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ r] with v G I s w d a a₀ q e _ M N y T x₀ x h _ b l l' _ f u i
  obtain ⟨p, p', p''⟩ := carrier_condition_of_thin r I j (o _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅) (e₄ ▸ e₅) (e₄ ▸ L) b l l' (t _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v I e _ M b l') f u
    (c.good a ((h.and (c.τ_sc 3 (i := 1) (by omega)).lt).mono fun j h i => (h.2.le.trans (h.1 _).2.2.1).trans
      ((Nat.le_mul_of_pos_left _ (pow_pos (v j).p.2.pos _)).trans_eq (h.1 _).2.1.symm)))
  exact deep j r I G (s d a a₀ q h) (w d a a₀ q h) p p' p'' i

end TranscendenceDegreeOne.E
