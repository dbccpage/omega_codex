import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.ThinMapCone
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseOverField.RowAtoms
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsAndExchanges

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Tf
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx)
open JetTheory (NameSampleSpace Ren nm)
open MumfordTateTateForms.AW (VI)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {j : ℕ}
  {s : c.NodeClassWithJet} {W : Set Ax} {m m' h H : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {N : c.PartialDegreeName c.V c.σU} {i : ℕ} {D₀ : NodeJetData Φ K s.z} {𝒥 : BranchDataOverField r i D₀} {T D a a₀ q} (ς : Sc 𝒥 v T D a a₀ q)
theorem blockMatrix_const_kronecker_one {ι β R : Type} [CommRing R] [DecidableEq β] {p a : Ax → ℕ} {o : Fin n → ℕ} (t : Matrix ι ι R) :
    bm p a o (fun _ => t.map (MvPolynomial.C.comp MvPowerSeries.C) ⊗ₖ (1 : Matrix β β _)) = t ⊗ₖ 1 := by
  have e : ∀ x : R, jetMatrixRepresentation p o (.C (.C x)) = x • 1 := fun x => by rw [jetRep_C, jetHom_C, kronecker_smul, one_kronecker_one]
  ext ⟨y, y', y'', s⟩ ⟨x, x', x'', s'⟩
  by_cases u : s = s' <;> by_cases w : y' = x' <;> simp [bm, u, w, e, Matrix.one_apply]
theorem datumMatrix_kronecker_intertwine {P R : Type} [CommRing R] [Fintype P] (D : c.NodeFrameData j R) {τ τ' σ : Matrix P P (Aj Ax n R)} (e : τ * σ = σ * τ') :
    sI D τ * ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ σ) ⊗ₖ (1 : Matrix (c.β.ι j) _ _) = ((1 : Matrix (c.Fx.ι j) _ _) ⊗ₖ σ) ⊗ₖ (1 : Matrix (c.β.ι j) _ _) * sI D τ' := by
  ext1 y x
  have := congrArg (MvPolynomial.C (D.e ((c.eF j x.1.1)⁻¹ * c.eF j y.1.1) y.2 x.2) * · y.1.2 x.1.2)
    (show (if br x.2 then τ else 1) * σ = σ * (if br x.2 then τ' else 1) by split_ifs; exacts [e, by simp])
  simp only [Matrix.mul_apply, Finset.mul_sum] at this
  simp only [sI, Matrix.mul_apply, sum_prod_type, kroneckerMap_apply, Matrix.one_apply (n := c.Fx.ι j), Matrix.one_apply (n := c.β.ι j), mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, mul_assoc, this, mul_left_comm (σ _ _)]
variable (c) in
def sh (i j : ℕ) : c.LevelRowIndex j ≃ c.LevelRowIndex j := (Equiv.refl _).prodCongr (.addRight (Fin.ofNat _ (i * card (c.V → Fin (2 * k)))))
theorem sh_rw (i x) : sh c i j (rw 0 j x) = rw i j x := Prod.ext rfl (Fin.ext (by simp [sh, rw, Fin.val_add, add_comm]))
variable (v) in
abbrev σP (i : ℕ) : Mat (fun j => (v j).k) (FrameProductIndex v) (FrameProductIndex v) := o1 c.Fx (κ := P v) (μ := P v) fun j => tq v j (.lin (mx (v j).k (sh c i j))ᵀ)
theorem q_σ (i) : (NodeModuleSystem v).AsymptoticMatrixCondition (σP v i) := lw.quasiIso_kronecker _ _ q1 (qU (.of_forall fun j => affM_unit v j (Pi.isUnit_iff.2 fun _ =>
  (IsUnit.of_mul_eq_one _ (NodeJetData.mxT (sh c i j).injective)).map Aff.lin)))
def copyConfiguration (i' : ℕ) (h : ∀ᶠ j in c.UU, ∀ x, ς.π j (rw i' j x) = some x) : Sc 𝒥 v T D a a₀ q :=
  { ς with π := fun j x => ς.π j (sh c i' j x)
           ok := let ⟨a, b, c, d, e, f, g, i, l, m⟩ := ς.ok; ⟨a, b, c, d, e, f, g, i, l, (h.and m).mono fun j h => ⟨fun x => by rw [sh_rw, h.1], h.2.2⟩⟩ }
variable (q₁ : (NodeModuleSystem v).AsymptoticMatrixCondition (xi ς.Dk ς.p ς.o r.a (FrameProductIndex v) a)) (q₂ : ∀ τ, (∀ j t, IsUnit (τ j t)) → (NodeModuleSystem v).AsymptoticMatrixCondition (sM ς.Dk ς.p ς.o r.a (M := P v) τ))
include q₁ in
theorem xi_move_eq_op (i' z) : ς.Ξ (sw v a i' z) = (NodeModuleSystem v).op (k1 _ (σP v i')) (ς.Ξ z) := sq q₁ (qk (qk (q_σ i'))) (qk (q_σ i')) q₁ (nrE (.of_forall fun j => by
  generalize σP v i' = t
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ((y.1, x.1.2), x.2) (fun z _ e => ?_) (by simp), Finset.sum_eq_single (x.1.1, y.2) (fun z _ e => ?_) (by simp)]
  · simp [xi, mul_comm]
  · by_cases u : z.1 = x.1.1
    · simp [one_apply_ne fun a : y.2 = z.2 => e (Prod.ext u a.symm)]
    · simp [xi, u]
  · by_cases u : y.1 = z.1.1
    · by_cases w : z.2 = x.2
      · simp [one_apply_ne fun a : z.1.2 = x.1.2 => e (Prod.ext (Prod.ext u.symm a) w)]
      · simp [one_apply_ne w]
    · simp [xi, u])) z
theorem gr_σ (i') {ρ} (f : ρ = ρB ς.p ς.o r N i (FrameProductIndex v)) (b : IsConstantOnFibres (dB ς.p ς.o r.a (FrameProductIndex v)) ρ) (z) :
    (NodeModuleSystem v).gr (dB ς.p ς.o r.a _) ρ ((NodeModuleSystem v).op (k1 _ (σP v i')) z) = (NodeModuleSystem v).op (k1 _ (σP v i')) ((NodeModuleSystem v).gr (dB ς.p ς.o r.a _) ρ z) :=
  have e : ∀ j y x, k1 (BranchTransferAuxiliary ς.p ς.o r.a) (σP v i') j y x ≠ 0 → y.2 = x.2 := fun j y x h => by_contra fun n => h (by simp [one_apply_ne n])
  lw.gr_op _ _ _ _ _ _ b b (qk (q_σ i')) (.of_forall fun j => ⟨fun y x => by
    by_cases h : k1 (BranchTransferAuxiliary ς.p ς.o r.a) (σP v i') j y x = 0
    · simp only [h, ne_eq, not_true, false_imp_iff, ite_self, and_self, implies_true]
    · simp only [dB, e j y x h, le_refl, lt_irrefl, false_imp_iff, implies_true, if_true, and_self], fun y x h => by
    simp only [f, ρB, e j y x h]⟩) z
include q₂
theorem move_swap₂ (i' h z) : ς.mv N ((NodeModuleSystem v).op (k1 _ (σP v i')) z) = (NodeModuleSystem v).op (k1 _ (σP v i')) ((copyConfiguration ς i' h).mv N z) :=
  (congrArg _ (gr_σ ς i' rfl fb z)).trans (sq (q₂ _ (τ_unit ς)) (qk (q_σ i')) (qk (q_σ i'))
    (q₂ _ (τ_unit (copyConfiguration ς i' h))) (nrE (.of_forall fun j => by
      have := blockMatrix_const_kronecker_one (β := c.β.ι j) (p := ς.p.e j) (a := r.a.e j) (o := ς.o.e j) (σP v i' j)
      rw [kron_hom, Matrix.map_one _ (map_zero _) (map_one _)] at this
      beta_reduce at this
      rw [tq, affM_map] at this
      simp only [lin_map, transpose_map, MumfordTateTateForms.N.map_functionMatrix] at this
      rw [← Xs.tau_perm, lin_map, transpose_map, MumfordTateTateForms.N.map_functionMatrix] at this
      rw [sheetMatrix_eq, sheetMatrix_eq, show k1 (BranchTransferAuxiliary ς.p ς.o r.a) (σP v i') j = _ by convert this.symm, localBlockMatrix_mul, localBlockMatrix_mul]
      refine congrArg _ (funext fun t => datumMatrix_kronecker_intertwine (P := (P v).ι j) _ ?_)
      rw [Sc.τ, Sc.τ, ← tauM_mul, ← tauM_mul]
      exact congrArg _ (Aff.ext (by simp) (Matrix.ext fun x y => by simp [Aff.lin, Matrix.mul_apply, mx, copyConfiguration])))) _)
include q₁
theorem exists_isometry_following_move : ∃ (𝒟 : Set _) (f : _ → _), IsClosedUnderAddSmul 𝒟 ∧ IsClosed 𝒟 ∧ IsoOn 𝒟 f ∧ (∀ z, z ∈ 𝒟 ↔ (NodeModuleSystem v).gr (dB ς.p ς.o r.a _) 1 (ς.Ξ z) = ς.Ξ z) ∧ ∀ z, ς.Ξ (f z) = ς.mv N (ς.Ξ z) := by
  obtain ⟨I, S⟩ := lw.op_iso _ q₁
  choose f e using fun z => S (ς.mv N (ς.Ξ z))
  obtain ⟨C, G⟩ := lw.gr_tw (S := NodeModuleSystem v) _ _ (fb (p := ς.p) (o := ς.o) (r := r) (N := N) (i := i) (ι := FrameProductIndex v))
  have J := (lw.op_iso (S := NodeModuleSystem v) _ (q₂ _ (τ_unit ς))).1
  refine ⟨ς.Ξ ⁻¹' {x | (NodeModuleSystem v).gr (dB ς.p ς.o r.a _) 1 x = x}, f, ⟨?_, fun t x b => ?_, fun x b y b' => ?_⟩, isClosed_eq ((lw.gr_lip _ _).1.continuous.comp I.1.continuous) I.1.continuous,
    ⟨fun t x b => I.1.injective ?_, fun x b y b' => ⟨?_, I.1.injective ?_⟩⟩, fun _ => .rfl, e⟩
  · exact Set.mem_preimage.2 ((show ς.Ξ 0 = 0 from I.zero) ▸ C.1)
  · exact Set.mem_preimage.2 ((show ς.Ξ _ = _ from I.2.1 t x) ▸ C.2.1 t _ b)
  · exact Set.mem_preimage.2 ((show ς.Ξ _ = _ from I.2.2 x y) ▸ C.2.2 _ b _ b')
  · rw [I.2.1, e, e, show ς.Ξ _ = _ from I.2.1 t x]; exact (congrArg _ (G.1 t _ b)).trans (J.2.1 _ _)
  · rw [← I.dist_eq, e, e]; exact (J.dist_eq _ _).trans ((G.2 _ b _ b').1.trans (I.dist_eq _ _))
  · rw [I.2.2, e, e, e, show ς.Ξ _ = _ from I.2.2 x y]; exact (congrArg _ (G.2 _ b _ b').2).trans (J.2.2 _ _)
end Tf
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG Tf De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
set_option backward.isDefEq.respectTransparency false
def NilpotentRowMapsKeepValues : Prop := All fun c => ∀ v e s M N y (x : c.S.X (c.SideAuxiliaryType (P v) e)) e' (x' : c.S.X (c.SideAuxiliaryType (P v) e')), c.WindowInRange v → Thin v e s → Le' (c := c) 8 (s ·) (M ·) →
  Le' (c := c) 0 (M ·) (c.Q · ^ c.lam) → Car s M (E.Cx.letterAtom v N y) x → E.Cx.Up x x' → c.cov.Good e' → E.Cx.Fam e' x' ∧ De.SecondCarrierLaw y x'
theorem fnStmt (t : BasicLawsStatement) (r : PartsDef34) : NilpotentRowMapsKeepValues := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [omU k A dg 𝒮 𝒮₁, jetProperty_holds k A dg 𝒮 𝒮₁, t k A dg 𝒮 𝒮₁, r k A dg 𝒮 𝒮₁, eventually_ge_atTop 5]
    with C o j t r L _ _ _ _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v e _ M N y x e' x' I b l l' f u G
  obtain ⟨p, p', -⟩ := carrier_condition_of_thin (r _ _ _ c.toRc e₁ e₂ e₃ e₄) I (j _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅) (o _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅) (e₄ ▸ e₅) (e₄ ▸ L) b l l'
    (t _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v I e _ M b l') f u G
  exact ⟨p.fam, p'⟩
theorem auxiliary_proposition_of (f : NilpotentRowMapsKeepValues) (d : DeepLevelStatement) (t : ThinMapOnBranches) (o : StablePointsAreSplitModules) : BranchTransferSixthStatement := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [f k A dg 𝒮 𝒮₁, d k A dg 𝒮 𝒮₁, t k A dg 𝒮 𝒮₁, o k A dg 𝒮 𝒮₁] with C f d t o _ _ _ _ _ _ _ δ _ _ _ c e₁ e₂ e₃ e₄ e₅ _ _ N e g₁ g₂ g₃ g₄ s W m m' h r i D₀ 𝒥 H z a₀ y₀ g
  filter_upwards [d _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅, o _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e g₁ g₂ g₃ g₄ s W m m' h r i D₀ 𝒥 H z a₀ y₀ g]
    with v d o T D a q ς e' u M N' x₀ x η b l l' w p p' n
  obtain ⟨I, dg, hi, -, -, so, ch, -⟩ := ς.ok
  obtain ⟨o₁, o₂, o₃⟩ := o T D a q ς
  obtain ⟨d₁, -, d₂⟩ := (d dg a a₀ q e' u M N' _ T x₀ x hi ⟨by simp, by dsimp only; omega⟩ b l l' w p p' ch).st
  obtain ⟨f₁, f₂⟩ := f _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v e' u M N' _ x₀ a x I b l l' p p' (good hi)
  obtain ⟨Ψ, t₁, t₂, t₃⟩ := t _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e g₁ g₂ g₃ g₄ s W m m' h r i D₀ 𝒥 H z ς.p ς.o a (fil ς) (good hi)
  obtain ⟨V, t₄⟩ := (t₂ _).2 x f₁
  have q₁ := o₁ _ _ _ (FrameProductIndex v) (fil ς)
  refine ⟨st₁ d₁, ?_⟩
  rw [Sc.mv, mvB, gr_base Rc.nms g₂.1 (o₃ _ (st₁ d₁)).1 fun u b => (lw.rename_operator_comm (S := NodeModuleSystem v) _ _ q₁ _).trans (congrArg _ (d₂ u b))]
  exact Tf.vp ς z f₂ q₁ (qU ((o₂ _ _).mono fun j h => by convert h (τ_unit ς j))) t₁ V (t₂ _).1 (t₄ _ ch.1).1 (t₄ _ ch.1).2 (t₃ v e' u _ x₀ x η _ b so p' n rfl)
theorem branch_transfer_of_components (jb : BranchTransferFirstStatement) (jo : BranchTransferSecondStatement) (ch : BranchChartStatement) (sg : BranchTransferProperty) (o : StablePointsAreSplitModules) (ph : BranchTransferPhiStatement) (lq : BranchTransferFourthStatement) (xx : BranchTransferFifthStatement) (vp : BranchTransferSixthStatement) : TieTransferStatement := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [jb k A dg 𝒮 𝒮₁, jo k A dg 𝒮 𝒮₁, ch k A dg 𝒮 𝒮₁, sg k A dg 𝒮 𝒮₁, o k A dg 𝒮 𝒮₁, ph k A dg 𝒮 𝒮₁, lq k A dg 𝒮 𝒮₁, xx k A dg 𝒮 𝒮₁, vp k A dg 𝒮 𝒮₁]
    with C jb jo ch sg o ph lq xx vp _ n _ _ _ _ _ δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ _ _ N e g₁ g₂ g₃ g₄ J _ s F
  obtain ⟨D₀, T, D, ch⟩ := ch _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e g₁ g₂ g₃ g₄ J s F
  refine ⟨T, D, Rc.most_in.mono fun v I d a a₀ q _ _ _ => (ch v I d).1 a a₀ q, fun t W m m' h H r i a₀ z sd ⟨y₀, g⟩ => ?_⟩
  obtain ⟨𝒥⟩ := jb _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e g₁ g₂ g₃ g₄ _ W m m' h r i (D₀ t)
  obtain ⟨p₁, s₁⟩ := Cx.ex_sd (c := c) Ax (m := 1) (i := 0) (.of_forall fun _ => by simp)
  obtain ⟨σ, sg⟩ := sg _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e g₁ g₂ g₃ g₄ _ W m m' h r i _ 𝒥 H z a₀ p₁ sd s₁
  refine ⟨σ, fun y _ fy => ?_⟩
  filter_upwards [Rc.most_in, jo _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e g₁ g₂ g₃ g₄ _ W m m' h r i _ 𝒥 H z, o _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e g₁ g₂ g₃ g₄ _ W m m' h r i _ 𝒥 H z a₀ y₀ g,
    ph _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e g₁ g₂ g₃ g₄ _ W m m' h r i _ 𝒥 H z a₀ y₀ g, lq _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e g₁ g₂ g₃ g₄ _ W m m' h r i _ 𝒥 H z a₀ y₀ g,
    xx _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e g₁ g₂ g₃ g₄ _ W m m' h r i _ 𝒥 H z a₀ y₀ g, vp _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e g₁ g₂ g₃ g₄ _ W m m' h r i _ 𝒥 H z a₀ y₀ g]
    with v I jo o ph lq xx vp d a q e' u M N' x₀ x η hi b l l' w p p' th I'
  obtain ⟨c₁, c₂⟩ := ch v I d
  obtain ⟨Dk, dk⟩ := Lf.exists_fun_eventually_of_eventually_exists (P := fun j => c.NodeFrameData j (v j).k) (r := fun j x => ∃ L E, ∃ o : IntegralFormWithFrobenius 𝒥 j (L := L) E, x = o.D.map L.ρ ∧ ChartAndConnectionAlongPresentation v o (T v j) (D v j))
    (((c₂ t W m m' h H r i 𝒥 z).and jo.1).mono fun j ⟨⟨L, E, a⟩, b⟩ => let ⟨o⟩ := b L E; ⟨_, L, E, o, rfl, a o⟩)
  have k1 : ∀ j, 1 ≤ qK v j := fun j => pow_pos (v j).p.2.pos _
  obtain ⟨P, sP⟩ := Cx.ex_sd (c := c) Ax (m := qK v) ((wt_lt I).mono fun j h => ⟨k1 j, h.2.1⟩)
  obtain ⟨O, sO⟩ := Cx.ex_sd (c := c) (Fin n) (m := qK v * m) (i := 2 * k + 1) (by
    filter_upwards [wt_lt I, z, c.τ_pos, (c.sc_top (i := 0) (by omega)).eventually_ge_atTop 1] with j h z τ Q
    exact ⟨Nat.mul_pos (k1 j) (le_trans (by simpa [Rc.sc] using Q) z.1), (Nat.mul_le_mul h.2.1 ((Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ (pow_pos τ 4)).trans
      (z.2.2.1.trans ((Nat.le_mul_of_pos_right _ τ).trans z.2.2.2))))).trans_eq (pow_succ _ _).symm⟩)
  let π : ∀ j, c.LevelRowIndex j → Option (TaylorIndex₂ k c.V c.σU) := fun j x => (Function.partialInv (fun p : Fin (I' + 1) × TaylorIndex₂ k c.V c.σU => rw (c := c) p.1 j p.2) x).map Prod.snd
  have hπ : ∀ i' < I' + 1, ∀ᶠ j in c.UU, ∀ x, π j (rw i' j x) = some x := fun i' l => (Xs.rw_inj (I' + 1)).mono fun j h x =>
    congrArg (Option.map Prod.snd) (Function.partialInv_left h (⟨i', l⟩, x))
  let ς : Sc 𝒥 v (T v) (D v) a a₀ q := ⟨Dk, P, O, π, I, d, hi, sd, sP, sO, (c₁ a a₀ q hi).1, (c₁ a a₀ q hi).2.1, jo.2 Dk (dk.mono fun j ⟨L, E, o, h, _⟩ => ⟨L, E, o, h⟩),
    (hπ 0 (by omega)).and dk⟩
  obtain ⟨o₁, o₂, o₃⟩ := o _ _ a q ς
  have q₁ := o₁ _ _ _ (FrameProductIndex v) (fil ς)
  replace o₂ : ∀ τ, (∀ j t, IsUnit (τ j t)) → (NodeModuleSystem v).AsymptoticMatrixCondition (sM ς.Dk ς.p ς.o r.a (M := Cx.P v) τ) := fun τ u => qU ((o₂ _ τ).mono fun j h => by convert h (u j))
  have X := (lw.op_iso (S := NodeModuleSystem v) _ q₁).1
  obtain ⟨𝒟, f, h₁, h₂, h₃, h₄, h₅⟩ := exists_isometry_following_move (N := N) ς q₁ o₂
  have key : ∀ i' (l : i' < I') z, dist (f (sw v a i' z)) (sw v a i' z) = dist ((copyConfiguration ς i' (hπ i' (by omega))).mv N (ς.Ξ z)) (ς.Ξ z) := fun i' l z =>
    (X.dist_eq _ _).symm.trans ((congrArg₂ dist ((h₅ _).trans ((congrArg _ (xi_move_eq_op ς q₁ i' z)).trans (move_swap₂ ς o₂ i' _ _))) (xi_move_eq_op ς q₁ i' z)).trans
      ((lw.op_iso _ (qk (q_σ i'))).1.dist_eq _ _))
  refine ⟨𝒟, f, h₁, h₂, h₃, fun z s => (h₄ z).2 (o₃ z s).1, fun i' l₁ => ?_, fun i' l₁ => dist_eq_zero.1 ((key i' l₁ _).trans (dist_eq_zero.2 (lq _ _ a q (copyConfiguration ς i' _) _ rfl).2)), fun z m => ?_⟩
  · obtain ⟨v₁, v₂⟩ := vp _ _ a q (copyConfiguration ς i' (hπ i' (by omega))) e' u M N' x₀ x η b l l' w p p' th
    obtain ⟨x₁, x₂⟩ := xx _ _ a q (copyConfiguration ς i' (hπ i' (by omega))) _ rfl
    obtain ⟨_, f', -, -, j₃, j₄, j₅⟩ := exists_isometry_following_move (N := N) (copyConfiguration ς i' (hπ i' (by omega))) q₁ o₂
    exact ((key i' l₁ _).trans (congrArg₂ dist ((j₅ _).symm.trans ((congrArg _ (j₃.2 _ ((j₄ _).2 (o₃ _ v₁).1) _ ((j₄ _).2 (o₃ _ x₁).1)).2).trans
      ((X.2.2 _ _).trans (congrArg₂ _ (j₅ _) ((j₅ _).trans x₂))))) (X.2.2 _ _))).trans_le ((HeightLimitLattices.dist_box_left _ _ _).trans v₂)
  · obtain ⟨p₁, p₂⟩ := ph _ _ a q ς p₁ σ.f y s₁ sg fy
    rw [show lf v a a₀ q (σ.f y) = f (lf v a a₀ q y) from X.1.injective (p₂.trans (h₅ _).symm)]
    exact (h₃.2 _ ((h₄ _).2 (o₃ _ p₁).1) _ m).1.le

end TranscendenceDegreeOne.E
