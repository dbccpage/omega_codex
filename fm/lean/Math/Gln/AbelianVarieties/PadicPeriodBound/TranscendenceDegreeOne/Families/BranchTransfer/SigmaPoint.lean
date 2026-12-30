import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.TwoBlocks
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.JetDenominators
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.Square.GridValues

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Tf
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open UltrafilterModuleSystem
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ : ExponentialSizeIndexSets c.b} {p : BoxSides c.b Ax} {a₀ : BoxSides c.b c.V}
  {s : c.NodeClassWithJet} {W : Set Ax} {m m' h H : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {i : ℕ} {D₀ : NodeJetData Φ K s.z} (𝒥 : BranchDataOverField r i D₀)
variable (p) in
def e₀ (j : ℕ) : ((c.Gx.mul r.o.ix).mul r.a.ix).ι j ↪ (BranchTransferAuxiliary p r.o r.a).ι j :=
  ⟨fun x => (𝒥.ι j x.1.1, (fun u => ⟨0, p.pos j u⟩, x.1.2), x.2), fun _ _ a => by simpa [Prod.ext_iff, and_assoc] using a⟩
theorem e₀_mem {j} (o : ∀ u, p.e j u = 1) (x) : x ∈ Set.range (e₀ p 𝒥 j) ↔ br x.1 := ⟨fun ⟨y, a⟩ => ((𝒥.on j).1 _).2 ⟨_, congrArg Prod.fst a⟩, fun a =>
  let ⟨σ, a⟩ := ((𝒥.on j).1 _).1 a
  ⟨((σ, x.2.1.2), x.2.2), Prod.ext a (Prod.ext (Prod.ext (funext fun u => Fin.ext (by have := (x.2.1.1 u).2; have := o u; change 0 = _; omega)) rfl) rfl)⟩⟩
variable {Ψ : c.cov.CoverModuleFamily (BranchTransferAuxiliary p r.o r.a)} (hΨ : ∀ (ι κ : ExponentialSizeIndexSets c.b) (t : Mat c.cov.S κ ι), onM Ψ t = bk' p r.o r.a fun j u y x => 𝒥.Ψ j u (t j y x))
include hΨ
theorem ψ_eq (j f y x) : Ψ.ψ j f y x = if y.2.2 = x.2.2 then jetMatrixRepresentation _ _ (𝒥.Ψ j (y.2.2 ·) f y.1 x.1) y.2.1 x.2.1 else 0 := by
  simpa only [onM, via, bk', Pi.single_eq_same] using congrFun₂ (congrFun (hΨ (one c.b) (one c.b) fun j' _ _ => (Pi.single j f : ∀ j, c.cov.S j) j') j) ((), y) ((), x)
theorem ψ_off (j f y x) (a : ¬(br y.1 ↔ br x.1)) : Ψ.ψ j f y x = 0 := by
  rw [ψ_eq 𝒥 hΨ, show 𝒥.Ψ j _ f y.1 x.1 = 0 from (𝒥.is j).2.2.2.2.1.blk _ ⟨f, trivial⟩ _ _ a]; simp
theorem homs (o : Side p 1) : ∀ᶠ j in c.UU, r.Ψ.Hom Ψ j (mx K (e₀ p 𝒥 j)) ∧ Ψ.Hom r.Ψ j (mx K (e₀ p 𝒥 j))ᵀ := by
  let D : r.DD := fun t => (nonempty_jetsOnAllBranches s.mem _).some
  filter_upwards [o, psi_eq D] with j o q
  have a : ∀ f, ∀ x ∉ Set.range (e₀ p 𝒥 j), ∀ y, Ψ.ψ j f x (e₀ p 𝒥 j y) = 0 ∧ Ψ.ψ j f (e₀ p 𝒥 j y) x = 0 := fun f x m y => by
    have := (e₀_mem 𝒥 o _).1 ⟨y, rfl⟩
    rw [e₀_mem 𝒥 o] at m
    exact ⟨ψ_off 𝒥 hΨ _ _ _ _ (by simp [*]), ψ_off 𝒥 hΨ _ _ _ _ (by simp [*])⟩
  let φ : c.cov.S j →+* Matrix _ _ K :=
    { toFun := fun f => (Ψ.ψ j f).submatrix (e₀ p 𝒥 j) (e₀ p 𝒥 j), map_one' := by rw [map_one, submatrix_one_embedding]
      map_mul' := fun f f' => by rw [map_mul, sub_mul _ _ fun x m y => (a f' x m y).1]
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun _ _ => by rw [map_add]; rfl }
  have b : ∀ f, (∀ t σ σ', jetMatrixRepresentation (p.e j) (r.o.e j) (𝒥.Ψ j t f (𝒥.ι j σ) (𝒥.ι j σ')) = jetMatrixRepresentation _ _ (.C ((D t).Λ j f σ σ'))) → φ f = r.Ψ.ψ j f := fun f u => Matrix.ext fun y x => by
    refine (ψ_eq 𝒥 hΨ _ _ _ _).trans ?_
    rw [q, blockDiagonal_apply]
    exact if_congr Iff.rfl ((congrFun₂ ((u _ _ _).trans (jetRepresentation_C _)) _ _).trans ((congrArg (· * _) (one_apply_eq _)).trans (one_mul _))) rfl
  have e : φ = r.Ψ.ψ j := c.hom_ext (fun f => b _ fun t σ σ' => by
      rw [← em_eq, show (D t).Λ j (c.em j f) = 𝒥.J.Λ j (c.em j f) from Matrix.map_injective toC_inj ((𝒥.J.unit j).mul_left_cancel (by simp only [JD.sheet, JD.T_em]))]
      exact congrArg _ (congrFun₂ ((𝒥.on j).2.1 t f) σ σ'))
    (fun x => ((congrArg (fun t => t.submatrix (e₀ p 𝒥 j) (e₀ p 𝒥 j)) (Ψ.lin j x)).trans (by
      beta_reduce; rw [submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_one_embedding])).trans (r.Ψ.lin j x).symm)
    fun u => b _ fun t σ σ' => by
      rw [yK, (𝒥.is j).2.2.2.2.2, JD.Λ_y, ((D t).ev_eq j).1]
      by_cases w : σ = σ'
      · simp only [w, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, NodeFrameData.ev, MvPolynomial.eval₂Hom_X', NodeFrameData.pt, Sum.elim_inr, (𝒥.is j).2.2.2.1]
        rw [map_add, jetRepresentation_X (o u), add_zero]
      · simp [one_apply, w]
  exact ⟨fun f => e ▸ sub_r _ fun x m y => (a f x m y).1, fun f => e ▸ sub_l _ fun x m y => (a f x m y).2⟩
theorem split {y} {Z} (v : c.bk.Val (ι := ι) (e := a₀) Ψ y Z) : c.S.gr (dB p r.o r.a ι) 1 Z = Z := (il.split _ _).2 (Into.span (c.bk.hom _ _ _ _ _ v v) (.of_forall fun j => by
  rintro _ ⟨f, rfl⟩
  refine Submodule.subset_span ⟨diagonal fun x => f (dB p r.o r.a (one c.b) j ((), x)), fun u => Matrix.ext fun y x => ?_, by
    rw [← diagonal_one, diagonal_kronecker_diagonal]; exact congrArg _ (funext fun _ => (one_mul _).symm)⟩
  rw [diagonal_mul, mul_diagonal, mul_comm]
  by_cases a : br y.1 ↔ br x.1
  · by_cases b : y.2.2 = x.2.2
    · simp only [dB, a, b]
    · rw [ψ_eq 𝒥 hΨ, if_neg b, zero_mul, zero_mul]
  · rw [ψ_off 𝒥 hΨ _ _ _ _ a, zero_mul, zero_mul]))
omit hΨ
theorem sigmaMatrix_apply (j y x) : sM 𝒥.D p r.o r.a (M := one c.b) 1 j y x = if y.2.2.2 = x.2.2.2 then
    (1 : Matrix _ _ K) y.2.2.1.1 x.2.2.1.1 * jm _ ((𝒥.D j).e ((c.eF j x.1.1)⁻¹ * c.eF j y.1.1) y.2.1 x.2.1) y.2.2.1.2 x.2.2.1.2 else 0 := by
  rw [sheetMatrix_eq, bm, Pi.one_apply, Pi.one_apply, datumMatrix_one, jetRepresentation_C, kronecker_apply]
theorem sigmaMatrix_off_branch (j y x) (a : ¬br y.2.1 ∨ ¬br x.2.1) : sM 𝒥.D p r.o r.a (M := one c.b) 1 j y x = if y = x then 1 else 0 := by
  have o : jm (r.o.e j) (1 : PS n K) = 1 := (jH _).map_one
  have z : jm (r.o.e j) (0 : PS n K) = 0 := (jH _).map_zero
  rw [sigmaMatrix_apply, ((𝒥.is j).2.2.2.2.1.idm.2 _).2.2 _ _ a]
  by_cases e : y = x
  · subst e; rw [if_pos rfl, if_pos rfl, if_pos ⟨inv_mul_cancel _, rfl⟩, o, one_apply_eq, one_apply_eq, one_mul]
  · rw [if_neg e]; split_ifs with u v
    · rw [o, one_apply, one_apply]; split_ifs with w w'
      · exact (e (Prod.ext (Prod.ext ((c.eF j).injective (inv_mul_eq_one.1 v.1).symm) rfl) (Prod.ext v.2 (Prod.ext (Prod.ext w w') u)))).elim
      all_goals simp
    · simp [z]
    · rfl
def tS : Mat (fun _ => K) (JetIndexSet (one c.b) r.o) (JetIndexSet (one c.b) r.o) := fun j y x =>
  via (jH (r.o.e j)) (((𝒥.D j).e ((c.eF j x.1.1)⁻¹ * c.eF j y.1.1)).submatrix (𝒥.ι j) (𝒥.ι j)) y.2 x.2
variable (p) in
abbrev e₁ (j : ℕ) : r.I.ι j ↪ ((c.Fx.mul (one c.b)).mul (BranchTransferAuxiliary p r.o r.a)).ι j := (Function.Embedding.refl _).prodMap (e₀ p 𝒥 j)
theorem e₁_mem {j} (o : ∀ u, p.e j u = 1) (x) : x ∈ Set.range (e₁ p 𝒥 j) ↔ br x.2.1 := Iff.trans ⟨fun ⟨y, a⟩ => ⟨y.2, congrArg Prod.snd a⟩, fun ⟨y, a⟩ => ⟨(x.1, y), Prod.ext rfl a⟩⟩ (e₀_mem 𝒥 o _)
theorem sigmaMatrix_sub (j) : (sM 𝒥.D p r.o r.a (M := one c.b) 1 j).submatrix (e₁ p 𝒥 j) (e₁ p 𝒥 j) = fun a b => if a.2.2 = b.2.2 then tS 𝒥 j (a.1, a.2.1) (b.1, b.2.1) else 0 :=
  Matrix.ext fun _ _ => (sigmaMatrix_apply 𝒥 _ _ _).trans (if_congr Iff.rfl ((congrArg (· * _) (one_apply_eq _)).trans (one_mul _)) rfl)
theorem isUnit_submatrix_of_invariant {t : Mat (fun _ => K) ι ι} {j} (e : ∀ j, κ.ι j ↪ ι.ι j) (u : Un' t j) (h : ∀ x ∉ Set.range (e j), ∀ y, t j x (e j y) = 0) :
    Un' (ι := κ) (fun j => (t j).submatrix (e j) (e j)) j := sub_unit _ u h
theorem sigmaMatrix_condition_of_edges_eq_one {j} (o : ∀ u, p.e j u = 1) : Un' (ι := r.I) (fun j a b => if a.2.2 = b.2.2 then tS 𝒥 j (a.1, a.2.1) (b.1, b.2.1) else 0) j := by
  rw [← funext (sigmaMatrix_sub (p := p) 𝒥)]
  exact isUnit_submatrix_of_invariant (κ := r.I) (e₁ p 𝒥) (isUnit_sheetMatrix 𝒥 j) fun x m y => (sigmaMatrix_off_branch 𝒥 _ _ _ (.inl (mt (e₁_mem 𝒥 o _).2 m))).trans (if_neg fun w => m ⟨_, w.symm⟩)
theorem sigmaPoint_spec (o : Side p 1) : s.IsSheetwiseShift r.o (true, i, 1) 1 (tS 𝒥) := o.mono fun j o => ⟨by
    have := isUnit_submatrix_of_invariant (κ := JetIndexSet (one c.b) r.o) (ι := r.I) (fun j => ⟨fun x => (x.1, x.2, fun u => ⟨0, r.a.pos j u⟩), fun _ _ a => congrArg (fun x : r.I.ι j => (x.1, x.2.1)) a⟩) (sigmaMatrix_condition_of_edges_eq_one 𝒥 o) fun x m y =>
      if_neg fun w => m ⟨(x.1, x.2.1), Prod.ext rfl (Prod.ext rfl w.symm)⟩
    unfold Un' at this
    convert this using 1
    exact Matrix.ext fun _ _ => (if_pos rfl).symm, by
  refine one_kronecker_mul_comm_of_blocks (fun a b => via (jH (r.o.e j)) ((((𝒥.D j).e ((c.eF j b.1)⁻¹ * c.eF j a.1)).submatrix (𝒥.ι j) (𝒥.ι j)).map toC))
    (fun a b => via (jH (r.o.e j)) (diagonal fun σ => if PeriodBoundGradedLattices.unitOrOne₂ (s.tr (true, i, 1) j σ) = (c.eF j b.1)⁻¹ * c.eF j a.1 then 1 else 0)) (fun y x => congrFun₂ (via_map _ _) _ _)
    (fun y x => ?_) fun a b => by rw [sh_one, ← via_mul, ← via_mul, (𝒥.on j).2.2]
  have : jm (r.o.e j) (1 : PS n K) = 1 := (jH _).map_one
  rw [of_apply, Pi.one_apply, one_apply, if_pos rfl, this, via, diagonal_apply]
  simp only [pm, mx, Equiv.eq_symm_apply, eq_inv_mul_iff_mul_eq, eq_comm (a := c.eF j y.1.1)]
  split_ifs <;> simp [one_apply, apply_ite ((↑) : K → ℂ)]⟩

theorem _root_.TranscendenceDegreeOne.E.sigma_point_of_thinMapOnBranches (T : ThinMapOnBranches) : BranchTransferProperty := fun k A dg 𝒮 𝒮₁ => (T k A dg 𝒮 𝒮₁).mono
    fun _ T K₀ n g Φ K _ l δ Ax _ _ c h₁ h₂ h₃ h₄ h₅ _ _ N e b₁ b₂ b₃ b₄ s W m m' h r i D₀ 𝒥 H z a₀ p d o => by
  obtain ⟨Ψ, hΨ, hx, -⟩ := T K₀ n g Φ K l δ Ax c h₁ h₂ h₃ h₄ h₅ N e b₁ b₂ b₃ b₄ s W m m' h r i D₀ 𝒥 H z p r.o a₀ (by
    filter_upwards [d, o, r.side.1, r.side.2] with j d o a a' using ⟨fun x => (d _).trans (a x).symm, fun u => by rw [d, o, a']; exact (one_mul _).symm⟩) (c.good _ (by
    filter_upwards [d, z, c.κτ_Q₀ 3 (r := 0) (by have := c.E_pos; omega) 1] with j d z a x
    rw [d]; simp only [pow_zero] at a; change _ ≤ m j; omega))
  obtain ⟨q, hx⟩ := hx (c.Fx.mul (one c.b))
  obtain ⟨I, O⟩ := lw.op_iso (S := c.S) _ q
  choose f hf using fun y => O (mvB c.S 𝒥.D p r.o r N i (M := one c.b) 1 (c.S.op (xi 𝒥.D p r.o r.a _ a₀) y))
  have I' := (lw.op_iso (S := c.S) _ (qU (.of_forall (isUnit_sheetMatrix (p := p) 𝒥)))).1
  have G := lw.gr_lip (S := c.S) (dB p r.o r.a _) (ρB p r.o r N i (c.Fx.mul (one c.b)))
  refine ⟨⟨f, ⟨.of_dist_le_mul fun y y' => ?_, fun y => ?_, fun y a => ?_⟩, fun y F => ?_⟩, hf⟩
  · rw [← I.dist_eq, hf, hf, ← I.dist_eq y]; exact (I'.dist_eq _ _).trans_le (G.1.dist_le_mul _ _)
  · rw [← I.nrm_eq, hf, ← I.nrm_eq y]; exact (I'.nrm_eq _).trans (G.2.1 _)
  · rw [← (xi_jetDenominator_condition 𝒥 z d o).mem q, hf]
    exact (sheetMatrix_apply_mem 𝒥 z d o _).2 (c.g.toGlobalLocalConeSystem.gr_mem _ _ _ _ (c.heightBound_admissible H) fb _ (((xi_jetDenominator_condition 𝒥 z d o).mem q y).2 a))
  obtain ⟨x, -, v, -⟩ := r.val d y y F F
  have V := (hx y F).1
  have u := move_trivial_off_small_part _ _ _ c.S _ r.I (e₁ p 𝒥) c.d₀ (sM 𝒥.D p r.o r.a (M := one c.b) 1) _ (ρB p r.o r N i _) _ x fb (o.mono fun j o => ⟨by
      simp only [ExponentialSizeIndexSets.mul, card_prod, card_congr (c.eβ j), card_congr (c.eG j), card_fin, show card (ExponentBox₅ (p.e j)) = 1 by simp [o]]; ring,
      isUnit_sheetMatrix 𝒥 j, fun w a => have a := mt (e₁_mem 𝒥 o _).2 a
        ⟨if_neg a, fun w' => by simp only [dB, a, (e₁_mem 𝒥 o _).1 ⟨w', rfl⟩, if_true, if_false]; omega, fun w' => ⟨sigmaMatrix_off_branch 𝒥 _ _ _ (.inl a), sigmaMatrix_off_branch 𝒥 _ _ _ (.inr a)⟩⟩⟩)
    (split 𝒥 hΨ V) ((c.bk.hom _ _ _ _ _ v V).one ((homs 𝒥 hΨ o).mono fun j a => Submodule.subset_span ⟨_, a.1, Matrix.ext fun w w' => by
      by_cases b : w.1 = w'.1 <;> simp [mx, one_apply, Prod.ext_iff (x := w), b]⟩))
    ((c.bk.hom _ _ _ _ _ V v).one ((homs 𝒥 hΨ o).mono fun j a => Submodule.subset_span ⟨_, a.2, Matrix.ext fun w w' => by
      by_cases b : w.1 = w'.1 <;> simp [mx, one_apply, Prod.ext_iff (x := w'), b, eq_comm (a := w'.1)]⟩))
  have b : ∀ j (w : r.I.ι j), br (e₁ p 𝒥 j w).2.1 := fun j w => ((𝒥.on j).1 _).2 ⟨_, rfl⟩
  rw [← mvB, ← hf, I.dist_eq, funext (sigmaMatrix_sub 𝒥), lw.gr_congr (ι := r.I) (fun j => dB p r.o r.a _ j ∘ e₁ p 𝒥 j) (fun _ a => equivFin _ a.2.2) (fun j => ρB p r.o r N i _ j ∘ e₁ p 𝒥 j)
    (fun j a => N.add (fun j' ω α => col (c := c) (true, i, 1) j' ω • r.AuxiliaryBranchFamily j' (a.2.2 ·) α) j) (.of_forall fun j => ⟨fun w w' => by
      simp only [Function.comp, dB, b, if_true]; exact (by omega : ∀ x y : ℕ, 2 * x + 1 ≤ 2 * y + 1 ↔ x ≤ y) _ _, funext fun w => if_pos (b j w)⟩) (fun j _ _ => fb j _ _)
    fun j w w' a => by beta_reduce; rw [(equivFin _).injective (Fin.ext a)]] at u
  refine ⟨⟨_, x, sigmaPoint_spec 𝒥 o, v, u.ge⟩, fun η ⟨t, x', a, v', w⟩ => ?_⟩
  obtain rfl : x = x' := dist_le_zero.1 ((c.bk.lip _ _ _ _ _ v v').1.trans_eq (dist_self _))
  refine (le_mul_of_one_le_left dist_nonneg (Real.one_le_sqrt.2 (Nat.one_le_cast.2 (Nat.cast_pos.1 c.d_pos)))).trans (u.trans_le (le_of_eq_of_le ?_ w))
  refine congrArg (dist · _) (congrFun (qC (qU (o.mono fun j o => sigmaMatrix_condition_of_edges_eq_one 𝒥 o)) ((a.and (sigmaPoint_spec 𝒥 o)).mono fun j a => ?_)).2.symm _)
  rw [Matrix.map_injective (algebraMap K ℂ).injective ((isUnit_one.kronecker (sh_one (z := s.z) r.o j ▸ via_unit _ (𝒥.J.unit j) : IsUnit (Sh s.z r.o (1 : (c.X j).S)))).mul_left_cancel (a.1.2.trans a.2.2.symm))]

end TranscendenceDegreeOne.E.Tf
