import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.StablePoints.BlockValues
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.StablePoints.FrameCoordinates
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsAndExchanges
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Splitting

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lx
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De Tf
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx)
open JetTheory (NameSampleSpace Ren nm)
open MumfordTateTateForms.AW (VI)
open MumfordTateTateForms.AS (hd)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {a a₀ q : BoxSides c.b c.V} {N : c.PartialDegreeName c.V c.σU} {ν : ExponentialSizeIndexSets c.b} {u : ℕ → Ren}
open TE MumfordTateTateForms.AW
open NodeJetData (cols nC cols_on form_eq inv_op adm0 IsSmallDegreeUnit RowCondition vL mem_totalDegreeSubgroup_iff totalDegreeSubgroup_filtration tauM_fil tauM_unit nodeCoordinate_mem_filtration_one)
open Lf (aM JetModuleFamily HT)
theorem rw_inj : ∀ᶠ j in c.UU, Function.Injective (rw (c := c) 0 j) :=
  (c.J_top.eventually_gt_atTop (Finset.univ.sup fun x : c.V → Fin (2 * k) => lex x)).mono fun j h x y z => by
    have b : ∀ x : c.V → Fin (2 * k), lex x % c.J j = lex x := fun x => Nat.mod_eq_of_lt ((Finset.le_sup (f := fun x : c.V → Fin (2 * k) => lex x) (Finset.mem_univ x)).trans_lt h)
    have := congrArg (fun w => (w.2 : ℕ)) z
    simp only [rw, zero_mul, zero_add, Fin.val_ofNat, b] at this
    exact Prod.ext (Subtype.ext (congrArg Prod.fst z)) (Vl.lex_inj.1 this)
theorem pi_preserves (d : c.DisjointNames N.I (Base (c := c))) (h : ∀ j, (c.AffineMapsAtLevel j)ˣ) : c.KeepsNames N.I (fun j => c.π j (h j)) ∧ ∀ᶠ j in c.UU, vm (fun j => c.π j (h j)) (cols c.toRc) j = cols c.toRc j :=
  ⟨d.mono fun j d ω a m => (c.π_eq j _ ω).2 a fun y z => Finset.disjoint_left.1 d m (z ▸ Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ y)))), rename_eq_of_keeps (I := nC c.toRc) (.of_forall fun j ω a m => (c.π_eq j _ ω).2 a fun y z =>
      let ⟨_, _, w⟩ := Finset.mem_image.1 m; c.nl_ne_nc j _ _ (congrArg Prod.snd (w.trans z)).symm) (.of_forall fun _ => cols_on)⟩
theorem rename_nodePoint_eq {r : ℕ → Ren} {ι : ExponentialSizeIndexSets c.b} {τ : Type} [Fintype τ] {D : τ → ℕ} {W : ∀ j, ι.ι j → τ → NameSampleSpace → ℤ} (I : c.WindowInRange v) (h : Rc.IntegerFamilyCondition v W)
    (b : ∀ᶠ j in c.UU, ∀ s x, JetTheory.variableMap₂ (r j) (W j s x) = W j s x) : (c.pl v).S.ren r (zp v D W) = zp v D W :=
  rename_integerPoint_eq_of_nearlyEq I h h r (.refl _) (fun α _ => ⟨α, rfl⟩) (nearlyEq_of_prob_ne_small I fun x ε p => by
    filter_upwards [h, U.ae_lev b] with y ⟨_, h⟩ a
    exact ⟨(h.2 x).1.variableMap₅ _, (h.2 x).1, (JetTheory.FiniteVariables.prob_eq_zero_of_forall_not fun ω => not_not.2 (congrFun (a y.2 x) ω)).trans_le p.le⟩)
theorem stable_induced {M : ExponentialSizeIndexSets c.b} {y : (NodeModuleSystem v).X (M.mul a.ix)} (m : (NodeModuleSystem v).Mod a y) : (NodeModuleSystem v).Mod a (wid (NodeModuleSystem v) a y) ∧ ∀ θ, (NodeModuleSystem v).MatrixCarriesInto (aM (JetModuleFamily _ a) (Lf.oneKroneckerPolynomialMatrix _ θ)) (wid (NodeModuleSystem v) a y) (wid (NodeModuleSystem v) a y) := by
  rw [Lf.widen_eq₂]; exact ⟨Lf.modular_copies (HT c) (Lf.isModule_inducedPoint m) _, Lf.le_copies_of_modular (HT c) (Lf.isModule_inducedPoint m)⟩
theorem st_of {z : (NodeModuleSystem v).X (c.SideAuxiliaryType (P v) a)} (m : (NodeModuleSystem v).Mod a z) (h : ∀ r : ∀ j, c.β.ι j → (v j).k, (NodeModuleSystem v).MatrixCarriesInto (aM (JetModuleFamily _ a) (Lf.oneKroneckerPolynomialMatrix _ fun j => ∑ i, r j i • Lf.aq v j (some i))) z z) : St₁ z :=
  Lf.st_iff.2 ⟨m, Lf.coverCondition_iff_forall_le.2 h, UltrafilterModuleSystem.Into.span (Kv.le_one _) (.of_forall fun j _ ⟨_, m, e⟩ => Submodule.subset_span (by rw [e, m]; simp))⟩
theorem thinMap_induced_point {h θ} (R : RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v h) θ) {y} (m : (NodeModuleSystem v).Mod a y) : (NodeModuleSystem v).op (Cx.mo (ρq v) a θ.1) (wid (NodeModuleSystem v) a y) = wid (NodeModuleSystem v) a y ∧
    tb v a h (wid (NodeModuleSystem v) a y) = (NodeModuleSystem v).op (Cx.mo (ρq v) a θ.2) (wid (NodeModuleSystem v) a y) ∧ St₁ (tb v a h (wid (NodeModuleSystem v) a y)) ∧
    ∀ᶠ j in c.UU, ∃ f : c.cov.S j, FrameCoordinateCondition (f • 1) (θ.1 j) ∧ FrameCoordinateCondition (f • tw' v h j) (θ.2 j) := by
  have C : ∀ᶠ j in c.UU, ∃ f : c.cov.S j, FrameCoordinateCondition (f • 1) (θ.1 j) ∧ FrameCoordinateCondition (f • tw' v h j) (θ.2 j) := R.2.2.2.2.mono fun j => Exists.imp fun f h =>
    ⟨fun a x i => .trans (by simp [one_apply]) ((h a x).1 i), fun a x i => .trans (by simp) ((h a x).2 i)⟩
  obtain ⟨M, l⟩ := stable_induced m
  obtain ⟨t, e⟩ := Lf.exists_fun_eventually_of_eventually_exists (C.mono fun j ⟨_, h, _⟩ => have := (FrameProductIndex v).ne j; h.exists_eq_of_frameCoordinateCondition_smul_one)
  have f₁ := (Lf.fix_le R.2.2.1).2 ((l (Lf.rq v t)).congr (e.mono fun j e => by rw [Cx.mo, e]; exact congrArg (truncatedMulMatrix _ _) (Lf.oneKronecker_map _ _)))
  have f₂ : tb v a h (wid (NodeModuleSystem v) a y) = (NodeModuleSystem v).op (Cx.mo (ρq v) a θ.2) (wid (NodeModuleSystem v) a y) := inj R.2.2.1 (by
    rw [tb, Lf.gt_spec R, Lf.leftQuotient_eq R.2.2.1, sq R.2.2.1 R.2.2.2.1 R.2.2.2.1 R.2.2.1 (nrE (C.mono fun j ⟨_, h, h'⟩ => ?_)), f₁]
    simp only [Cx.mo, ← Vl.atM_J, ← Vl.atM_mul, ← Matrix.map_mul, h.comm h'])
  have s : a.HasLittleODegrees (Lf.rq v θ.2) := fun ε p => (R.2.1 ε p).mono fun j h x y u => le_trans (Nat.cast_le.2 (deg_map _ _ _)) (h x y u)
  refine ⟨f₁, f₂, f₂ ▸ st_of ((Lf.mod_op (HT c) s R.2.2.2.1).2 M) fun r => (Lf.le_via R.2.2.2.1 (nrE ((C.and (Lf.nd c)).mono fun j ⟨⟨_, _, h⟩, z⟩ => ?_))).1
    (l fun j => ∑ i, r j i • Lf.aq v j (some i)), C⟩
  refine (Vl.atM_mul _ _ _).symm.trans ((congrArg _ ?_).trans (Vl.atM_mul _ _ _))
  rw [Lf.oneKroneckerPolynomialMatrix, Lf.oneKronecker_sum_smul]
  refine (Commute.sum_left _ _ _ fun i _ => Commute.smul_left ?_ _).eq
  exact (congrArg (· * _) (Lf.oneKronecker_map _ _).symm).trans (Matrix.map_mul.symm.trans ((congrArg (Matrix.map · _) ((coordinates_smul_one_of_frame (z.2.2.1 (some i))).comm h)).trans
    (Matrix.map_mul.trans (congrArg _ (Lf.oneKronecker_map _ _)))))
abbrev tM (h : NodeJetData.BlockPolynomialFamily v c.V) : PM (fun j => (v j).k) c.V (P v) (P v) := fun j => tauM v j (h j)
theorem value_transport_eq_op (B : NodeJetData.Bk v a a₀ q) {h} (u : IsSmallDegreeUnit h) (ψ : PolynomialModuleFamily _ c.V ν) {y} (m : (NodeModuleSystem v).Mod a y) :
    (NodeModuleSystem v).AsymptoticMatrixCondition (aM ψ (tM h)) ∧ (NodeModuleSystem v).vl a ψ (E.tp v a h y) = (NodeModuleSystem v).op (aM ψ (tM h)) ((NodeModuleSystem v).vl a ψ y) := by
  have s : a.HasLittleODegrees (tM h) := fun ε e => by
    filter_upwards [u, B.H, B.I.wt, c.τ_top.eventually_ge_atTop ⌈ε⁻¹⌉₊, c.κ_pos] with j ⟨_, n, l, D⟩ H w t p y z u
    have m : c.κ j ^ c.E * c.sc 2 j ≤ c.sc 1 j := (Nat.le_div_iff_mul_le (by positivity)).2 (le_of_eq_of_le (by ring) (c.sc_le 2 j))
    have := (MvPolynomial.degreeOf_le_totalDegree _ u).trans (mem_totalDegreeSubgroup_iff.1 (tauM_fil n totalDegreeSubgroup_filtration D y z))
    have : c.τ j * (tauM v j (h j) y z).degreeOf u ≤ a.e j u := (Nat.mul_le_mul_left _ this).trans (by
      rw [w.2, (H u).2.1]
      exact le_of_eq_of_le (by ring) (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ l).trans (m.trans (H u).2.2.1))))
    exact (inv_mul_le_iff₀ e).1 ((mul_le_mul_of_nonneg_right (Nat.ceil_le.1 t) (Nat.cast_nonneg _)).trans (by exact_mod_cast this))
  have p : (NodeModuleSystem v).AsymptoticMatrixCondition (aM ψ (tM h)) := qU (u.mono fun j u => via_unit (ψ j).toRingHom (tauM_unit u.1))
  exact ⟨p, ((vL v _).op a _ _ y s (fun _ => rfl) ((vL v _).qi a ψ _ s p)).2 ψ m p⟩
variable {s : c.NodeClassWithJet} {W : Set Ax} {m m' h H : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {i : ℕ} {D₀ : NodeJetData Φ K s.z} {𝒥 : BranchDataOverField r i D₀} {T D} {x}
theorem fs_low (t : ∀ j, r.a.ix.ι j) : ∀ᶠ j in c.UU, (∀ α, Low (c.κ j ^ 6) (r.AuxiliaryBranchFamily j (t j ·) α)) ∧ c.Q j ≤ 2 ^ (4 * c.τ j) := by
  obtain ⟨C, L⟩ := MumfordTateTateForms.LU.S.lowProperty_holds c.V c.V Unit
  filter_upwards [r.ok, r.side.2, c.two_pow, c.τ_pos, (c.τ_κ 1).le (10 * C), c.κ_pos, c.Q₀_le] with j o b w p l p' z
  have Q : c.Q j ≤ 2 ^ (4 * c.τ j) := w.2.trans ((Nat.pow_le_pow_left (m := 2 ^ 2) (by norm_num) _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)))
  refine ⟨fun α => ?_, Q⟩
  have := (L _).1 (4 * c.τ j) id (Sum.elim 0 fun u => (t j u : ℕ)) _ (o.2.2 α).1 (by
    rintro (u | u)
    · simp
    · exact (Nat.abs_cast _).trans_le (by exact_mod_cast ((t j u).2.le.trans_eq (b u)).trans ((Nat.div_le_self _ _).trans (z.trans Q))))
  have e : C * (c.κ j ^ 5 + 1) * (4 * c.τ j + 1) ≤ c.κ j ^ 6 := by
    have := pow_pos p' 5
    calc _ ≤ C * (2 * c.κ j ^ 5) * (5 * c.τ j) := by gcongr <;> omega
      _ = c.κ j ^ 5 * (10 * C * c.τ j ^ 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ l
  rw [show r.AuxiliaryBranchFamily j (t j ·) α = _ from congrArg (MvPolynomial.aeval · _) (funext fun u => ?_)]
  · exact ⟨this.1.trans e, fun μ => (this.2 μ).trans (pow_le_pow_right₀ one_le_two e)⟩
  · cases u <;> simp
theorem fs_lo (o : Nok N 8) (t : ∀ j, r.a.ix.ι j) : c.toRc.Lo N.K fun j ω α => c.ξ j ((), Fin.ofNat _ i) ω • r.AuxiliaryBranchFamily j (t j ·) α := fun C => by
  filter_upwards [fs_low t, o.2, c.κ_top.eventually_ge_atTop (C + 2), c.Q_top.eventually_ge_atTop 2, c.num, (c.τ_κ 1).le (16 * c.lam)] with j ⟨h, Q⟩ o a q z l ω α
  have e : c.κ j ^ 7 * C ≤ N.K j := (Nat.mul_le_mul_left _ (by omega)).trans o.1
  have b : c.κ j + c.κ j ^ 6 ≤ c.κ j ^ 7 := by have := Nat.le_self_pow (n := 6) (by omega) (c.κ j); nlinarith
  have w := intValue_coord_nonneg_and_lt (l := c.nc j ((), Fin.ofNat _ i)) ((q.trans (Nat.le_self_pow (by have := c.CE; omega) _)).trans (z.2.2.2.2.2 ()).1) ω
  have w' : c.μ () j ≤ 2 ^ c.κ j := (z.2.2.2.2.2 ()).2.trans ((Nat.pow_le_pow_left Q _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (le_of_eq_of_le (by ring) l)))
  refine ⟨(Nat.mul_le_mul_right _ ((MvPolynomial.totalDegree_smul_le _ _).trans ((h α).1.trans (le_add_self.trans b)))).trans e,
    fun μ => (pow_le_pow_left₀ (abs_nonneg _) (?_ : _ ≤ (2 : ℤ) ^ c.κ j ^ 7) C).trans ?_⟩
  · rw [MvPolynomial.coeff_smul, smul_eq_mul, abs_mul]
    refine (mul_le_mul ((abs_of_nonneg w.1).trans_le (w.2.le.trans (by exact_mod_cast w'))) ((h α).2 μ) (abs_nonneg _) (pow_nonneg zero_le_two (c.κ j))).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ one_le_two b
  · rw [← pow_mul]; exact (pow_le_pow_right₀ one_le_two e).trans (pow_le_pow_left₀ zero_le_two (by exact_mod_cast q) _)
variable {p : BoxSides c.b Ax} {o : BoxSides c.b (Fin n)}
variable (p o i) in
abbrev vt (b : ∀ j, c.LevelRowIndex j → Wt v j (Aj Ax n (v j).k)) := vi (ν := p.ix.mul o.ix) (ι := P v) (κ := P v) (fun j => jetMatrixRepresentation (R := (v j).k) _ _) fun j => tauM v j (tc c j i (b j))
theorem higherJets_matrix_admissible (b) : (NodeModuleSystem v).AsymptoticMatrixCondition (vt i p o b) := qU (.of_forall fun _ => via_unit _ (tauM_unit (isUnit_affineTranslation _ _)))
theorem op_verticalShift_add (b b' z) : (NodeModuleSystem v).op (vt i p o (b' + b)) z = (NodeModuleSystem v).op (vt i p o b') ((NodeModuleSystem v).op (vt i p o b) z) :=
  .trans (congrArg ((NodeModuleSystem v).op · z) (funext fun j => congrArg (via _) ((congrArg _ (affineTranslation_mul _ _ _).symm).trans (tauM_mul v j _ _)))) ((quasiInvertible_via_mul (higherJets_matrix_admissible _) (higherJets_matrix_admissible _)).2 z)
variable (P : NodeJetData.Pt v (rw 0) N a a₀ q x)
include P
theorem rename_fixes_point (d) (b : ∀ᶠ j in c.UU, vm u (cols c.toRc) j = cols c.toRc j) : (NodeModuleSystem v).ren u ((NodeModuleSystem v).cp (ν := ν) 1 (nz v d (c.sg (rw 0)) 0)) = (NodeModuleSystem v).cp 1 (nz v d (c.sg (rw 0)) 0) := by
  obtain ⟨η, p, t⟩ := inv_op (c.pl v).S P.jq
  have f := rename_nodePoint_eq (r := u) (D := d) (ι := WindowMonomialIndex v) (W := fun j s α => Rc.form j (Rc.node v j s) (c.sg (rw 0) j α) + (0 : ℕ → TaylorIndex₂ k c.V c.σU → NameSampleSpace → ℤ) j α) P.I (P.R _ adm0).hat
    (b.mono fun j a s x => funext fun ω => congrArg (· + (0 : ℤ)) (form_eq (congrFun a ω) _ _))
  have : (c.pl v).S.ren u (nz v d (c.sg (rw 0)) 0) = nz v d (c.sg (rw 0)) 0 := by rw [NodeJetData.nz_eq, NodeJetData.nodeValuePoint, NodeJetData.jetBlockAux, t, Sys.rename_operator_comm _ _ _ p, f]
  exact (Lf.renaming_copy_lift (S := NodeModuleSystem v) _ _).trans (congrArg _ this)
theorem higherJets_matrix_fixed [Nonempty c.V] (sp : Side p fun _ => qK v) (so : Side o fun _ => qK v * m) (two : ∀ᶠ j in c.UU, 2 ≤ m j) {b z} (e : z = (NodeModuleSystem v).cp 1 (nz v (dw k true) (c.sg (rw 0)) 0))
    (w : ∀ᶠ j in c.UU, ∀ x, b j (rw 0 j x) ∈ VI _ _ (dw k true x) ⊔ Nl v j (m j / 2)) : (NodeModuleSystem v).op (vt i p o b) z = z := by
  let O : c.CommutativeCoefficients₂ (c.pl v).K := { ν := p.ix.mul o.ix, 𝔞 := fun j => Aj Ax n (v j).k ⧸ RingHom.ker (jetMatrixRepresentation (R := (v j).k) (p.e j) (o.e j)), r := fun j => RingHom.kerLift _ }
  let ε j (y : Fin (card (c.V × Fin 3))) : O.𝔞 j := Ideal.Quotient.mk _ (auxiliaryJetCoordinate (c := c) _ (m j / 2) ((equivFin _).symm y).1)
  let f j : Wt v j (Aj Ax n (v j).k) →+* Wt v j (O.𝔞 j) := WittVector.map (Ideal.Quotient.mk _)
  have k₀ : ∀ b, (∀ᶠ j in c.UU, Alw v (Ideal.span (Set.range fun y => WittVector.teichmuller _ (ε j y))) (dw k true) (rw 0 j) 0 (tc c j i (f j ∘ b j))) →
      (NodeModuleSystem v).op (vt i p o b) z = z := fun b w => by
    have t : vt i p o b = O.on (M := Cx.P v) fun j => tauM v j (tc c j i (f j ∘ b j)) := funext fun j =>
      (show _ = thr (O.r j) ((tauM v j _).map (Ideal.Quotient.mk _)) from rfl).trans (congrArg _ ((tauM_map v j _ _).trans (congrArg _ (affine_map_frameCoordinate _ _ _))))
    have u := higherJets_matrix_admissible (i := i) (p := p) (o := o) b
    rw [t] at u ⊢
    refine e ▸ (P.R _ adm0).ws _ O _ ε _ (dp_le fun _ => le_rfl) u (.and ?_ w)
    filter_upwards [sp, so, two] with j sp so two y
    have := card_pos (α := c.V)
    exact (map_pow _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (blockValues_nilpotent sp so two (by rw [card_prod, Fintype.card_fin]; omega) _))
  let g (y : TaylorIndex₂ k c.V c.σU) (j) : c.LevelRowIndex j → _ := Pi.single (rw 0 j y) (b j (rw 0 j y))
  have k₁ : ∀ b, (∀ᶠ j in c.UU, ∀ y, b j (rw 0 j y) = 0) → (NodeModuleSystem v).op (vt i p o b) z = z := fun b w => k₀ b (w.mono fun j w => .inl fun y =>
    ⟨funext fun _ => one_eq_pi_single, funext fun _ => by simp [tc, w]⟩)
  have := Finset.sum_induction g (fun b => (NodeModuleSystem v).op (vt i p o b) z = z) (fun _ _ h h' => by rw [op_verticalShift_add, h', h]) (k₁ _ (.of_forall fun _ _ => rfl))
    (s := Finset.univ) fun y _ => k₀ _ (w.mono fun j w => .inr ⟨y, rw 0 j y, ((), Fin.ofNat _ i), 0, f j (b j (rw 0 j y)), Aff.ext (by simp [tc]) (.trans (congrArg (fun t => (tc c j i t).b)
      (funext fun x => Pi.apply_single (fun _ => f j) (fun _ => map_zero _) _ _ x)) (frameCoordinates_single_eq_single _ _ _)), (sup_le (fun t h => Ideal.mem_comap.2 (Ideal.mem_sup_left
        ((WittVector.mem_ker_truncate _ _).2 fun i l => (congrArg (Ideal.Quotient.mk _) ((WittVector.mem_ker_truncate _ _).1 h i l)).trans (map_zero _))))
        (Ideal.span_le.2 (by
          rintro _ ⟨u, rfl⟩
          exact Ideal.mem_comap.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨equivFin _ (u, 0), by
            simp only [ε, Equiv.symm_apply_apply]; exact (WittVector.map_teichmuller _ _ _).symm⟩)))) : _ ≤ Ideal.comap (f j) _) (w y), .inl (zero_mem _)⟩)
  rw [← sub_add_cancel b (∑ y, g y), op_verticalShift_add, this]
  exact k₁ _ (P.i.mono fun j i y => by simp [g, Pi.single_apply, i.eq_iff])
variable (ς : Sc 𝒥 v T D a a₀ q) (O : Nok N 8) (qx : ∀ p o e ι, Fil' p o r.a e → IsQuasiIsomorphism₂ (xi ς.Dk p o r.a ι e))
  (us : ∀ τ, (∀ j t, IsUnit (τ j t)) → (NodeModuleSystem v).AsymptoticMatrixCondition (sM ς.Dk ς.p ς.o r.a (M := Cx.P v) τ))
omit P in
theorem fil : Fil' ς.p ς.o r.a a := by
  obtain ⟨-, -, H, s, p, o, -⟩ := ς.ok
  filter_upwards [H, s, p, o, r.side.2] with j H s p o b
  exact ⟨fun i => by rw [(H _).2.1, s, o]; rfl, fun u => by rw [(H _).2.1, s, p, b]; rfl⟩
include O qx us
theorem lq : St₁ (wid (NodeModuleSystem v) a (E.NodesInWittJets v (rw 0) a N.G)) ∧ ς.mv N (ς.Ξ (wid (NodeModuleSystem v) a (E.NodesInWittJets v (rw 0) a N.G))) = ς.Ξ (wid (NodeModuleSystem v) a (E.NodesInWittJets v (rw 0) a N.G)) := by
  have M : (NodeModuleSystem v).Mod a (E.NodesInWittJets v (rw 0) a N.G) := (P.tp P.hT).2.1 _ P.mdL
  refine ⟨st_of (stable_induced M).1 fun _ => (stable_induced M).2 _, move_induced_of_block_values M (qx _ _ _ _ (fil ς)) (fun h => P.rename_nodes_eq_self (ae_eq ((rename_eq_of_keeps (pi_preserves O.1 h).1 P.dep).mono fun j z =>
    ⟨z ▸ ⟨_, (P.M.lo N).2 j⟩, z⟩)) (pi_preserves O.1 h).2) (us _ fun _ _ => tauM_unit (isUnit_affineTranslation _ _)) fun t _ => ?_⟩
  let w j (y : TaylorIndex₂ k c.V c.σU) := MvPolynomial.aeval (WittPointCoordinate v j) (hd (mon y.2) (r.AuxiliaryBranchFamily j (t j ·) y.1))
  let b j : c.LevelRowIndex j → _ := fun y => (ς.π j y).elim 0 (w j)
  let b₁ j : c.LevelRowIndex j → _ := ∑ y, Pi.single (rw 0 j y) (w j y)
  let h₂ j := tc c j i (if ∀ y, (b j - b₁ j) (rw 0 j y) = 0 then b j - b₁ j else 0)
  have e₁ : (fun j => tG (rw 0) j (WittPointCoordinate v j) ((), Fin.ofNat _ i) (r.AuxiliaryBranchFamily j (t j ·))) = fun j => tc c j i (b₁ j) := funext fun j => Aff.ext rfl
    ((affineTranslation_sum _ _).trans (Finset.sum_congr rfl fun _ _ => frameCoordinates_single_eq_single _ _ _)).symm
  have d : ∀ᶠ j in c.UU, c.κ j ^ 6 * c.τ j ≤ c.κ j ^ c.E := by
    filter_upwards [O.2, (c.τ_κ 1).le 1, c.κ_pos] with j o l p
    exact (Nat.mul_le_mul_left _ (by simpa using l)).trans ((Nat.pow_le_pow_right (i := 7) p (by omega)).trans (o.1.trans ((Nat.le_self_pow (by omega) _).trans o.2)))
  have hw : ∀ᶠ j in c.UU, (∀ y, b j y ∈ NodeJetData.fw j (c.κ j ^ 6)) ∧ ∀ y, b₁ j y ∈ NodeJetData.fw j (c.κ j ^ 6) := (fs_low t).mono fun j l =>
    have a : ∀ y, w j y ∈ NodeJetData.fw j (c.κ j ^ 6) := fun y => (isFiltration_wittDegreeSubgroup _).1 (l.1 _).1 (NodeJetData.aeval_hasseDeriv_mem_filtration (isFiltration_wittDegreeSubgroup _) _ nodeCoordinate_mem_filtration_one _)
    ⟨fun y => by dsimp only [b]; cases ς.π j y; exacts [zero_mem _, a _], fun y => by
      dsimp only [b₁]; rw [Finset.sum_apply]; exact sum_mem fun z _ => by rw [Pi.single_apply]; split_ifs; exacts [a _, zero_mem _]⟩
  have hu : ∀ b : ∀ j, c.LevelRowIndex j → _, (∀ᶠ j in c.UU, ∀ y, b j y ∈ NodeJetData.fw j (c.κ j ^ 6)) → IsSmallDegreeUnit (v := v) (V := c.V) fun j => tc c j i (b j) := fun b h => (h.and d).mono fun j h =>
    ⟨isUnit_affineTranslation _ _, _, h.2, fun y => ⟨NodeJetData.one_mem' ((isFiltration_wittDegreeSubgroup _).1 (Nat.zero_le _) (isFiltration_wittDegreeSubgroup _).2.1) y, fun z => by dsimp only [tc]; split_ifs; exacts [h.1 y, zero_mem _]⟩⟩
  have u₂ : IsSmallDegreeUnit h₂ := hu _ (hw.mono fun j h y => by split_ifs; exacts [sub_mem (h.1 y) (h.2 y), zero_mem _])
  have f₂ := P.fix u₂ fun j y => ⟨funext fun _ => one_eq_pi_single, funext fun z => by dsimp only [h₂, tc]; split_ifs with _ e; exacts [e y, rfl, rfl]⟩
  have eg : (fun j ω α => Cx.col (c := c) (true, i, 1) j ω • r.AuxiliaryBranchFamily j (t j ·) α) = fun j ω α => c.ξ j ((), Fin.ofNat _ i) ω • r.AuxiliaryBranchFamily j (t j ·) α := by simp [Cx.col]
  have f₁ := (congrArg _ (P.add ⟨eg ▸ fr_col O.1 _, fs_lo O t⟩)).trans (P.move_nodes_eq _ _ (n := i + 1) (.of_forall fun j => Nat.lt_succ_of_le (Nat.mod_le _ _))
    (((fs_low t).and d).mono fun j h α => (Nat.mul_le_mul_right _ (h.1.1 α).1).trans h.2))
  rw [e₁, ← eg] at f₁
  have R := (vL v _).ren a (ψq ς.p ς.o ς.Dk (t · ·)) (gs r N i (t · ·)) _ M
  obtain ⟨p₁, v₁⟩ := value_transport_eq_op P.toBk (hu _ (hw.mono fun _ h => h.2)) (ψq ς.p ς.o ς.Dk (t · ·)) R.1
  obtain ⟨p₂, v₂⟩ := value_transport_eq_op P.toBk u₂ (ψq ς.p ς.o ς.Dk (t · ·)) M
  rw [(qC (p₂.mul p₁) ?_).2, lw.op_mul _ _ p₂ p₁, ← R.2, ← v₁]
  · exact (congrArg _ (congrArg _ f₁)).trans (v₂.symm.trans (congrArg _ f₂))
  filter_upwards [ς.ok.2.2.2.2.2.2.2.2.2, P.i] with j z I
  rw [aM, aM, ← Vl.atM_mul, tM, tM, ← tauM_mul, affineTranslation_mul, if_pos fun y => by simp [b, b₁, z.1, Pi.single_apply, I.eq_iff], sub_add_cancel]
  refine (show _ = via (jetMatrixRepresentation _ _) ((tauM v j _).map ((ς.Dk j).ev (t j ·))) from rfl).trans (congrArg _ ((tauM_map v j _ _).trans (congrArg _ ((affine_map_frameCoordinate _ _ _).trans
    (congrArg (tc c j i) (funext fun y => ?_))))))
  dsimp only [b, Function.comp]
  cases ς.π j y
  · exact map_zero _
  · exact eval_hasseDeriv_eq_wittJet _ _ _
theorem xx [Nonempty c.V] (two : ∀ᶠ j in c.UU, 2 ≤ m j) {z} (e : z = tb v a (nab v D) (wid (NodeModuleSystem v) a (XX v (rw 0) a true))) : St₁ z ∧ ς.mv N (ς.Ξ z) = ς.Ξ z := by
  obtain ⟨-, -, -, -, sp, so, -, ⟨θ, R⟩, -, ok⟩ := ς.ok
  have M : (NodeModuleSystem v).Mod a (XX v (rw 0) a true) := ((vL v _).const a (JetModuleFamily _ a) _).1
  obtain ⟨f₁, f₂, st, C⟩ := thinMap_induced_point R M
  have Q := qx _ _ _ (FrameProductIndex v) (fil ς)
  obtain ⟨y, Y⟩ := xi_op (S := NodeModuleSystem v) Q (stable_induced M).1
  have s : ∀ θ : c.ChartMatrixType (FrameProductIndex v) (FrameProductIndex v), a.HasLittleODegrees θ → a.HasLittleODegrees (Lf.rq v θ) := fun θ s ε p => (s ε p).mono fun j h x y u => le_trans (Nat.cast_le.2 (deg_map _ _ _)) (h x y u)
  obtain ⟨q₁, y₁⟩ := Y _ (s _ R.1) R.2.2.1
  obtain ⟨q₂, y₂⟩ := Y _ (s _ R.2.1) R.2.2.2.1
  obtain ⟨Z, hZ⟩ := Lf.exists_fun_eventually_of_eventually_exists (r := fun j (Z : (Ax → ℕ) → Matrix ((FrameProductIndex v).ι j × c.β.ι j) ((FrameProductIndex v).ι j × c.β.ι j) (Aj Ax n (v j).k) × (c.LevelRowIndex j → Wt v j (Aj Ax n (v j).k))) => ∀ t,
      mB (kU _ ς.Dk) (evθ ς.Dk (Lf.rq v θ.2)) j t = (Z t).1 * mB (kU _ ς.Dk) (evθ ς.Dk (Lf.rq v θ.1)) j t ∧
      (∀ y x, ¬(br y.2 ↔ br x.2) → (Z t).1 y x = 0) ∧ sI (ς.Dk j) (ς.τ j t) * (Z t).1 = (Z t).1 * sI (ς.Dk j) (tauM v j (tc c j i (Z t).2)) ∧
      ∀ x, (Z t).2 (rw 0 j x) ∈ VI _ _ (dw k true x) ⊔ Nl v j (m j / 2)) (by
    filter_upwards [ok, C, P.i] with j ⟨p, L, E, o, d, w⟩ ⟨f, b, b'⟩ I
    have := Classical.skolem.1 (lev o w I p b b')
    rwa [← d] at this)
  obtain ⟨q₃, y₃⟩ := quasiInvertible_op_congr (t' := mB (fun j t => (Z j t).1) (mB (kU _ ς.Dk) (evθ ς.Dk (Lf.rq v θ.1)))) q₂ (hZ.mono fun j h => funext fun t => (h t).1)
  have qT := (blockValue_factors_of_mul q₃).1
  have Ξ : ς.Ξ z = (NodeModuleSystem v).op _ (ς.Ξ (wid (NodeModuleSystem v) a (XX v (rw 0) a true))) := (congrArg _ (e.trans f₂)).trans (y₂.trans ((congrFun y₃ _).symm.trans
    (((blockValue_mul_op qT q₁).2 _).trans (congrArg _ (y₁.symm.trans (congrArg _ f₁))))))
  have u' := us (fun j t => tauM v j (tc c j i (Z j t).2)) fun _ _ => tauM_unit (isUnit_affineTranslation _ _)
  have b : ∀ᶠ j in c.UU, ∀ y x, bb ς.p r.a ς.o (ι := FrameProductIndex v) (fun j t => (Z j t).1) j y x ≠ 0 → dB ς.p ς.o r.a _ j y = dB ς.p ς.o r.a _ j x := hZ.mono fun j h y x n => by
    have a : y.2.2.2 = x.2.2.2 := by_contra fun e => n (if_neg e)
    have b : br y.2.1 ↔ br x.2.1 := by_contra fun e => n ((if_pos a).trans (by dsimp only; rw [(h _).2.1 (y.1, y.2.1) (x.1, x.2.1) e, map_zero]; rfl))
    simp only [dB, a, b]
  refine ⟨e ▸ st, ?_⟩
  rw [Ξ, Sc.mv, mvB, lw.gr_op _ _ _ _ _ _ fb fb qT (b.mono fun j b => ⟨fun y x => ⟨fun l => by_contra fun n => l.ne (b y x n), by
    split_ifs with e; exacts [rfl, by_contra fun n => e (b y x n)]⟩, fun y x n => fb j _ _ (b y x n)⟩),
    sq (us ς.τ fun _ _ => tauM_unit (isUnit_affineTranslation _ _)) qT qT u' (nrE (hZ.mono fun j h => by
      rw [sheetMatrix_eq, sheetMatrix_eq]; exact (localBlockMatrix_mul _ _).trans ((congrArg _ (funext fun t => (h t).2.2.1)).trans (localBlockMatrix_mul _ _).symm)))]
  refine congrArg _ (move_induced_of_block_values M Q (fun h => rename_fixes_point P _ (pi_preserves O.1 h).2) u' fun t _ => ?_)
  have := fr_col (i := i) O.1 fun j => r.AuxiliaryBranchFamily j (t j ·)
  rw [XX, ((vL v _).const a _ _).2, rename_fixes_point P _ (rename_eq_of_on_of_free (P.M.add N _ _ this this).1 P.fr)]
  exact higherJets_matrix_fixed P sp so two rfl (hZ.mono fun j h => (h _).2.2.2)
end Lx
open Lx Cx Rc Classical in
theorem move_keeps_node_point_and_higher_jets (hR : RegisterStatement) (hM : StablePointsAreSplitModules) : BranchTransferFourthStatement ∧ BranchTransferFifthStatement := by
  constructor <;> intro k A dg 𝒮 𝒮₁ <;>
  filter_upwards [hR k A dg 𝒮 𝒮₁, hM k A dg 𝒮 𝒮₁] with C hR hM K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ _ _ N e G O S Z s W m m' h r i D₀ 𝒥 H z a₀ y I <;>
  filter_upwards [(hR _ _ _ c.toRc e₁ e₂ e₃ e₄).2, hM _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e G O S Z s W m m' h r i D₀ 𝒥 H z a₀ y I, I.2.2] with v R M w T D a q ς x e <;>
  have P : NodeJetData.Pt v (Cx.rw 0) N a a₀ q (c.red v y) := ⟨⟨ς.ok.1, ς.ok.2.2.1, (R _ _ 0 rw_inj NodeJetData.adm0).qi⟩, Rc.nms, rw_inj, O.1.mono fun j o s m => Finset.disjoint_left.1 o m
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))), fun f => R _ _ f rw_inj, NodeJetData.mod_red (c.g.r.D v) I.2.1, w⟩
  · exact e ▸ lq P ς O (M T D a q ς).1 (fun τ h => De.qU (((M T D a q ς).2.1 _ τ).mono fun j u => by convert u (h j)))
  · refine xx P ς O (M T D a q ς).1 (fun τ h => De.qU (((M T D a q ς).2.1 _ τ).mono fun j u => by convert u (h j))) ?_ e
    filter_upwards [z, c.κ_le, c.κ_top.eventually_ge_atTop 2] with j z a b
    exact (b.trans ((Nat.le_self_pow (by have := c.E_pos; omega) _).trans a)).trans z.1
theorem move_keeps_node_point (hR : RegisterStatement) (hM : StablePointsAreSplitModules) : BranchTransferFourthStatement := (move_keeps_node_point_and_higher_jets hR hM).1
theorem move_keeps_higher_jets (hR : RegisterStatement) (hM : StablePointsAreSplitModules) : BranchTransferFifthStatement := (move_keeps_node_point_and_higher_jets hR hM).2

end TranscendenceDegreeOne.E
