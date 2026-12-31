import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseOverField
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.ReductionAndCopies
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.SplitPointsOnCover
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.PointsOnBlocks

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Xs
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx)
open JetTheory (NameSampleSpace)
open PeriodBoundJetGap (Fld)
open HadamardCones (Perp)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
theorem perp_of {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] {s : ℕ → X} {i : ℕ} {A : ∀ M, Fin M → Set X} {B : ℕ → Set X} (a : ∀ M r, IsClosedUnderAddSmul (A M r)) (b : ∀ M, IsClosedUnderAddSmul (B M))
    (m : ∀ M (r : Fin M), s r ∈ A M r) (u : ∀ M (r : Fin M), (r : ℕ) ≠ i → A M r ⊆ B M) (o : ∀ M l, ∀ x ∈ A M ⟨i, l⟩, ∀ y ∈ B M, ip x y = 0) : Perp {s i} (s '' {i}ᶜ) := by
  have o : ∀ x ∈ {y | ∀ M l, y ∈ A M ⟨i, l⟩}, ∀ y ∈ {y | ∀ᶠ M in atTop, y ∈ B M}, ip x y = 0 := fun x p y q =>
    let ⟨M, q, l⟩ := (Eventually.and q (eventually_gt_atTop i)).exists; o M l x (p M l) y q
  have l : {s i} ⊆ {y | ∀ M l, y ∈ A M ⟨i, l⟩} := Set.singleton_subset_iff.2 fun M l => m M ⟨i, l⟩
  have l' : s '' {i}ᶜ ⊆ {y | ∀ᶠ M in atTop, y ∈ B M} := by
    rintro _ ⟨r, n, rfl⟩
    exact (eventually_gt_atTop r).mono fun M l => u M ⟨r, l⟩ n (m M ⟨r, l⟩)
  exact .of_le (K := {y | ∀ M l, y ∈ A M ⟨i, l⟩}) (K' := {y | ∀ᶠ M in atTop, y ∈ B M}) ⟨fun _ _ => (a _ _).zero, fun r _ p M l => (a _ _).smul r (p M l), fun _ p _ q M l => (a _ _).box (p M l) (q M l)⟩
    ⟨Eventually.of_forall fun _ => (b _).zero, fun r _ p => Eventually.mono p fun _ => (b _).smul r, fun _ p _ q => (Eventually.and p q).mono fun _ p => (b _).box p.1 p.2⟩
    l l' (fun x p y q => (o x (l p) y (l' q)).ge) fun x p y q => (o x p y q).le
section
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F}
  {σ σ' : Type} [Fintype σ] [Fintype σ'] {ι : ExponentialSizeIndexSets c.b} {D : σ → ℕ}
theorem tau_perm (j) (R : Type) [CommRing R] (f : c.LevelRowIndex j → c.LevelRowIndex j) :
    tauM v j (R := R) (Aff.map (Int.castRingHom _) (.lin (mx ℤ f)ᵀ)) = affM v j fun _ => .lin (mx R f)ᵀ := by
  have b : ∀ (S : Type) [CommRing S] y e, big (C := c.Co j) (.lin (mx S f)ᵀ) y e = if e = (f y.1, y.2) then 1 else 0 := fun S _ y e => by
    by_cases h : e.1 = f y.1 <;> simp [big, Aff.lin, mx, one_apply, Prod.ext_iff, h, eq_comm]
  rw [lin_map, transpose_map, MumfordTateTateForms.N.map_functionMatrix]
  refine congrArg (matP _ _) (MvPolynomial.algHom_ext fun y => ?_)
  simp only [MumfordTateTateForms.AW.tau, MumfordTateTateForms.AW.aff, MvPolynomial.aeval_X, b, apply_ite (WittVector.map _), apply_ite MvPolynomial.C, map_one, map_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact (congrArg (WittVector.coeff · _) ((congrArg _ (map_zero _)).trans (add_zero _))).trans ((MumfordTateTateForms.AW.universalWitt_coeff _ y.2.2).trans ((congrArg _ (map_zero _)).trans (add_zero _)).symm)
variable (I : c.WindowInRange v)
include I
theorem vectorPoint_split_range {V : U.IntegerVariableFamily ι σ} (h : IntegerFamilyCondition v V) (e : σ' ↪ σ) (p : σ → Prop) [DecidablePred p] (hp : ∀ α, p α ↔ α ∈ Set.range e) :
    zp v (ι := ι) (fun α => if p (e α) then D (e α) else 0) (fun j s α => V j s (e α)) ⊞₂ zp v (fun α => if p α then 0 else D α) V = zp v D V := by
  obtain ⟨E, w⟩ := IntegerFamilyCondition.wh I h
  have h' : IntegerFamilyCondition v (ι := ι) fun j s α => V j s (e α) := h.mono fun _ ⟨_, u⟩ => ⟨_, u.sub e.injective⟩
  refine Eq.trans ?_ ((integerPoint_eq_residuePoint I h w).trans (residuePoint_eq_box_split I p)).symm
  rw [integerPoint_eq_residuePoint I h w, integerPoint_eq_residuePoint I h' (w.sub e.injective)]
  exact congrArg (· ⊞₂ _) (residuePoint_eq_comp_embedding I (jetFamilyCondition_of_whole w) e fun α n => (hp α).1 (by_contra fun z => n (if_neg z))).symm
theorem row_atom_orthogonal {V : ℕ → U.IntegerVariableFamily ι σ} (h : ∀ M, IntegerFamilyCondition v (ι := ι) fun j s (p : Fin M × σ) => V p.1 j s p.2) (i : ℕ) : Perp {zp v D (V i)} ((fun i => zp v D (V i)) '' {i}ᶜ) := by
  choose E w using fun M => IntegerFamilyCondition.wh I (h M)
  let E₁ : ∀ M, Fin M → Hwq v ι σ := fun M a j s α => E M j s (a, α)
  let E₂ : ∀ M, Hwq v ι {p : Fin M × σ // (p.1 : ℕ) ≠ i} := fun M j s p => E M j s p.1
  refine perp_of (s := fun i => zp v D (V i)) (A := fun M a => CA (E₁ M a)) (B := fun M => PlacePointSet v (tup (E₂ M))) (fun M a => convex_firstJetSet (E := E₁ M a)) (fun M => convex_secondJetSet (Z := tup (E₂ M)))
    (fun M a => ?_) (fun M a n => subset_of_funOf (E := E₁ M a) (Z := tup (E₂ M)) fun _ _ _ _ e => funext fun α => congrFun e ⟨(a, α), n⟩) fun M l =>
    orth (E := E₁ M ⟨i, l⟩) (Z := tup (E₂ M)) ((jetFamilyCondition_of_whole (w M)).mono fun _ u => indep_of_uniform u (e := fun α => (⟨i, l⟩, α)) (e' := fun p : {p : Fin M × σ // (p.1 : ℕ) ≠ i} => p.1) ?_)
  · have q : Function.Injective fun α : σ => (a, α) := fun _ _ => congrArg Prod.snd
    have h' : IntegerFamilyCondition v (V a) := (h M).mono fun _ ⟨_, u⟩ => ⟨_, u.sub q⟩
    exact Set.mem_of_eq_of_mem (integerPoint_eq_residuePoint I (E := E₁ M a) h' ((w M).sub q)) (jetPoint_mem_firstJetSet I)
  rintro (a | ⟨a, p⟩) (b | ⟨b, q⟩) e
  exacts [congrArg _ (congrArg Prod.snd e), (q (congrArg (·.1.1) e).symm).elim, (p (congrArg (·.1.1) e)).elim, congrArg _ (Subtype.ext e)]
omit I
theorem adm0 : c.Adm (σ := σ) 0 := ⟨0, .of_forall fun _ => ⟨∅, fun _ _ _ _ => rfl, by simp⟩⟩
theorem perm_unit {L : Type} [Fintype L] [DecidableEq L] (f : L ≃ L) (R : Type) [CommRing R] : IsUnit (mx R f)ᵀ := .of_mul_eq_one _ (NodeJetData.mxT f.injective)
variable {ρ ρ' : ∀ j, σ → c.LevelRowIndex j} (Q : RegQ v σ ρ 0)
include Q
theorem nz_perm (b : ∀ α, D α ≤ 2 * k) (f : ∀ j, c.LevelRowIndex j ≃ c.LevelRowIndex j) (e : ∀ j α, f j (ρ j α) = ρ' j α) :
    (c.pl v).S.op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) (fun j => affM v j fun _ => .lin (mx (v j).k (f j))ᵀ) (nz v D (c.sg ρ) 0) = nz v D (c.sg ρ') 0 := by
  have z : (fun j α ω => ∑ s, (Aff.lin (mx ℤ (f j))ᵀ : c.LevelAffineMap j ℤ).b (ρ j α) s * c.ξ j s ω) = 0 := funext₃ fun _ _ _ => Finset.sum_eq_zero fun _ _ => zero_mul _
  have := Q.int D (fun j => .lin (mx ℤ (f j))ᵀ) b (.of_forall fun j z => (Nat.prime_iff_prime_int.1 (v j).p.2).not_unit
    (isUnit_of_dvd_unit z ((isUnit_iff_isUnit_det _).1 (perm_unit _ ℤ)))) (z ▸ adm0)
  refine (congrArg ((c.pl v).S.op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) · _) (funext fun j => (tau_perm j _ _).symm)).trans (this.trans (congrArg₂ (nz v D) (funext₃ fun j α y => ?_) ?_))
  · simp [Aff.lin, mx, Rc.sg, Pi.single_apply, e]
  · exact (zero_add _).trans z
theorem node_map_isometry : Iso (NodeJetData.jetBlockAux v) := by
  obtain ⟨η, q, E⟩ := NodeJetData.inv_op (c.pl v).S Q.qi
  rw [NodeJetData.jetBlockAux, E]; exact (c.pl v).S.op_iso η q
include I
theorem nz_two (e : σ' ↪ σ) (p : σ → Prop) [DecidablePred p] (hp : ∀ α, p α ↔ α ∈ Set.range e) {D₁ D₂ ρ₁} (a : D₁ = fun α => if p (e α) then D (e α) else 0)
    (b : D₂ = fun α => if p α then 0 else D α) (r : ρ₁ = fun j α => ρ j (e α)) : nz v D₁ (c.sg ρ₁) 0 ⊞₂ nz v D₂ (c.sg ρ) 0 = nz v D (c.sg ρ) 0 := by
  subst a b r
  exact ((node_map_isometry Q).box _ _).symm.trans (congrArg (NodeJetData.jetBlockAux v) (vectorPoint_split_range I (V := fun j s α => form j (node v j s) (c.sg ρ j α) + 0) Q.hat e p hp))
omit Q in
theorem nz_perp {ρ : ℕ → ∀ j, σ → c.LevelRowIndex j} (Q : ∀ M, RegQ v (Fin M × σ) (fun j p => ρ p.1 j p.2) 0) (i : ℕ) :
    Perp {nz v D (c.sg (ρ i)) 0} ((fun i => nz v D (c.sg (ρ i)) 0) '' {i}ᶜ) := by
  have := (row_atom_orthogonal I (D := D) (V := fun i j s α => form j (node v j s) (c.sg (ρ i) j α) + 0) (fun M => (Q M).hat) i).image (node_map_isometry (Q 0))
  rw [Set.image_singleton, Set.image_image] at this
  exact this
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {a : BoxSides c.b c.V} {ι κ ν : ExponentialSizeIndexSets c.b}
  {σ : Type} [Fintype σ] {ρ : ∀ j, σ → c.LevelRowIndex j} {d : σ → ℕ}
section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily}
theorem row_widenedCopy_isometry : Iso (cn S a (M := ι)) := (lw.cp_iso _).comp ((lw.cp_iso _).comp
  ((lw.op_iso _ (quasiInvertible_of_equiv (ι := ι.mul c.Fx) (κ := c.Fx.mul ι) fun _ => Equiv.prodComm _ _)).1.comp (lw.cp_iso _)))
theorem operator_embedding_comm {t : Mat R ι ι} (q : S.AsymptoticMatrixCondition t) (w) : o₂ S a (o1 c.Fx t) (cn S a w) = cn S a (S.op t w) := by
  obtain ⟨⟨-, p⟩, b⟩ := sub (S := S) (s := k1 c.Fx t) (t := o1 c.Fx t) (fun _ => Equiv.prodComm _ _) (fun _ => Equiv.prodComm _ _) (fun _ _ _ => mul_comm _ _) (.inl (qk q))
  exact (op_kroneckerOne_copies (qk p) 1 _).trans (congrArg _ ((op_kroneckerOne_copies p 1 _).trans (congrArg _ ((b _).symm.trans (congrArg _ (op_kroneckerOne_copies q _ _))))))
end
theorem row_widen_copy_one_eq (y : (NodeModuleSystem v).X ι) : wid (NodeModuleSystem v) a ((NodeModuleSystem v).cp 1 y) = cn (NodeModuleSystem v) a y := (Nw.widen_eq₂ _).trans (Nw.splitPoint_aux_eq _).symm
theorem sm0 (i : ∀ᶠ j in c.UU, (ρ j).Injective) : c.Sm' (c.sg ρ) 0 :=
  FormSmallnessCondition.sm' ⟨adm0, (i.and eventually_abs_rowForm_le_pow).mono fun _ a => ⟨linearIndependent_pi_single_intCast a.1, fun α => ⟨a.2 _ α, fun _ => by simp⟩⟩⟩
theorem isometry_of_representsInCoordinates {h : Cx.ChartAuxiliaryType v} (p : ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v h) θ) : Iso (tb v a h) := by
  obtain ⟨-, -, q₁, q₂, -⟩ := epsilon_spec p
  obtain ⟨η, q, e⟩ := NodeJetData.inv_op (c.pl v).S q₁
  exact Iso.comp (e ▸ (c.pl v).S.op_iso η q :) (lw.op_iso _ q₂).1
theorem triangular_fixes_widenedCopy (H : c.Regs) (I : c.WindowInRange v) (G : c.cov.Good a) (i : ∀ᶠ j in c.UU, (ρ j).Injective) (Gh : GhS v (c.sg ρ) 0) (b : HullContext.DepthCondition k d) {h : Cx.ChartAuxiliaryType v}
    (p : ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v h) θ) (s : ∀ᶠ j in c.UU, (h j).b = 0 ∧ ∀ α y, ((h j).a - 1) (ρ j α) y ≠ 0 → ∃ γ, y = ρ j γ ∧ d α ≤ d γ) :
    tb v a h (cn (NodeModuleSystem v) a (nz v d (c.sg ρ) 0)) = cn (NodeModuleSystem v) a (nz v d (c.sg ρ) 0) := by
  obtain ⟨Ψ, F⟩ := full_ex' G
  have V := c.bk.const (e := a) Ψ (ind c.S (c.S.op (ι := P v) (κ := P v) (fun j => gamM v j _) (wd v 0 d (c.sg ρ) 0))) G
  obtain ⟨⟨θ, R⟩, e⟩ := reduction_move_of_representsInCoordinates p (c.bk.into _ _ _ V).1
  rw [← Gh.wd 0 d fun α => (zero_add _).trans_le (b α), ← reduction_extendPoint]
  refine e.trans (congrArg _ (F.inj ?_ V))
  have o : ∀ ι : ExponentialSizeIndexSets c.b, vi Ψ.ψ (fun _ => 1 : Mat _ ι ι) = fun _ => 1 := fun ι => funext fun j => (blockMatrixHom _ _).map_one
  have o' : vi Ψ.ψ (o1 (κ := P v) (μ := P v) c.Fx fun _ => 1) = fun _ => 1 := (congrArg _ (funext fun _ => one_kronecker_one)).trans (o _)
  have := op_induced_eq_of_op_eq (r := Ψ.ψ) (t := fun j => tauM v j (h j)) (t' := fun _ => 1) (R.val G F).1 (by rw [o']; exact q1)
    (w := c.S.op (ι := P v) (κ := P v) (fun j => gamM v j _) (wd v 0 d (c.sg ρ) 0)) (w' := c.S.op (ι := P v) (κ := P v) (fun j => gamM v j _) (wd v 0 d (c.sg ρ) 0)) fun q _ => ?_
  · rw [o', lw.op_one] at this
    exact this ▸ R.mv_val F V
  rw [o, lw.op_one]
  have z := viaRepresentation_int_matrix (r := Ψ.ψ) (γZ v)
  rw [ci_γ, ci_γ] at z
  refine lift₁ c.K.S (a := vi (ι := P v) (κ := P v) Ψ.ψ fun j => affM v j (gh v (h j))) q (.unit (H.alg v I).1.gam) (fun j => ?_) fun q => ?_
  · exact (congrArg (_ * ·) (congrFun z j).symm).trans (((via_mul _ _ _).symm.trans ((congrArg _ (tauM_gamM v j _)).trans (via_mul _ _ _))).trans (congrArg (· * _) (congrFun z j)))
  refine (boxSum_map_auxiliary ((c.K.S.op_iso _ q).comp (lw (S := c.S).cp_iso _)) _ fun r l => ?_).trans (boxSum_map_auxiliary (lw (S := c.S).cp_iso _) _ fun _ _ => rfl).symm
  refine (H.hon v I _ r l _ _ ((sm0 i).sub _)).2.span { ν := _, 𝔞 := c.cov.S, r := Ψ.ψ } (fun j => gh v (h j)) q ((s.and eventually_abs_rowForm_le_pow).mono fun j s α => ⟨s.2 _ _, ?_, ?_⟩)
  · rw [single_vecMul_eq_row₂]; exact funext fun y => (congrArg (WittVector.ghostComponent r) (congrFun₂ s.1.1 _ y)).trans (map_zero _)
  rw [single_vecMul_eq_row₂, pi_eq_sum_univ' (((gh v (h j) r).a - 1) _)]
  refine sum_mem fun y _ => ?_
  by_cases m : ((h j).a - 1) (ρ j α) y = 0
  · rw [show ((gh v (h j) r).a - 1) _ y = 0 from (affineCoordinate_map _ (_, .inl y)).trans ((congrArg _ m).trans (map_zero _)), zero_smul]; exact zero_mem _
  · obtain ⟨γ, rfl, u⟩ := s.1.2 _ _ m
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨γ, Nat.zero_le _, α.2.2.trans_le (Nat.add_le_add_left u _)⟩, rfl, funext fun _ => by simp [Rc.sg, Pi.single_apply]⟩)
theorem lex_bd {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (x : V → Fin m) : lex x < card (V → Fin m) := (Fin.isLt _).trans_eq (by simp)
theorem lex_zero {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} [NeZero m] : lex (0 : V → Fin m) = 0 := by simp [lex, finPiFinEquiv_apply]
variable [Fact l.Prime]
theorem rw_inj (M : ℕ) : ∀ᶠ j in c.UU, Function.Injective fun p : Fin M × TaylorIndex₂ k c.V c.σU => rw (c := c) p.1 j p.2 := by
  filter_upwards [c.J_top.eventually_ge_atTop (M * card (c.V → Fin (2 * k)))] with j h p p' e
  have b : ∀ p : Fin M × TaylorIndex₂ k c.V c.σU, p.1 * card (c.V → Fin (2 * k)) + lex p.2.2 < c.J j := fun p =>
    ((Nat.add_lt_add_left (lex_bd _) _).trans_le ((add_one_mul _ _).ge.trans (Nat.mul_le_mul_right _ p.1.2))).trans_le h
  have f : p.1 * card (c.V → Fin (2 * k)) + lex p.2.2 = p'.1 * card (c.V → Fin (2 * k)) + lex p'.2.2 :=
    (Nat.mod_eq_of_lt (b p)).symm.trans ((congrArg (·.2.1) e).trans (Nat.mod_eq_of_lt (b p')))
  have u := congrArg (· % card (c.V → Fin (2 * k))) f
  simp only [Nat.mul_add_mod_of_lt (lex_bd _)] at u
  rw [u] at f
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (lex_bd p.2.2)) (Nat.add_right_cancel f)))
    (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Vl.lex_inj.1 u))
theorem rw_inj₀ : ∀ᶠ j in c.UU, Function.Injective (rw (c := c) 0 j) := (rw_inj 1).mono fun _ h x y e => congrArg Prod.snd (@h (0, x) (0, y) e)
theorem row_atoms_swap_lemma {d} (Q : RegQ v _ (rw (c := c) 0) 0) (b : HullContext.DepthCondition k d) (i) : sw v a i (cn (NodeModuleSystem v) a (nz v d (c.sg (rw 0)) 0)) = cn (NodeModuleSystem v) a (nz v d (c.sg (rw i)) 0) := by
  let f : ∀ j, c.LevelRowIndex j ≃ c.LevelRowIndex j := fun j => (Equiv.refl _).prodCongr (.addRight (Fin.ofNat _ (i * card (c.V → Fin (2 * k)))))
  exact (operator_embedding_comm (t := fun j => affM v j fun _ => .lin (mx (v j).k (f j))ᵀ) (qU (.of_forall fun j => affM_unit v j (Pi.isUnit_iff.2 fun _ => (perm_unit _ _).map Aff.lin))) _).trans
    (congrArg (cn (NodeModuleSystem v) a) (nz_perm Q b f fun j α => Prod.ext rfl (Fin.ext (by simp [f, rw, Fin.val_add, add_comm]))))
theorem xs (H : c.Regs) (I : c.WindowInRange v) (Gh : ∀ (σ : Type) [Fintype σ] (e : c.Fm σ) f, c.Sm' e f → Ind (c := c.toRc) (fun j => (v j).p) e → GhS v e f)
    (Q : ∀ (σ : Type) [Fintype σ] (ρ : ∀ j, σ → c.LevelRowIndex j) f, (∀ᶠ j in c.UU, Function.Injective (ρ j)) → c.Adm f → RegQ v σ ρ f) {N' e} {κ : ThinCarrierChartShear N' v} (t : κ.ThinCarrierOverSide e) : Cx.RowAtomsProperty t := by
  rintro _ rfl
  have : NeZero (2 * k) := ⟨by have := c.pos; omega⟩
  have G : c.cov.Good t.a := c.good _ ((t.hi.1.and (c.τ_sc 3 (i := 1) (by omega)).lt).mono fun j h i => (h.2.le.trans (h.1 _).2.2.1).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (v j).p.2.pos _)).trans_eq (h.1 _).2.1.symm))
  have b : HullContext.DepthCondition k (dw (V := c.V) (σ := c.σU) k false) := fun x => by simp [dp]
  have r : ∀ j (α : c.σU), rw 0 j (α, 0) = (Uz δ).at _ α := fun j α => by simp [rw, lex_zero, Lt.at]
  have s : ∀ j y z, ((nab v κ.D j).a - 1) y z ≠ 0 → (∃ x, x.2 ≠ 0 ∧ y = rw 0 j x) ∧ ∃ α, z = rw 0 j (α, 0) := fun j y z h => by
    rw [show (nab v κ.D j).a - 1 = -_ from sub_sub_cancel_left _ _, neg_apply, neg_ne_zero, Matrix.sum_apply] at h
    obtain ⟨x, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.sum_apply] at h
    obtain ⟨α, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at h with o
    · exact (h rfl).elim
    · have := (ite_ne_right_iff.1 h).1
      exact ⟨⟨x, fun e => o (e ▸ lex_zero), this.1.symm⟩, α, this.2.symm.trans (r j α).symm⟩
  have i : ∀ᶠ j in c.UU, Function.Injective ((Uz δ).at (g := g) (δ := δ) (c.J j)) := .of_forall fun _ _ _ h => Subtype.ext (congrArg Prod.fst h)
  have f₁ := triangular_fixes_widenedCopy H I G rw_inj₀ (Gh _ _ _ (sm0 rw_inj₀) (independent_rowForm rw_inj₀)) b t.ch.2.1 (.of_forall fun j => ⟨rfl, fun α y h =>
    let ⟨γ, e⟩ := (s j _ _ h).2; ⟨_, e, (b α).trans_eq (by simp [dp])⟩⟩)
  have f₂ := triangular_fixes_widenedCopy (d := fun _ => 2 * k) H I G i (Gh _ _ _ (sm0 i) (independent_rowForm i)) (fun _ => le_rfl) t.ch.2.1 (rw_inj₀.mono fun j u => ⟨rfl, fun α y h =>
    let ⟨x, o, e⟩ := (s j _ _ h).1; (o (congrArg Prod.snd (u ((r j α).trans e))).symm).elim⟩)
  have Q₀ := Q _ _ _ rw_inj₀ adm0
  have w := nz_two I (D := dw k false) Q₀ ⟨fun α => (α, 0), fun _ _ => congrArg Prod.fst⟩ (fun x => ∑ u, (x.2 u : ℕ) = 0) (fun x => ⟨fun h => ⟨x.1, Prod.ext rfl
    (funext fun u => Fin.ext (Finset.sum_eq_zero_iff.1 h u (Finset.mem_univ _)).symm)⟩, fun ⟨_, h⟩ => h ▸ Finset.sum_const_zero⟩) (D₁ := fun _ => 2 * k) (D₂ := dw k true) (ρ₁ := fun _ => (Uz δ).at _) (funext fun _ => by simp [dp])
    (funext fun _ => by simp [dp]) (funext₂ fun j α => (r j α).symm)
  have p := fun i => (nz_perp I (D := dw k false) (ρ := rw) (fun M => Q _ _ _ (rw_inj M) adm0) i).image (row_widenedCopy_isometry (S := NodeModuleSystem v) (a := t.a))
  simp only [Set.image_singleton, Set.image_image] at p
  rw [XX, XX, row_widen_copy_one_eq, row_widen_copy_one_eq, funext (row_atoms_swap_lemma Q₀ b)]
  refine ⟨?_, f₁, (HadamardCones.perp_range_and_flat_range (B := ∅) _ fun i => by rw [Set.union_empty]; exact p i).2, fun i i' o =>
    p i _ (HadamardCones.sub_co _ rfl) _ (HadamardCones.sub_co _ ⟨i', o.symm, rfl⟩)⟩
  exact (congrArg (· ⊞₂ _) f₂.symm).trans (((isometry_of_representsInCoordinates t.ch.2.1).box _ _).symm.trans ((congrArg (tb v t.a _) ((row_widenedCopy_isometry.box _ _).symm.trans (congrArg (cn (NodeModuleSystem v) t.a) w))).trans f₁))
end Xs
theorem eXsStmt_of (r : PartsDef34) : TieOverFieldFourthPart := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [r k A dg 𝒮 𝒮₁] with C r _ _ _ _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ _ _ _ _ _ _ _ _ _ _
  replace r := r _ _ _ c.toRc e₁ e₂ e₃ e₄
  filter_upwards [r.gh, Rc.most_in, r.reg.2] with v G I Q _ _ t using Xs.xs r I G Q t

end TranscendenceDegreeOne.E
