import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseOverField.GroupAverage
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseOverField
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.ChangeOfCentres
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ReadingsOnGrid
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.GridValuesInModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.Square.GridValues
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.LetterPermutations
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsAndExchanges

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx X FW TN
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂)
open HadamardCones (IsometryFamily)
namespace EL
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
def pointwiseRenamingStabilizer (I : Finset Name) : Subgroup Ren where
  carrier := {g | ∀ ω, ∀ a ∈ I, g.1 ω a = ω a}
  one_mem' _ _ _ := rfl
  mul_mem' a b ω n m := (a _ n m).trans (b ω n m)
  inv_mem' a := off_symm.2 a
def nG (I : Finset Name) : Subgroup Ren where
  carrier := {r | ∀ g ∈ pointwiseRenamingStabilizer I, r⁻¹ * g * r ∈ pointwiseRenamingStabilizer I ∧ r * g * r⁻¹ ∈ pointwiseRenamingStabilizer I}
  one_mem' g m := by simpa using m
  mul_mem' a b g m := ⟨by simpa [mul_assoc] using (b _ (a g m).1).1, by simpa [mul_assoc] using (a _ (b g m).2).2⟩
  inv_mem' a g m := by simpa using (a g m).symm
theorem mem_of_renaming {r : Ren} {I} (a : Renaming r.1 I) : r ∈ nG I := fun _ m => ⟨TN.conj a m, TN.conj (r := r⁻¹) a.inv m⟩
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {e : BoxSides c.b c.V}
  {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} (r : s.JetGridPresentation W m m' h) (N : c.PartialDegreeName c.V c.σU) {x : Src} {t : Mat (fun _ => K) (JetIndexSet (one c.b) r.o) (JetIndexSet (one c.b) r.o)}
theorem sum_of_side_bound (d : Sid e m) : Sum e r.Ψ :=
  let D : r.DD := fun _ => (nonempty_jetsOnAllBranches s.mem _).some
  ⟨_, fullGridModule D, c.d₀, ⟨_, _, cyclic_fullGridModule_admissible D d⟩, hom_g D⟩
abbrev tt (t : Mat (fun _ => K) (JetIndexSet (one c.b) r.o) (JetIndexSet (one c.b) r.o)) : Mat (fun _ => K) r.I r.I := fun j a b => if a.2.2 = b.2.2 then t j (a.1, a.2.1) (b.1, b.2.1) else 0
def SourceNameAssignment (x : Src) (a : ℕ → Ax → ℕ) : Nam c.V c.σU := fun j ω α => col (c := c) x j ω • auxiliaryTransform (a j) (r.F j α)
abbrev AA (x : Src) : RenamingFamily r.I := fun j a => N.add (SourceNameAssignment r x fun _ u => a.2.2 u) j
abbrev LL : X.IndexDegree r.I := fun _ a => equivFin _ a.2.2
theorem fA : IsConstantOnFibres (LL r) (AA r N x) := fun j a a' p => by rw [AA, (equivFin _).injective (Fin.ext p)]
theorem mv_iff {u : X₁ e} : r.ShiftMovesValuesAtMost N x u 0 ↔ ∃ t z, s.IsSheetwiseShift r.o x (M := one c.b) 1 t ∧ c.bk.Val r.Ψ u z ∧ c.S.op (tt r t) (c.S.gr (LL r) (AA r N x) z) = z :=
  exists₂_congr fun _ _ => and_congr_right fun _ => and_congr_right fun _ => dist_le_zero
variable {r}
theorem q_tt (i : s.IsSheetwiseShift r.o x 1 t) : c.S.AsymptoticMatrixCondition (tt r t) := (lw c.S).quasiIso_of_unit _ (tt r fun j => (t j)⁻¹) (i.mono fun j a => by
  have f : ∀ u u' : Matrix ((JetIndexSet (one c.b) r.o).ι j) ((JetIndexSet (one c.b) r.o).ι j) K, u * u' = 1 →
      (blockDiagonal fun _ : r.a.ix.ι j => u).submatrix (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm *
      (blockDiagonal fun _ : r.a.ix.ι j => u').submatrix (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm = 1 := fun u u' p => by
    rw [submatrix_mul_equiv, ← blockDiagonal_mul, p]
    exact (congrArg (submatrix · _ _) blockDiagonal_one).trans (submatrix_one_equiv _)
  have := (isUnit_iff_isUnit_det _).1 a.1
  exact ⟨f _ _ (mul_nonsing_inv _ this), f _ _ (nonsing_inv_mul _ this)⟩)
theorem is_form (i : s.IsSheetwiseShift r.o x 1 t) : ∀ᶠ j in c.UU, ∃ φ : (c.Gx.ι j → ℂ) → _ → _ → ℂ, (∀ u u', φ 0 u u' = 0) ∧
    ∀ a b, (t j a b : ℂ) = φ (fun σ => c.pm ℂ (s.tr x j σ) a.1.1 b.1.1) a.2 b.2 := i.mono fun j a => by
  obtain ⟨S, hS⟩ := shS_unit s.mem r.o j
  refine ⟨fun f => S⁻¹.1 * ((Matrix.of fun w w' : (c.Gx.mul r.o.ix).ι j => if w.1 = w'.1 then f w.1 * (jm (r.o.e j) (1 : PS n K) w.2 w'.2 : K) else 0) * S.1),
    fun u u' => by simp [Matrix.mul_apply], fun y z => ?_⟩
  refine congrFun₂ ((S.eq_inv_mul_iff_mul_eq (a := Matrix.of fun q q' => (t j (y.1, q) (z.1, q') : ℂ))).2 (Matrix.ext fun p q => ?_)) y.2 z.2
  have := congrFun₂ a.2 (y.1, p) (z.1, q)
  rw [Cx.one_kronecker_mul_apply, Cx.mul_one_kronecker_apply, ← hS] at this
  exact this
theorem tt_ne (i : s.IsSheetwiseShift r.o x 1 t) : ∀ᶠ j in c.UU, ∀ a b, tt r t j a b ≠ 0 → ∃ σ, c.eF j a.1.1 = c.eF j b.1.1 * PeriodBoundGradedLattices.unitOrOne₂ (s.tr x j σ) :=
  (is_form i).mono fun j ⟨ψ₁, z₁, p₁⟩ a b o => by_contra fun q => o (ite_eq_right_iff.2 fun _ => Subtype.ext ((p₁ _ _).trans (.trans (congrArg (ψ₁ · _ _)
    (funext fun σ => if_neg fun y => q ⟨σ, (c.eF j).eq_symm_apply.1 y⟩)) (z₁ _ _))))
abbrev lE (u : ∀ j, (c.AffineMapsAtLevel j)ˣ) : IndexEquiv₂ c.F₁ c.F₁ := fun j => (((c.eF j).trans (.mulLeft (u j))).trans (c.eF j).symm).prodCongr (.refl _)
theorem permMatrix_left_invariant {j} (u : ∀ j, (c.AffineMapsAtLevel j)ˣ) (w : c.AffineMapsAtLevel j) (a b) : c.pm ℂ w (lE u j a).1 (lE u j b).1 = c.pm ℂ w a.1 b.1 := by
  have : (c.eF j).symm (u j * c.eF j a.1) = (c.eF j).symm (c.eF j ((c.eF j).symm (u j * c.eF j b.1)) * PeriodBoundGradedLattices.unitOrOne₂ w) ↔ a.1 = (c.eF j).symm (c.eF j b.1 * PeriodBoundGradedLattices.unitOrOne₂ w) := by
    rw [Equiv.apply_symm_apply, (c.eF j).symm.injective.eq_iff, mul_assoc, mul_left_cancel_iff, Equiv.eq_symm_apply]
  by_cases p : a.1 = (c.eF j).symm (c.eF j b.1 * PeriodBoundGradedLattices.unitOrOne₂ w)
  exacts [(if_pos (this.2 p)).trans (if_pos p).symm, (if_neg (mt this.1 p)).trans (if_neg p).symm]
theorem tt_left (i : s.IsSheetwiseShift r.o x 1 t) (u) : ∀ᶠ j in c.UU, ∀ a b, tt r t j (lE u j a.1, a.2) (lE u j b.1, b.2) = tt r t j a b :=
  (is_form i).mono fun j ⟨ψ₁, _, p₁⟩ a b => if_congr .rfl (Subtype.ext ((p₁ _ _).trans (.trans (congrArg (ψ₁ · _ _) (funext fun σ => permMatrix_left_invariant u _ a.1 b.1))
    (p₁ (a.1, a.2.1) (b.1, b.2.1)).symm))) rfl
variable (c) in
def J₀ (I j : ℕ) : Finset Name := (Finset.univ.image fun α : c.σU => nm (l ^ c.ν j) (c.nl j (.inl ((Uz δ).at _ α)))) ∪
  (Finset.univ.filter fun s : c.toRc.Co j => I ≤ s.2).image fun s => nm (c.μ () j) (c.nc j s)
abbrev I₀ (I j : ℕ) : Finset Name := N.I j ∪ J₀ c I j
variable {I i : ℕ}
theorem col_mem (p : I ≤ i) : ∀ᶠ j in c.UU, nm (c.μ () j) (c.nc j ((), Fin.ofNat _ i)) ∈ J₀ c I j := (c.J_top.eventually_gt_atTop i).mono fun j a =>
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, p.trans_eq (Nat.mod_eq_of_lt a).symm⟩))
theorem eventually_proj_unit_mem_nameSubgroup (p : I ≤ i) (μ) : ∀ᶠ j in c.UU, ∀ σ, c.π j (PeriodBoundGradedLattices.unitOrOne₂ (s.tr (true, i, μ) j σ)) ∈ nG (I₀ N I j) := ((col_mem p).and Fsp.two).mono fun j a σ => mem_of_renaming (by
  have u : IsUnit (s.tr (true, i, μ) j σ) := (Aff.tr _).isUnit
  have q := fun ω => c.π_eq j (PeriodBoundGradedLattices.unitOrOne₂ (s.tr (true, i, μ) j σ)) ω
  have f : ∀ ω y, coord (l ^ c.ν j) (c.nl j (.inl y)) ((c.π j (PeriodBoundGradedLattices.unitOrOne₂ (s.tr (true, i, μ) j σ))).1 ω) = coord (l ^ c.ν j) (c.nl j (.inl y)) ω +
      ∑ α, (θ j σ).a y ((Uz δ).at _ α) * ((μ j * tn (fun t => (s.e t : c.Zn j)) α) * c.ξ j ((), Fin.ofNat _ i) ω) := fun ω y => (congrFun (q ω).1 y).trans (by
    rw [coe_toUnit_of_isUnit u]
    simp only [NodeClassWithJet.tr, Aff.app, one_mulVec, ← mulVec_mulVec, sum_mulVec, single_mulVec, mulVec_sum, Pi.add_apply, Finset.sum_apply, cond_true]
    refine congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
    simp [mulVec, dotProduct, Function.update_apply])
  refine rn_iff.2 ⟨fun ω z o => ?_, fun ω ω' z y o => ?_⟩
  · by_cases v : ∃ y, z = nm (l ^ c.ν j) (c.nl j (.inl y))
    · obtain ⟨y, rfl⟩ := v
      refine coord_inj a.2 ((f ω y).trans (add_eq_left.2 (Finset.sum_eq_zero fun α _ => mul_eq_zero_of_left (by_contra fun w => o ?_) _)))
      have := Ca.tens_ne (y := Uz δ) w
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨y.1, this.2.2 α.2⟩, Finset.mem_univ _,
        congrArg (fun y => nm _ (c.nl j (.inl y))) (Prod.ext rfl this.1.symm)⟩))
    · exact (q ω).2 z (not_exists.1 v)
  · by_cases v : ∃ w, y = nm (l ^ c.ν j) (c.nl j (.inl w))
    · obtain ⟨w, rfl⟩ := v
      refine coord_inj a.2 ?_
      rw [f, f, co_eq (z _ o), Rc.ξ, iv, iv, co_eq (z _ (Finset.mem_union_right _ a.1))]
    · rw [(q ω).2 y (not_exists.1 v), (q ω').2 y (not_exists.1 v), z y o])
theorem add_pt {R R' : Nam c.V c.σU} {j} (p : R j = R' j) : N.add R j = N.add R' j := by unfold PartialDegreeName.add; rw [p]
theorem eq_add_sourceNameAssignment (q : ∀ j, r.I.ι j) (j) : AA r N x j (q j) = N.add (SourceNameAssignment r x fun j u => (q j).2.2 u) j := add_pt N rfl
theorem ξ_π (j w y ω) : c.ξ j y ((c.π j w).1.symm ω) = c.ξ j y ω := congrArg (fun x : ZMod _ => (x.val : ℤ))
  (co_eq (off_symm.2 (fun ω => (c.π_eq j w ω).2) ω _ fun y z => c.nl_ne_nc j _ _ (congrArg Prod.snd z).symm))
variable [Nonempty c.V] {N} (d : c.DisjointNames N.I (Base (c := c)))
include d
theorem fr (μ a) : c.Fr N.I (SourceNameAssignment r (true, i, μ) a) := d.mono fun j d => ⟨_, fun ω ω' z => funext fun α => by
  simp only [SourceNameAssignment, Cx.col, Rc.ξ, iv, cond_true, co_eq (z (nm (c.μ () j) (c.nc j ((), Fin.ofNat _ i))) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))], d.symm⟩
theorem eventually_mem_subgroup_of_le (p : I ≤ i) (μ) : ∀ᶠ j in c.UU, ∀ a, AA r N (true, i, μ) j a ∈ nG (I₀ N I j) := E.ev_seq r.I.ne fun q =>
  have f := fr (r := r) (i := i) d μ fun j u => (q j).2.2 u
  (((Rc.nms (c := c.toRc) (V := c.V)).add N _ _ f f).2.and (col_mem p)).mono fun j a => eq_add_sourceNameAssignment N q j ▸ mem_of_renaming (a.1.2 _ fun ω ω' z => funext fun α => by
    simp only [SourceNameAssignment, Cx.col, Rc.ξ, iv, cond_true, co_eq (z _ a.2)])
theorem A_comm (μ) : ∀ᶠ j in c.UU, ∀ a : (c.AffineMapsAtLevel j)ˣ × r.I.ι j, Commute (c.π j a.1) (AA r N (true, i, μ) j a.2) := E.ev_seq (fun j => (r.I.ne j).map (1, ·)) fun q => by
  have := ((Rc.nms (c := c.toRc) (V := c.V)).comm N _ (fun j => c.π j (q j).1) (fr (r := r) (i := i) d μ fun j u => (q j).2.2.2 u) ((Fsp.π_base.and d).mono fun j a => ⟨_, a.1 _, a.2.symm⟩)).2
  refine this.mono fun j a => ?_
  rw [eq_add_sourceNameAssignment N fun j => (q j).2]
  exact a.trans (congrArg (· * _) (add_pt N (funext₂ fun ω α => congrArg (fun z : ℤ => (μ j * z) • auxiliaryTransform _ (r.F j α)) (ξ_π j _ _ ω))))
variable {μ} {u : X₁ e}
theorem mv_left (G : c.cov.Good e) (a : r.ShiftMovesValuesAtMost N (true, i, μ) u 0) (v) :
    r.ShiftMovesValuesAtMost N (true, i, μ) (o₂ c.S e (fun j => mx K (lE v j)) (c.S.ren (fun j => c.π j (v j)) u)) 0 := by
  obtain ⟨t, z, p, V, q⟩ := (mv_iff r N).1 a
  refine (mv_iff r N).2 ⟨t, _, p, (cst' _ _ _ G (.equiv _)).2 _ (c.bk.ren _ _ _ _ 0 V).1, ?_⟩
  let E : IndexEquiv₂ r.I r.I := fun j => (lE v j).prodCongr (.refl _)
  rw [show o₁ c.S _ (fun j => mx K (lE v j)) = om c.S E from congrArg c.S.op (FK.k1_eq _),
    tw_op (fA r N) (fA r N) (.equiv E) fun j y x o => by rw [(by_contra fun w => o (if_neg w) : y = _)]; exact ⟨rfl, rfl⟩,
    ← rename_grading_comm (fA r N) ((A_comm d μ).mono fun j a y => a (_, y)), op_op_eq_of_mul_eq₂ (q_tt p) (.equiv E) (.equiv E) (q_tt p) ((tt_left p v).mono fun j a => ?_),
    ← (lw c.S).rename_operator_comm _ _ (q_tt p), q]
  rw [MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]
  ext y x
  obtain ⟨y, rfl⟩ := (E j).surjective y
  simp only [submatrix_apply, id, Equiv.symm_apply_apply]
  exact congrArg _ (a y x)
omit d
variable (N I) in
def rp (j : ℕ) (x : c.F₁.ι j) : (c.AffineMapsAtLevel j)ˣ := (QuotientGroup.mk (s := (nG (I₀ N I j)).comap (c.π j)) (c.eF j x.1)).out
variable (N I) in
abbrev dc : X.IndexDegree c.F₁ := fun j x => equivFin _ ((c.eF j).symm (rp N I j x))
omit [Nonempty c.V] in
theorem proj_inv_mul_mem_nameSubgroup (j x) : c.π j ((rp N I j x)⁻¹ * c.eF j x.1) ∈ nG (I₀ N I j) := Subgroup.mem_comap.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))
omit [Nonempty c.V] in
theorem fc (f : ∀ j, (c.AffineMapsAtLevel j)ˣ → (c.AffineMapsAtLevel j)ˣ) : IsConstantOnFibres (dc N I) fun j x => c.π j (f j (rp N I j x)) := fun j a a' p => by
  simp only [(c.eF j).symm.injective ((equivFin _).injective (Fin.ext p))]
include d
theorem mv_tw (S : Sid e m) (p : I ≤ i) (a : r.ShiftMovesValuesAtMost N (true, i, μ) u 0) (o : tw c.S (dc N I) 1 u = u) (f : ∀ j, (c.AffineMapsAtLevel j)ˣ → (c.AffineMapsAtLevel j)ˣ) :
    r.ShiftMovesValuesAtMost N (true, i, μ) (tw c.S (dc N I) (fun j x => c.π j (f j (rp N I j x))) u) 0 := by
  obtain ⟨t, z, b, V, q⟩ := (mv_iff r N).1 a
  have F : IsConstantOnFibres (ι := r.I) (fun j x => dc N I j x.1) fun j x => c.π j (f j (rp N I j x.1)) := fun j _ _ => fc f j _ _
  refine (mv_iff r N).2 ⟨t, _, b, val_tw (sum_of_side_bound r S) (fc f) V, ?_⟩
  rw [tv, ← gr_two F (fA r N) ((A_comm d μ).mono fun j a y y' => a (_, y')) (val_uniq (o ▸ val_tw (sum_of_side_bound r S) (fb _) V) V),
    ← gr_op' F F (q_tt b) _, q]
  refine ((tt_ne b).and (eventually_proj_unit_mem_nameSubgroup (s := s) N p μ)).mono fun j a y x w => ?_
  obtain ⟨σ, w⟩ := a.1 y x w
  simp only [dc, rp, w, QuotientGroup.mk_mul_of_mem (s := (nG (I₀ N I j)).comap (c.π j)) _ (a.2 σ), and_self]
theorem move_average (G : c.cov.Good e) (S : Sid e m) (p : I ≤ i) (a : r.ShiftMovesValuesAtMost N (true, i, μ) u 0) : r.ShiftMovesValuesAtMost N (true, i, μ) ((kE c.S _ fun j => pointwiseRenamingStabilizer (I₀ N I j)).av u) 0 := by
  obtain ⟨t, z, b, V, q⟩ := (mv_iff r N).1 a
  refine (mv_iff r N).2 ⟨t, _, b, value_average G (r.val S) _ V, P2c (σ := fun z => c.S.op (tt r t) (c.S.gr (LL r) (AA r N _) z)) (IsometryFamily.cconv _) ?_
    (fun y w => op_mem (gr_mem w (fA r N) ((eventually_mem_subgroup_of_le d p μ).mono fun j a y g o => (a y g o).1)) (q_tt b)) q⟩
  exact .of_dist_le_mul fun y y' => (((lw c.S).op_iso _ (q_tt b)).1.dist_eq _ _).trans_le (((lw c.S).gr_lip _ _).1.dist_le_mul y y')
omit d [Nonempty c.V]
variable (c) in
abbrev ρF : RenamingFamily c.F₁ := fun j x => c.π j (c.eF j x.1)
theorem twist_induced {D : X.IndexDegree c.F₁} {ρ : RenamingFamily c.F₁} (f : IsConstantOnFibres D ρ) (y) : tw c.S D ρ (wid c.S e y) = renamedCopies c.S (ι := c.F₁.mul c.β) (fun j x => ρ j x.1 * ρF c j x.1) y := by
  have f' : IsConstantOnFibres (ι := (c.O e).mul (c.F₁.mul c.β)) (fun j x => D j x.2.1) fun j x => ρ j x.2.1 := fun j _ _ => f j _ _
  rw [FK.widen_eq_spread, FK.spread_eq_induced, FK.spread_eq_induced, FW.tw, FK.cm, FK.cm, tw_op f' (fun j _ _ => f j _ _) (.equiv (FK.eS (c.F₁.mul c.β) e.ix)) fun j y x o => by
    rw [(by_contra fun w => o (if_neg w) : y = _)]; exact ⟨rfl, rfl⟩, (lw c.S).grading_copies_compat (ν := c.F₁.mul c.β) 0 _ 1 _ _ (fun j x => ρ j x.1 * ρF c j x.1) (fb _) f' (by simp) fun _ _ _ => (mul_one _).symm, (lw c.S).gr_zero]
theorem rename_eq_self_of_mem_stabiliser [Nonempty c.V] (sd : Sid e c.Q₀) {y} (a : IsG (dw k false) N.G e y) {g : ℕ → Ren} (o : ∀ᶠ j in c.UU, g j ∈ pointwiseRenamingStabilizer (I₀ N I j)) : c.S.ren g y = y := by
  have q : Rc.SideCondition e := (sd.and c.Q₀_le).mono fun _ a u => le_trans (by rw [a.1]; cases u; exacts [le_rfl, Nat.div_le_self _ _]) a.2
  have M := Rc.nms (c := c.toRc) (V := c.V)
  have gd := TE.gd_G M N
  have b : c.AlmostEverywhereEqual (vm g N.G) N.G := (AlmostEverywhereEqual.of_eq ((TE.rename_eq_of_keeps (I := N.I) (o.mono fun j o ω a p => o ω a (Finset.mem_union_left _ p)) (.of_forall (M.lo N).2)).mono fun j p =>
    ⟨⟨_, (M.lo N).2 j⟩, p.symm⟩)).symm
  exact (a.rq.isLocalReading_renaming q g).eq a.rq q (.of_forall fun v i => rename_integerPoint_eq_of_nearlyEq i (gd.hq i _) (gd.hq i _) g (.refl _) (fun α _ => ⟨α, rfl⟩) (b.nq i _))
theorem rename_point_of_invariant {Γ : ℕ → Type} {Y : Ca.Vr Γ} {ι} (a : (FK.uu c).Sm Y) {g : ℕ → Ren} (o : ∀ᶠ j in c.UU, variableMap₂ (g j) (Y j) = Y j) : c.S.ren g (FK.CoverPointOfRenaming (ι := ι) Y 1) = FK.CoverPointOfRenaming Y 1 :=
  (Ca.ren_pt (S := c.g.K.S) a g).trans (Ca.pt_congr (a.vm g) (o.mono fun j o => by rw [Ca.vm, o]; exact ⟨fun _ _ z => z, fun _ _ z => z⟩))
theorem rename_levelMap_of_mem_stabiliser {N' j} {g : Ren} (o : g ∈ pointwiseRenamingStabilizer (I₀ N I j)) : variableMap₂ g (fun ω α => letterCount₂ (c := c) N' (Uz δ) j α ω) = fun ω α => letterCount₂ (c := c) N' (Uz δ) j α ω := funext₂ fun ω α =>
  congrArg (fun x : c.Zn j => x.val % N' j) (co_eq (off_symm (p := (· ∈ I₀ N I j)).2 o ω _
    (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))))))
end EL
open EL
theorem stabiliser_lift : TieOverFieldLiftStatement := fun k A dg 𝒮 𝒮₁ => .of_forall fun C K₀ n g Φ K _ l δ Ax _ _ c _ _ _ _ _ _ _ N e _ ok sd _ N' S y u H a _ sp => by
  have L := lw c.S
  have G := (a.cn 0).2.2.1.1.1
  have sm : (FK.uu c).Sm fun j ω α => letterCount₂ (c := c) N' (Uz δ) j α ω := ⟨_, Fsp.smallness_lemma N' fun _ => id⟩
  have P : u ⊞₂ FZ' e N' = wid c.S e (y ⊞₂ FK.CoverPointOfRenaming (fun j ω α => letterCount₂ (c := c) N' (Uz δ) j α ω) 1) := by
    rw [a.eq.2.2, FK.widen_eq_spread, FK.widen_eq_spread, FK.spread_eq_induced, FK.spread_eq_induced, FK.cm, FK.cm, (L.cp_iso _).box, (L.op_iso _ (.equiv _)).1.box, FK.copy_party sm, FK.functionMatrix_op_party sm, FZ', FK.par_eq sm]
    exact congrArg (_ ⊞₂ FK.CoverPointOfRenaming _ ·) (funext₂ fun _ _ => (mul_one _).symm)
  have U := fun I w m q => near (w := w) (a.cn I).1 (a.cn I).2.1 (a.cn I).2.2.1 (a.cn I).2.2.2 m q a.eq.2.1
  refine ⟨fun v => ?_, fun I r k z => ?_⟩
  · have m := (a.cn 0).2.2.1
    obtain ⟨Ψ, F⟩ := full_ex' G
    obtain ⟨w, V⟩ := F.ex m.1
    have o : o₂ c.S e (fun j => mx K (lE v j)) = om c.S (ι := c.SideAuxiliaryType (one c.b) e) (κ := c.SideAuxiliaryType (one c.b) e) fun j => ((lE v j).prodCongr (.refl _)).prodCongr (.refl _) := FK.o₂_eq _
    refine U 0 (o₂ c.S e (fun j => mx K (lE v j)) _) ⟨(cst' Ψ _ _ G (.equiv _)).1.2 (c.bk.into _ _ _ (c.bk.ren _ _ _ _ 0 V).1).1, fun i x p => mv_left ok.1 G (m.2 i x p) v⟩ ?_
    rw [o, ← (L.rename_iso fun j => c.π j (v j)).dist_eq u]
    refine le_of_eq (.trans (congrArg _ ?_) ((reindex_isometry_surjective _).1.dist_eq _ _))
    rw [P, FK.widen_eq_spread, FK.spread_eq_induced, FK.cm, L.rename_operator_comm _ _ (.equiv _), X.om, FK.om]
    have := fun ρ x => L.rename_copies_rename₂ (ι := c.O e) (ν := c.F₁.mul c.β) ρ (fun j => c.π j (v j)) 1 x
    simp only [r1] at this
    rw [this]
    exact (FK.cm_ext _ _ (fun j => (lE v j).prodCongr (.refl _)) (fun _ _ _ => rfl) (fun j x => by simp) _).symm
  · have m := (a.cn I).2.2.1
    let E := kE c.S (c.SideAuxiliaryType (one c.b) e) fun j => pointwiseRenamingStabilizer (I₀ N I j)
    have f₁ : IsConstantOnFibres (ι := c.SideAuxiliaryType (one c.b) e) (fun j x => dc N I j x.1.1) fun j x => c.π j (rp N I j x.1.1)⁻¹ := fun j _ _ => fc (fun _ x => x⁻¹) j _ _
    have f₂ : IsConstantOnFibres (ι := c.SideAuxiliaryType (one c.b) e) (fun j x => dc N I j x.1.1) fun j x => c.π j (rp N I j x.1.1) := fun j _ _ => fc (fun _ x => x) j _ _
    have fx : ∀ ρ : RenamingFamily c.Fx, IsConstantOnFibres (ι := c.SideAuxiliaryType (one c.b) e) (fun _ x => equivFin _ x.1.1.1) fun j x => ρ j x.1.1.1 := fun ρ j _ _ p => by
      simp only [(equivFin _).injective (Fin.ext p)]
    have fine : ∀ j (x x' : (c.SideAuxiliaryType (one c.b) e).ι j), (equivFin _ x.1.1.1 : ℕ) = equivFin _ x'.1.1.1 → dc N I j x.1.1 = dc N I j x'.1.1 := fun j x x' p => by
      simp only [dc, rp, (equivFin _).injective (Fin.ext p)]
    have s₀ : tw c.S (dc N I) 1 u = u := by
      have := L.gr_gr _ _ 1 1 (fb _) (fb _) fine u
      rwa [mul_one, sp] at this
    have s₁ := L.gr_gr _ _ _ 1 f₁ (fb _) (fun _ _ _ => id) u
    rw [one_mul] at s₁
    have s₂ := graded_one_average (Γ := fun j => pointwiseRenamingStabilizer (I₀ N I j)) s₁
    have fam₁ := FW.fam (fc (N := N) (I := I) fun _ x => x⁻¹) m.1
    have fam₂ : Fam e (E.av _) := P3 (D := {y | Fam e y}) (.of (c.bk.cn _ e G).2 (c.bk.cn _ e G).1) fam₁ (by
      rintro _ ⟨g, rfl⟩ y f
      obtain ⟨Ψ, F⟩ := full_ex' G
      obtain ⟨w, V⟩ := F.ex f
      exact (c.bk.into _ _ _ (c.bk.ren _ _ _ _ 0 V).1).1)
    have Y := fun g o => (L.rename_iso g).box y _ |>.trans (congrArg₂ _ (rename_eq_self_of_mem_stabiliser (I := I) sd a.pw.2 o) (rename_point_of_invariant sm (o.mono fun _ => rename_levelMap_of_mem_stabiliser)))
    have p₁ : tw c.S (dc N I) (fun j x => c.π j (rp N I j x)⁻¹) (u ⊞₂ FZ' e N') ∈ E.Fix := by
      rw [P, twist_induced (fc fun _ x => x⁻¹), FK.spread_eq_induced]
      refine op_mem (mem_fix_iff_rename.2 fun g o => ?_) (.equiv _)
      have := L.rename_copies_rename₂ (ν := c.F₁.mul c.β) (fun j x => c.π j (rp N I j x.1)⁻¹ * ρF c j x.1) g 1 (y ⊞₂ FK.CoverPointOfRenaming (fun j ω α => letterCount₂ (c := c) N' (Uz δ) j α ω) 1)
      rw [r1] at this
      refine this.trans (TX.copies_eq_of_renaming_eq fun q => ?_)
      conv_rhs => rw [← Y _ (o.mono fun j o => (proj_inv_mul_mem_nameSubgroup j (q j).1 _ o).1), ← L.ren_mul]
      exact congrArg (c.S.ren · _) (funext fun j => by simp [mul_assoc])
    have inv : ∀ x, tw c.S (dc N I) 1 x = x → tw c.S (dc N I) (fun j x => c.π j (rp N I j x)) (tw c.S (dc N I) (fun j x => c.π j (rp N I j x)⁻¹) x) = x ∧
        tw c.S (dc N I) (fun j x => c.π j (rp N I j x)⁻¹) (tw c.S (dc N I) (fun j x => c.π j (rp N I j x)) x) = x := fun x p =>
      ⟨(L.gr_gr _ _ _ _ f₁ f₂ (fun _ _ _ => id) x).trans (.trans (congrArg (c.S.gr _ · x) (funext₂ fun _ _ => by simp)) p),
        (L.gr_gr _ _ _ _ f₂ f₁ (fun _ _ _ => id) x).trans (.trans (congrArg (c.S.gr _ · x) (funext₂ fun _ _ => by simp)) p)⟩
    have sP : tw c.S (dc N I) 1 (u ⊞₂ FZ' e N') = u ⊞₂ FZ' e N' := by
      rw [P, twist_induced (fb _), FK.widen_eq_spread]; exact congrArg (renamedCopies _ · _) (funext₂ fun _ _ => one_mul _)
    have w := U I _ ⟨FW.fam (fc (N := N) (I := I) fun _ x => x) fam₂, fun i x p =>
      mv_tw ok.1 sd p (move_average ok.1 G sd p (mv_tw ok.1 sd p (m.2 i x p) s₀ fun _ x => x⁻¹)) s₂ fun _ x => x⟩ (by
        conv_lhs => rw [← (inv _ sP).1, ← IsometryFamily.mean_eq_self_of_mem_fixedSet p₁]
        exact ((L.gr_lip _ _).1.dist_le_mul _ _).trans ((one_mul _).trans_le ((E.lipschitzWith_one_mean.dist_le_mul _ _).trans ((one_mul _).trans_le
          (((L.gr_lip _ _).1.dist_le_mul _ _).trans_eq (one_mul _))))))
    have p₂ : tw c.S (dc N I) (fun j x => c.π j (rp N I j x)⁻¹) u ∈ E.Fix := by
      have := (inv _ s₂).2
      rw [w] at this
      exact this.symm ▸ E.average_mem_fix _
    have p₃ := gr_mem p₂ (fx fun j x => (c.π j ((rp N I j (x, ()))⁻¹ * c.eF j x))⁻¹) (.of_forall fun j x g o => (inv_mem (proj_inv_mul_mem_nameSubgroup j _) g o).1)
    have b := L.gr_gr _ _ 1 _ (fb _) f₁ fine u
    rw [sp, mul_one] at b
    erw [FW.tw, b, L.gr_gr _ _ _ _ (fx fun j x => c.π j (rp N I j (x, ()))⁻¹) (fx fun j x => (c.π j ((rp N I j (x, ()))⁻¹ * c.eF j x))⁻¹) fun _ _ _ => id] at p₃
    have p₄ : unt e u ∈ E.Fix := by convert p₃ using 1; exact congrArg (c.S.gr _ · u) (funext₂ fun _ _ => by simp)
    refine mem_fix_iff_rename.1 p₄ r ?_
    filter_upwards [k, z, Fsp.two, c.num, c.Q_top.eventually_ge_atTop 2] with j k z t o q ω x p
    rcases Finset.mem_union.1 p with p | p
    · exact k ω x p
    rcases Finset.mem_union.1 p with p | p <;> obtain ⟨y, p', rfl⟩ := Finset.mem_image.1 p
    · exact coord_inj t (congrFun (z.1 y) ω)
    · have t' := (q.trans (Nat.le_self_pow (by have := c.lam_ge; omega) _)).trans (o.2.2.2.2.2 ()).1
      have : NeZero (c.μ () j) := ⟨by omega⟩
      exact coord_inj t' (ZMod.val_injective _ (Int.ofNat_inj.1 (congrFun (z.2 y (Finset.mem_filter.1 p').2) ω)))

end TranscendenceDegreeOne.E
