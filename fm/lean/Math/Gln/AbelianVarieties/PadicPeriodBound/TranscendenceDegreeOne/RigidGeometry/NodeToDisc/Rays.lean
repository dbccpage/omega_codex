import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeToDisc
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ChangeOfCentreEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.NodeToDisc.ClearingDenominators
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.TensorPowerAction
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.LowFamiliesEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CellsAndAtoms
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsAndExchanges

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren iv nm variableMap₂ FunOf Indep)
open MumfordTateTateForms (slotwiseTensorAction)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
namespace DF
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open Ca HadamardCones
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G) {ι ν : ExponentialSizeIndexSets b}
theorem quasiInvertible_permMatrix₂ (t : ∀ j, Equiv.Perm (ι.ι j)) : S.AsymptoticMatrixCondition fun j => mx (R j) (t j) := (moduleSystemLawsStatement_holds _ _ _ S).quasiIso_of_unit _ (fun j => mx _ (t j).symm) (.of_forall fun j => by
  constructor <;> rw [MumfordTateTateForms.N.functionMatrix_mul_functionMatrix] <;> simp [MumfordTateTateForms.N.functionMatrix_id])
theorem q1' : S.AsymptoticMatrixCondition (ι := ι) (κ := ι) fun _ => 1 := (moduleSystemLawsStatement_holds _ _ _ S).quasiIso_of_unit _ (fun _ => 1) (.of_forall fun _ => by simp)
theorem rename_one_apply (x : S.X ι) : S.ren 1 x = x := (moduleSystemLawsStatement_holds _ _ _ S).rename_one₂ _ (.of_forall fun _ => rfl) x
theorem rename_copy (r) (x : S.X ι) : S.ren r (S.cp (ν := ν) 1 x) = S.cp 1 (S.ren r x) := by
  have a := (moduleSystemLawsStatement_holds _ _ _ S).rename_copies_rename₂ (ν := ν) 1 r 1 x
  have b := (moduleSystemLawsStatement_holds _ _ _ S).rename_copies_rename₂ (ν := ν) 1 1 r x
  rw [rename_one_apply] at a b
  rw [a, b]; simp
theorem gr_const (d : ℕ → ℕ) (r : ∀ j, G j) (x : S.X ι) : S.gr (fun j _ => d j) (fun j _ => r j) x = S.ren r x := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  have a := L.grading_rename_compat 0 1 r 1 x fun _ _ _ _ => rfl
  rw [rename_one_apply, L.gr_zero] at a
  exact congrFun (L.gr_congr _ _ _ _ (.of_forall fun j => ⟨by simp, by simp⟩) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl) x |>.trans a.symm
theorem blockDiagonal_functionMatrix_kronecker_one {T I O B : Type} [CommRing T] [DecidableEq O] [DecidableEq B] (t : B → I → I) :
    blockDiagonal (fun q => mx T (t q) ⊗ₖ (1 : Matrix O O T)) = mx T fun a : (I × O) × B => ((t a.2 a.1.1, a.1.2), a.2) := by
  ext ⟨⟨a, b⟩, q⟩ ⟨⟨a', b'⟩, q'⟩
  by_cases e : q = q' <;> by_cases e' : b = b' <;> simp [mx, blockDiagonal_apply, e, e']
end
omit [Fact l.Prime] in
def ξv (j : ℕ) (ω : NameSampleSpace) (s : Bool × Fin (c.J j)) : c.Zn j := ((cond s.1 (c.ξ j ((), s.2) ω) (iv (JetTheory.coord (c.μ' j) (c.nl j (.inr s.2))) ω) : ℤ) : c.Zn j)
def yv (N' : ℕ → ℕ) (j : ℕ) (h : c.AffineMapsAtLevel j) (ω : NameSampleSpace) (α : c.σU) : ZMod (N' j) := (h.app (zv c j ω) (ξv j ω) ((Uz δ).at _ α)).val
abbrev F₁ (c : Cx A Φ K l k δ Ax) := c.Fx.mul (one c.b)
abbrev pv (N' : ℕ → ℕ) (h : ∀ j, c.AffineMapsAtLevel j) : c.S.X (one c.b) := (ut c.toRc).pt c.K.S _ fun j => yv N' j (h j)
def rt {j : ℕ} (h : c.AffineMapsAtLevel j) : Equiv.Perm ((F₁ c).ι j) := (((c.eF j).trans (.mulRight (PeriodBoundGradedLattices.unitOrOne₂ h))).trans (c.eF j).symm).prodCongr (.refl _)
variable {N' : ℕ → ℕ} {h : ∀ j, c.AffineMapsAtLevel j} {j : ℕ}
theorem dep (j) : DependsOn (fun ω => (zv c j ω, ξv (c := c) j ω)) (Base (c := c) j : Set Name) := fun _ _ e => Prod.ext
  (coordinateVector_dependsOn_names j fun a m => e a (Finset.mem_union_left _ (Finset.mem_union_left _ m))) (funext fun s => by
    simp only [ξv, Rc.ξ, iv, JetTheory.coord, e _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ((), s.2)))),
      e _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s.2))))])
theorem ray_apply_unit_action (h : c.AffineMapsAtLevel j) (u : (c.AffineMapsAtLevel j)ˣ) (ω) : yv N' j h ((c.π j u).1 ω) = yv N' j (h * u.1) ω := by
  have a : zv c j ((c.π j u).1 ω) = u.1.app (zv c j ω) (ξv j ω) := (c.π_eq j u ω).1
  have b : ξv (c := c) j ((c.π j u).1 ω) = ξv j ω := funext fun s => by
    simp only [ξv, Rc.ξ, iv, JetTheory.coord, (c.π_eq j _ ω).2 _ (col_ne j ((), s.2)),
      (c.π_eq j u ω).2 (nm (c.μ' j) (c.nl j (.inr s.2))) fun _ q => Sum.inr_ne_inl ((c.nl j).injective (congrArg Prod.snd q))]
  funext α
  rw [yv, yv, a, b]
  refine congrArg (fun x : _ → c.Zn j => ((x _).val : ZMod (N' j))) ?_
  show _ = (h.a * u.1.a) *ᵥ _ + (h.a * u.1.b + h.b) *ᵥ _
  simp only [Aff.app, mulVec_add, mulVec_mulVec, add_mulVec, add_assoc]
theorem eventually_ray_local_and_entropy_le : ∀ᶠ j in c.UU, ∀ h : c.AffineMapsAtLevel j, JetTheory.Loc (yv N' j h) ∧ JetTheory.H (yv N' j h) ≤ card c.σU * (4 * c.lam : ℕ) * c.lg j := log_N.mono fun j a h => by
  have L : JetTheory.Loc fun ω (α : c.σU) => h.app (zv c j ω) (ξv j ω) ((Uz δ).at _ α) :=
    JetTheory.Loc.funOf ⟨_, dep j⟩ fun _ _ e => congrArg (fun (x : _ × _) (α : c.σU) => h.app x.1 x.2 ((Uz δ).at _ α)) e
  have f : FunOf (yv N' j h) fun ω (α : c.σU) => h.app (zv c j ω) (ξv j ω) ((Uz δ).at _ α) := fun _ _ e => funext fun α => by simp only [yv, congrFun e α]
  refine ⟨L.funOf f, (JetTheory.H_mono L f).trans ((H_le_log L (Set.ncard_le_card _)).trans ?_)⟩
  rw [Nat.card_eq_fintype_card, card_fun, ZMod.card, Nat.cast_pow (l ^ _), Real.log_pow, mul_assoc]; gcongr
theorem ray_isSmall : (ut c.toRc).Sm fun j => yv N' j (h j) := ⟨_, eventually_ray_local_and_entropy_le.mono fun j a => a (h j)⟩
theorem norm_sq_le_card_mul : nrm (pv N' h) ^ 2 ≤ card c.σU * (4 * c.lam : ℕ) := le_of_tendsto (pt_nrm ray_isSmall)
  ((eventually_ray_local_and_entropy_le.and (ut c.toRc).pos).mono fun j a => (div_le_iff₀ a.2).2 (a.1 _).2)
theorem π_symm (u : (c.AffineMapsAtLevel j)ˣ) : ⇑(c.π j u).1.symm = (c.π j u⁻¹).1 := by rw [map_inv]; rfl
theorem copy_point_congr {Γ : ℕ → Type} {Y : Vr Γ} {ι ν : ExponentialSizeIndexSets c.b} (s : (ut c.toRc).Sm Y) {ρ ρ' : RenamingFamily ν} (e : ∀ᶠ j in c.UU, ∀ q, variableMap₂ (ρ j q) (Y j) = variableMap₂ (ρ' j q) (Y j)) :
    c.K.S.cp ρ ((ut c.toRc).pt c.K.S ι Y) = c.K.S.cp ρ' ((ut c.toRc).pt c.K.S ι Y) := by
  have t : ∀ ρ : RenamingFamily ν, Tight c.K.W (ι := ι.mul ν) _ := fun ρ => (s.smU fun j (a : (ι.mul ν).ι j) => ρ j a.2).tight
  have q := fun ρ : RenamingFamily ν => (c.K.S.partition_copy ρ _ s.tight).trans (c.K.S.par_congr (t ρ) (s.loc.mono fun j a => funext fun _ => (mv_fz _ j _ a).symm)).symm
  exact (q ρ).trans ((c.K.S.par_congr (t ρ) (e.mono fun j a => funext fun x => by rw [a])).trans (q ρ').symm)
theorem rename_ray_eq_ray_mul_inv (h : c.AffineMapsAtLevel j) (u : (c.AffineMapsAtLevel j)ˣ) : variableMap₂ (c.π j u) (yv N' j h) = yv N' j (h * u⁻¹.1) := funext fun ω => (congrArg (yv N' j h) (congrFun (π_symm u) ω)).trans (ray_apply_unit_action _ _ _)
theorem rename_induced_of_fixes_base {r} (a : c.KeepsNames (Base (c := c)) r) : c.S.ren r (ind c.S (pv N' h)) = ind c.S (pv N' h) := by
  have b := operator_laws.rename_copies_rename₂ (fun j x => c.π j (c.eF j x)) r 1 (pv N' h)
  rw [rename_one_apply] at b
  rw [ind, operator_laws.rename_operator_comm _ _ swap_matrix_quasiIsometry, b]
  refine congrArg (c.S.op _) (copy_point_congr ray_isSmall (a.mono fun j a x => funext fun ω => ?_))
  rw [Pi.one_apply, mul_one]
  show variableMap₂ (c.π j (c.eF j x)) (yv N' j (h j)) ((r j).1.symm ω) = _
  rw [rename_ray_eq_ray_mul_inv]
  exact congrArg (fun (y : _ × _) (α : c.σU) => (((h j * (c.eF j x)⁻¹.1).app y.1 y.2 ((Uz δ).at _ α)).val : ZMod (N' j)))
    (dep (c := c) j (x := (r j).1.symm ω) (y := ω) fun x m => (a _ x m).symm.trans (by rw [Equiv.apply_symm_apply]))
variable {π : c.Pt p} (Λ : π.Loc)
def E (w : c.S.X (one c.b)) : π.w.S.X ((F₁ c).mul Λ.o.ix) := π.w.S.cp 1 (π.w.D.red (ind c.S w))
def sg (a : ∀ j, c.AffineMapsAtLevel j) (r : ℕ → Ren) (y : π.w.S.X ((F₁ c).mul Λ.o.ix)) := o₁ π.w.S Λ.o.ix (ι := F₁ c) (κ := F₁ c) (fun j => mx _ (rt (a j))) (π.w.S.ren r y)
theorem auxiliary_ray_map_isometry (a r) : Iso (sg Λ a r) := have L := moduleSystemLawsStatement_holds _ _ _ π.w.S
  (L.op_iso _ (L.quasiIso_kronecker _ _ (quasiInvertible_permMatrix₂ _ _) (q1' _))).1.comp (L.rename_iso _)
theorem auxiliary_ray_map_of_keeps_base {a : ∀ j, (c.AffineMapsAtLevel j)ˣ} {r} (k : c.KeepsNames (Base (c := c)) r) : sg Λ (a ·) r (E Λ (pv N' h)) = E Λ (pv N' fun j => h j * (a j).1) := by
  have D := gradingProjectionStatement_holds π.w.D
  have q := (D.op (F₁ c) (F₁ c) (fun j => mx _ (rt (a j).1)) (by simpa only [MumfordTateTateForms.N.map_functionMatrix] using quasiInvertible_permMatrix₂ π.w.S _)).2 (ind c.S (pv N' h))
  simp only [MumfordTateTateForms.N.map_functionMatrix] at q
  rw [sg, E, rename_copy, ← show π.w.D.red (c.S.ren r _) = π.w.S.ren r _ from D.ren _ r _, rename_induced_of_fixes_base k]
  refine ((moduleSystemLawsStatement_holds _ _ _ π.w.S).copies_operator_compat 1 1 _ _ (quasiInvertible_permMatrix₂ _ _) (q1' _) (.of_forall fun _ _ _ _ => rfl) _).trans (congrArg _ (q.symm.trans (congrArg _ ?_)))
  have := op_ind (a ·) (q1 (ι := one c.b)) (pv N' h)
  rw [operator_laws.op_one] at this
  refine .trans (congrArg (c.S.op · _) (funext fun j => Matrix.ext fun x y => ?_)) (this.trans (congrArg _ ((ren_pt (S := c.K.S) ray_isSmall _).trans (congrArg _ (funext fun j => ?_)))))
  · simp [mx, pm, rt, Prod.ext_iff]
  · refine (rename_ray_eq_ray_mul_inv _ _).trans ?_
    rw [inv_inv, coe_toUnit_of_isUnit (a j).isUnit]
theorem move_pieces {N a x F z y} (q : π.w.S.IsDirectSumOfPieces z y) : π.w.S.IsDirectSumOfPieces (Λ.mv N a x F z) fun q => sg Λ (fun j => a j (Λ.sh j (q j).1)) (N.add fun j ω α => x j ω •
    MvPolynomial.aeval (fun u : c.V => (.X u - Sum.elim (fun _ : Fin n => (0 : PolynomialsIn c.V)) (fun u : Ax => (((q j).2 u : ℕ) : PolynomialsIn c.V)) u : PolynomialsIn c.V)) (F j α)) (y q) := by
  have L := moduleSystemLawsStatement_holds _ _ _ π.w.S
  have := (piecesStatement_holds _ _ _ π.w.S).op (ι := (F₁ c).mul Λ.o.ix) (κ := (F₁ c).mul Λ.o.ix) (ν := Λ.B)
    (fun j (q : Λ.B.ι j) => mx _ (rt (a j (Λ.sh j q.1))) ⊗ₖ (1 : Matrix (Λ.o.ix.ι j) _ _)) _ _ ((piecesStatement_holds _ _ _ π.w.S).gr (ι := (F₁ c).mul Λ.o.ix) (ν := Λ.B) (fun _ a => equivFin _ a.2)
    (fun j a => N.add (fun j' ω α => x j' ω • MvPolynomial.aeval (fun u : c.V => (.X u - Sum.elim (fun _ : Fin n => (0 : PolynomialsIn c.V)) (fun u : Ax => ((a.2.2 u : ℕ) : PolynomialsIn c.V)) u : PolynomialsIn c.V)) (F j' α)) j)
    z y (fun _ _ _ e => by beta_reduce; rw [(equivFin _).injective (Fin.ext e)]) q)
    ((L.qi_bd (ι := (F₁ c).mul Λ.o.ix) (κ := (F₁ c).mul Λ.o.ix) _).2 (.of_forall fun _ => L.quasiIso_kronecker _ _ (quasiInvertible_permMatrix₂ _ _) (q1' _)))
  simp only [gr_const] at this
  exact cast (congrArg (π.w.S.IsDirectSumOfPieces · _) (congrArg (π.w.S.op · _) (funext fun j => blockDiagonal_functionMatrix_kronecker_one _))) this
theorem rays_auxiliary_lemma (R : Le' (c := c) 4 (c.sc 1 ·) (π.r ·)) : See (c.BoundedElements₂ 0 _) (E Λ) := by
  have i := π.w.red_iso _ (F₁ c) (c.heightBound_admissible 0) ((((c.τ_sc (2 * c.h) (i := 1) (by omega)).mono (.of_forall fun _ => le_rfl) ((R.and c.τ_pos).mono fun j a =>
    (Nat.le_mul_of_pos_right _ (pow_pos a.2 4)).trans (by have := a.1; beta_reduce at this; exact_mod_cast this))).lim).congr' ((c.bd_eq 0).mono fun j a => by simp [a]))
  have s := (See.of (c.isClosed_boundCone 0 _) (c.isCone_boundCone 0 _) i).comp ((moduleSystemLawsStatement_holds _ _ _ π.w.S).cp_iso (ν := Λ.o.ix) 1)
  have m := (ind_iso (c := c) (ι := one c.b)).2 _ (c.heightBound_admissible 0)
  exact ⟨c.isClosed_boundCone _ _, c.isCone_boundCone _ _, fun x a => (s.nrm _ (m x a)).trans (ind_iso.1.nrm_eq _), fun x a y b => (s.iso _ (m x a) _ (m y b)).trans (ind_iso.1.dist_eq _ _)⟩
theorem ray_point_mem_cone : pv N' h ∈ c.BoundedElements₂ 0 _ := c.g.toGlobalLocalConeSystem.par_mem _ _ _ (c.heightBound_admissible _) (ray_isSmall.smU fun _ _ => 1).par
theorem ch0 {J I u : ℕ} (z : u ≠ 0) (d : ∀ᶠ j in c.UU, N' j ∣ c.μ () j) (w : ∀ j, Fin J → c.σU → c.Zn j) (s : ∀ᶠ j in c.UU, ∀ v, ∃ x : Fin J → c.Zn j, ∑ i, x i • w j i = u • v)
    (B : ℕ → ∀ j, Matrix (c.LevelRowIndex j) (Bool × Fin (c.J j)) (c.Zn j)) (e : ∀ a j ξ α, (B a j *ᵥ ξ) ((Uz δ).at _ α) = ∑ i, ξ (true, Fin.ofNat _ (I + a * J + i.1)) * w j i α) :
    Ca.InClosedConvexHull (fun a => pv (c := c) N' fun j => ⟨1, B a j⟩) 0 := by
  let w' := fun j i α => ((w j i α).val : ZMod (N' j))
  let V := fun a j ω => rep (lc (w' j)).range (yv (c := c) N' j ⟨1, B a j⟩ ω)
  let W := fun j ω (x : c.LevelRowIndex j ⊕ Fin (c.J j)) => ((JetTheory.coord (x.elim (fun _ => l ^ c.ν j) fun _ => c.μ () j) (x.elim (fun y => c.nl j (.inl y)) fun y => c.nc j ((), y)) ω).val : ZMod (N' j))
  let ρ := fun a j (i : Fin J) => (.inr (Fin.ofNat _ (I + a * J + i.1)) : c.LevelRowIndex j ⊕ Fin (c.J j))
  have d' := (d.and c.ν_eq).mono fun j a => a.1.trans a.2.2.2.1
  have nz := d.mono fun j a => (⟨(Nat.pos_of_dvd_of_pos a (c.μ_pos _ _)).ne'⟩ : NeZero (N' j))
  have f : ∀ a j, FunOf (V a j) (yv (c := c) N' j ⟨1, B a j⟩) := fun _ _ _ _ e => congrArg (rep _) e
  have eq : ∀ a, pv N' (fun j => ⟨1, B a j⟩) = (ut c.toRc).pt c.K.S _ (V a) := fun a => pt_det ray_isSmall (m := fun _ => u ^ card c.σU) (tendsto_const_nhds.div_atTop c.tendsto_logScale_atTop₃) (by
    filter_upwards [ray_isSmall.loc, d', nz, s] with j L d' _ s
    refine ⟨L.funOf (f a j), determines_coset_representative z (fun v => ?_) _⟩
    obtain ⟨x, hx⟩ := s fun α => (v α).val
    refine ⟨fun i => ZMod.castHom d' _ (x i), funext fun α => ?_⟩
    have := congrArg (ZMod.castHom d' (ZMod (N' j))) (congrFun hx α)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_nsmul, map_natCast, ZMod.natCast_zmod_val] at this
    simpa [Fintype.linearCombination_apply, w'] using this)
  have y : ∀ᶠ j in c.UU, ∀ a ω, yv (c := c) N' j ⟨1, B a j⟩ ω = (fun α => W j ω (.inl ((Uz δ).at _ α))) + lc (w' j) fun i => W j ω (ρ a j i) := d'.mono fun j d' a ω => funext fun α => by
    have t : ∀ x : c.Zn j, (x.val : ZMod (N' j)) = ZMod.castHom d' (ZMod (N' j)) x := fun x => ZMod.natCast_val x
    rw [yv, t, Aff.app, one_mulVec, Pi.add_apply, e, map_add, map_sum, ← t]
    simp only [map_mul, ξv, map_intCast, ← t (w j _ _)]
    simp [Fintype.linearCombination_apply, w', W, ρ, zv, LetterResidueMap, Rc.ξ, iv, -ZMod.natCast_val]
  refine inClosedConvexHull_of_bounds (B := card c.σU * (4 * c.lam : ℕ)) (fun _ => by simp) fun m => ?_
  have := pt_mean (S := c.K.S) (ι := one c.b) sm_unit (V := V) (R := fun a j ω (x : Out (ρ a j)) => W j ω x) m
    (fun a => ⟨ray_isSmall.mono (.of_forall (f a)), eq a ▸ norm_sq_le_card_mul⟩) fun a l' => by
    filter_upwards [y, d, d', nz, N_bd, c.num, c.J_top.eventually_ge_atTop (I + (a + 1) * J)] with j y d d' _ nb nu big
    have inj : ∀ b ≤ a, ∀ i i', ρ b j i = ρ a j i' → b * J + i = a * J + i' := fun b lb i i' q => by
      have := congrArg Fin.val (Sum.inr.inj q)
      have := Nat.mul_le_mul_right J lb
      rw [add_one_mul] at big
      simp only [Fin.ofNat] at *
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at *
      omega
    have o : ∀ x, Sum.inl x ∉ Set.range (ρ a j) := fun _ ⟨_, q⟩ => Sum.inr_ne_inl q
    have two := nb.1.trans (LP_le nb.1 (show 1 ≤ 2 by omega))
    refine ⟨?_, fun _ _ _ => rfl, fun b lb ω ω' q => ?_⟩
    · simp only [V, y]
      exact ind_rep (W := W j) (unif_val (by rintro (_ | _); exacts [two.trans nb.2.1, two.trans (nu.2.2.2.2.2 ()).1]) (by rintro (_ | _); exacts [d', d]) (by
        rintro (x | x) (x' | x') q
        exacts [congrArg _ (Sum.inl.inj ((c.nl j).injective q)), (c.nl_ne_nc _ _ _ q).elim, (c.nl_ne_nc _ _ _ q.symm).elim,
          congrArg _ (congrArg Prod.snd ((c.nc j).injective q))])) (fun i i' q => Fin.ext (by have := inj a le_rfl i i' q; omega)) (fun α => ⟨_, o _⟩) _
    · simp only [V, y]
      congr 2
      · exact funext fun α => congrFun q ⟨_, o _⟩
      · refine congrArg _ (funext fun i => congrFun q ⟨_, fun ⟨i', t⟩ => ?_⟩)
        have := inj b lb.le i i' t.symm
        have := Nat.mul_le_mul_right J (Nat.succ_le_of_lt lb)
        rw [Nat.succ_mul] at this
        omega
  simpa only [pt_unit, zero_box, ← eq] using this
def wv (s : c.NodeClassWithJet) (σ : (c.X j).G) : c.σU → c.Zn j := tn ((c.X j).χ σ ^ δ • FG.sp δ ((c.X j).r σ⁻¹) fun t => (s.e t : c.Zn j))
theorem tr_row (s : c.NodeClassWithJet) (σ x ξ α) : ((s.tr (true, x, 1) j ((c.eG j).symm σ)).b *ᵥ ξ) ((Uz δ).at _ α) = ξ (true, Fin.ofNat _ x) * wv s σ α := by
  simp only [NodeClassWithJet.tr, E.Cx.θ, Pi.one_apply, Nat.cast_one, one_mul, Equiv.apply_symm_apply, FG.tensor_power_action_apply, sum_mulVec, single_mulVec, Finset.sum_apply]
  rw [Finset.sum_eq_single α (fun β _ z => Function.update_of_ne (fun e => z (Subtype.ext (congrArg Prod.fst e)).symm) _ _) (by simp), Function.update_self, mul_comm]
  rfl
theorem exists_tensorPower_combination_eq_smul {T T' J : Type} [CommRing T] [CommRing T'] [Fintype J] {f : T →+* T'} (s : Function.Surjective f) {γ : J → Mx g T} {e : J → TensorCoordinates₂ g δ ℤ} {u : ℕ}
    (a : ∀ v, ∃ x : J → T, ∑ i, x i • slotwiseTensorAction (fun _ => γ i) (fun t => (e i t : T)) = u • v) {r r' : Mx g T'} {χ χ' : T'} (q : r' * r = 1) (q' : χ * χ' = 1) (v) :
    ∃ x : J → T', ∑ i, x i • χ • FG.sp δ (r' * (γ i).map f) (fun t => (e i t : T')) = u • v := by
  choose v' hv using fun t => s ((χ' • FG.sp δ r v) t)
  obtain ⟨x, hx⟩ := a v'
  have b : ∑ i, f (x i) • FG.sp δ ((γ i).map f) (fun t => (e i t : T')) = u • χ' • FG.sp δ r v := funext fun t => by
    have := congrArg f (congrFun hx t)
    rw [Pi.smul_apply, map_nsmul, hv] at this
    simpa [FG.sp, slotwiseTensorAction] using this
  refine ⟨fun i => f (x i), ?_⟩
  simp only [map_mul, Module.End.mul_apply, smul_comm _ χ, ← Finset.smul_sum, ← map_smul (FG.sp δ r'), ← map_sum, b]
  rw [smul_comm χ, smul_smul χ, q', one_smul, map_nsmul, ← Module.End.mul_apply, ← map_mul, q, map_one, Module.End.one_apply]
theorem exists_multiple_mem_span {m m' h} (S : Spn c m m' h) : ∃ u : ℕ, u ≠ 0 ∧ ∀ j (t : _ → (c.X j).G) σ, (∀ i, (c.X j).r (t i)⁻¹ = (S.γ i).map (PadicInt.toZModPow (c.ν j)) ∧ (c.X j).χ (t i) = 1) →
    ∀ v, ∃ x : _ → c.Zn j, ∑ i, x i • wv (S.s i) (t i * σ) = u • v := by
  obtain ⟨u, z, a⟩ := clear _ S.span.1
  refine ⟨u, z, fun j t σ e v => (exists_tensorPower_combination_eq_smul (ZMod.ringHom_surjective (PadicInt.toZModPow (p := l) (c.ν j))) a (r := (c.X j).r σ) (r' := (c.X j).r σ⁻¹) (χ := (c.X j).χ σ ^ δ)
    (χ' := (c.X j).χ σ⁻¹ ^ δ) (by rw [← map_mul, inv_mul_cancel, map_one]) (by rw [← mul_pow, ← map_mul, mul_inv_cancel, map_one, one_pow]) fun s => v (FG.ix s)).imp
    fun x d => funext fun α => ?_⟩
  obtain ⟨s, rfl⟩ := FG.tensorIndex_bijective.2 α
  refine .trans ?_ (congrFun d s)
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, wv, FG.tensor_apply_index, map_mul, (e i).2, one_mul, _root_.mul_inv_rev, map_mul (c.X j).r, (e i).1]
variable {e : BoxSides c.b c.V} {N : c.PartialDegreeName c.V c.σU}
theorem FZ_eq : FZ' e N' = cn c.S e (pv N' 1) := congrArg (cn c.S e) (pt_congr (S := c.K.S) (Y' := fun j ω α => letterCount₂ (c := c) N' (Uz δ) j α ω) ray_isSmall (.of_forall fun j => by
  have t : ∀ ω α, yv N' j ((1 : ∀ j, c.AffineMapsAtLevel j) j) ω α = ((c.LetterResidueMap j ((Uz δ).at _ α) ω).val : ℕ) := fun ω α => by
    rw [yv, show ((1 : ∀ j, c.AffineMapsAtLevel j) j) = ⟨1, 0⟩ from rfl, Aff.app, one_mulVec, zero_mulVec, add_zero]; rfl
  exact ⟨fun _ _ q => funext fun α => by rw [t, t]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (congrFun q α),
    fun _ _ q => funext fun α => (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by rw [← t, ← t, q])⟩)).symm
theorem keeps_add₂ (d : c.DisjointNames N.I (Base (c := c))) (x) (F : ℕ → c.σU → PolynomialsIn c.V) : c.KeepsNames (Base (c := c)) (N.add fun j ω α => col (c := c) (true, x, 1) j ω • F j α) := by
  refine ((N.ad (d.mono fun j a => ⟨_, fun _ _ z => ?_, a.symm⟩)).and d).mono fun j a ω x m => a.1.1 ω x (N.not_mem.1 (Finset.disjoint_right.1 a.2 m))
  simp only [E.Cx.col, cond_true, Rc.ξ, iv, JetTheory.coord, z _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
theorem blk_le {m m' h I y} (S : Spn c m m' h) (R : Le' (c := c) 4 (c.sc 1 ·) (π.r ·)) (dv : ∀ᶠ j in c.UU, N' j ∣ c.μ () j) (t : _ → ∀ j, (c.X j).G) (σ : ∀ j, (c.X j).G)
    (o : ∀ i, ∀ᶠ j in c.UU, (c.X j).r (t i j)⁻¹ = (S.γ i).map (PadicInt.toZModPow (c.ν j)) ∧ (c.X j).χ (t i j) = 1)
    (fx : ∀ i x, ∃ r, c.KeepsNames (Base (c := c)) r ∧ y = sg Λ (fun j => (S.s i).tr (true, I + x, 1) j ((c.eG j).symm (t i j * σ j))) r y) : ip y (E Λ (pv N' 1)) ≤ 0 := by
  have se := rays_auxiliary_lemma Λ R
  obtain ⟨u, u0, sp⟩ := exists_multiple_mem_span S
  obtain ⟨b, hb⟩ : ∃ b, b = fun i x j => ((S.s i).tr (true, x, 1) j ((c.eG j).symm (t i j * σ j))).b := ⟨_, rfl⟩
  have k : ∀ a (s : Finset (Fin S.J)), ip (E Λ (pv N' fun j => ⟨1, ∑ i ∈ s, b i (I + a * S.J + i) j⟩)) y = ip (E Λ (pv N' 1)) y := fun a s => by
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty]; rfl
    | cons i s _ ih =>
      obtain ⟨r, p, f⟩ := fx i (a * S.J + i)
      replace f : y = sg Λ (fun j => (Aff.tr (b i (I + a * S.J + i) j)).1) r y := by rw [hb, add_assoc]; exact f
      rw [← ih, ← (auxiliary_ray_map_isometry Λ (fun j => (Aff.tr (b i (I + a * S.J + i) j)).1) r).cone_inner_map_map (E Λ (pv N' fun j => ⟨1, ∑ i ∈ s, _⟩)), ← f, auxiliary_ray_map_of_keeps_base Λ p]
      exact congrArg (fun h => ip (E Λ (pv N' h)) y) (funext fun j => Aff.ext (one_mul _).symm (by rw [Finset.sum_cons]; exact congrArg (· + _) (Matrix.one_mul _).symm))
  have le := ((ch0 (I := I) u0 dv (fun j i => wv (S.s i) (t i j * σ j)) ((eventually_all.2 o).mono fun j a => sp j _ _ a)
    (fun a j => ∑ i, b i (I + a * S.J + i) j) fun a j ξ α => by simp only [sum_mulVec, Finset.sum_apply, hb, tr_row]).map se fun _ => ray_point_mem_cone).2 _
    (HadamardCones.closedConvex_setOf_le_inner₂ y _) fun a => (k a _).ge
  rwa [Set.mem_setOf_eq, se.isoOn.zero se.cn, coneInner_comm 0, coneInner_zero_right, coneInner_comm] at le
theorem blk_sh {z y} (B : Bar Λ e fun _ => {u | Fam e u}) (fz : Fam (ι := F₁ c) e z) (hy : π.w.S.IsDirectSumOfPieces (Λ.bar z) y) (w) : ∀ᶠ q in JetModuleSystems.most Λ.B, dist (y q) (E Λ w) ≤ dist z (cn c.S e w) :=
  (B.blk _ z fz _ ((family_copy_and_op fz.1 _).1 (ind c.S w)) y (fun _ => π.w.S.ren 1 (E Λ w)) hy (by rw [B.const]; exact (piecesStatement_holds _ _ _ π.w.S).cp 1 _)).mono fun q a => by
    simpa only [E.Cx.cn, o₁, o₂, Equiv.Perm.coe_one, Pi.one_apply, MumfordTateTateForms.N.functionMatrix_id, one_kronecker_one, rename_one_apply, (moduleSystemLawsStatement_holds _ _ _ _).op_one] using a 1 1
theorem ray {X Y : Type*} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {z F : X} {y F' : Y} (e : nrm F' = nrm F) (le : ip y F' ≤ 0)
    (s : ∀ m : ℕ, dist y ((m : ℝ≥0) • F') ≤ dist z ((m : ℝ≥0) • F)) : ip z F ≤ 0 := by
  by_contra! o
  obtain ⟨m, hm⟩ := exists_nat_gt (nrm z ^ 2 / (2 * ip z F))
  have := pow_le_pow_left₀ dist_nonneg (s m) 2
  rw [dist_sq_eq, dist_sq_eq, nrm_smul, nrm_smul, coneInner_smul_right, coneInner_smul_right, e, NNReal.coe_natCast] at this
  rw [div_lt_iff₀ (by positivity)] at hm
  nlinarith [sq_nonneg (nrm y), mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (neg_nonneg.2 le)]
theorem _root_.TranscendenceDegreeOne.E.rays_of_nodeToDiscPassage (hP : NodeToDiscPassage) (hO : ExistsPointOverDiscCentre) (hW : WholeJetsIsometricOnLow) : SpanningClassesTieStatement := fun k A dg 𝒮 𝒮₁ =>
  ((hP k A dg 𝒮 𝒮₁).and ((hO k A dg 𝒮 𝒮₁).and (hW k A dg 𝒮 𝒮₁))).mono fun _ ⟨hP, hO, hW⟩ K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ _ _ N e d₁ d₂ sd d₃ S N' I dv z ⟨fz, mz⟩ => by
  obtain ⟨π, Λ, t, hr, -, ex, ov⟩ := hO _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e d₁ d₂ sd d₃ _ _ S (fun j => c.sc 1 j * c.τ j ^ 4 + 1) (fun _ => Nat.succ_pos _)
    (.of_forall fun j => by simp)
  have R : Le' (c := c) 4 (c.sc 1 ·) (π.r ·) := .of_forall fun j => by simp [hr]
  have Br := (hW _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ _ π e Λ ex.localData_fits_of_exact ((R.and ((c.sc_top (i := 1) (by omega)).eventually_ge_atTop 1)).mono fun j a =>
    le_trans (mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 a.2) (by positivity)) a.1)).1
  have sm := c.sc_Q₀ 4 (r := 0) (i := 1) (by omega) (by simpa using c.E_pos)
  have Q := piecesStatement_holds _ _ _ π.w.S
  obtain ⟨y, hy⟩ := (Br.val _ z fz).2.2.1
  have fx := fun (x : Fin S.J × ℕ) => (Q.congr _ _ _ hy).1 ((congrArg (π.w.S.IsDirectSumOfPieces · _) (dist_le_zero.1 (hP _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e d₁ d₂ sd d₃ _ π _ _ _ _ _ _ _ _
    (S.r x.1) Λ _ z 0 (ov _).1 (by rw [show π.io = S.j.comp (algebraMap K ℂ) from RingHom.ext (ov x.1).1.2.2.1]; exact (S.int _).1) ((ex.2.and sd).mono fun j b v => (b.1.1 v).trans (b.2 _))
    (by simpa [hr, Lil] using (IsSmallAgainst.of_le sm.top sm).lim) R ex.localData_fits_of_exact (ov _).2.1 (mz x.1 (I + x.2) (Nat.le_add_right _ _))))).mp (move_pieces Λ hy))
  obtain ⟨q, -, fx, sh⟩ := ((Q.pick Λ.B (fun _ => Finset.univ) 1 one_pos (.of_forall fun _ => (one_mul _).le)).and_eventually
    ((eventually_countable_forall.2 fx).and (eventually_countable_forall.2 fun m : ℕ => blk_sh Λ Br fz hy ((m : ℝ≥0) • pv N' 1)))).exists
  have se := rays_auxiliary_lemma Λ R
  have ci : Iso (cn (M := one c.b) c.S e) := (operator_laws.cp_iso 1).comp ((operator_laws.cp_iso 1).comp ind_iso.1)
  rw [FZ_eq]
  exact ray ((se.nrm _ ray_point_mem_cone).trans (ci.nrm_eq _).symm) (blk_le Λ S R dv t (fun j => Λ.sh j (q j).1) (fun i => (ov i).2.2) fun i x => ⟨_, keeps_add₂ d₂.1 _ _, fx (i, x)⟩)
    fun m => by rw [← se.isoOn.1 _ _ ray_point_mem_cone, ← ci.smul]; exact sh m
end DF

end TranscendenceDegreeOne.E
