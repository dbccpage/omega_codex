import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.TwistedInducedPoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ConjugateMoves
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.EquivalentSums
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.IntegralRowChange

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Dx
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂ Loc FunOf)
open Ca (ut Vr xa Ut)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {e e' : BoxSides c.b c.V} {ι κ ν : ExponentialSizeIndexSets c.b} {y : Lt} {w : c.S.X (P v)} {x : c.S.X (c.SideAuxiliaryType (P v) e)} {j : ℕ} {N s M : ℕ → ℕ} {Γ : ℕ → Type} {Y : Vr Γ}
variable (v Y) in
abbrev pK : c.S.X (P v) := c.K.pt (P v) Y
abbrev pz (Y : ∀ j, ι.ι j → NameSampleSpace → Γ j) : c.S.X ι := c.K.S.par fun j a => (ut c.toRc).fz A.toLeveledPartitionPartyModel j (Y j a)
section
variable {Y : ∀ j, ι.ι j → NameSampleSpace → Γ j} (h : (ut c.toRc).SmU Y)
include h
theorem copy_familyPoint (ρ : RenamingFamily ν) : (ut c.toRc).SmU (fun j (a : (ι.mul ν).ι j) => variableMap₂ (ρ j a.2) (Y j a.1)) ∧
    c.S.cp ρ (pz Y) = pz (ι := ι.mul ν) fun j a => variableMap₂ (ρ j a.2) (Y j a.1) :=
  have t : (ut c.toRc).SmU (fun j (a : (ι.mul ν).ι j) => variableMap₂ (ρ j a.2) (Y j a.1)) := h.imp fun _ h => h.mono fun _ h a => ⟨(h _).1.variableMap₅ _, (Ca.H_vmv (h _).1 _).trans_le (h _).2⟩
  ⟨t, (c.K.S.partition_copy ρ _ h.tight).trans (c.K.S.par_congr (ι := ι.mul ν) t.tight (h.choose_spec.mono fun j b => funext fun _ => (Ca.mv_fz _ j _ (b _).1).symm)).symm⟩
theorem op_familyPoint {Y' : ∀ j, κ.ι j → NameSampleSpace → Γ j} (h' : (ut c.toRc).SmU Y') {t : Mat (ConstantFieldFamily K) κ ι} (q : c.S.AsymptoticMatrixCondition t) (b : ∀ j a' a, t j a' a ≠ 0 → Y' j a' = Y j a) :
    c.S.op t (pz Y) = pz Y' := c.K.S.par_op t _ _ q h.tight h'.tight (.of_forall fun j a' a z => congrArg _ (b j a' a z))
end
theorem eq_of_functionMatrix_ne_zero {α β : Type} {f : α → β} {a' a} (h : mx K f a' a ≠ 0) : a' = f a := by_contra fun z => h (if_neg z)
variable (h : (ut c.toRc).Sm Y)
include h
theorem su {T : ℕ → Type} : (ut c.toRc).SmU fun j (_ : T j) => Y j := h.imp fun _ h => h.mono fun _ a _ => a
theorem copy_variablePoint : c.S.cp (ν := ν) 1 (pK v Y) = c.K.pt _ Y := (copy_familyPoint (su h) 1).2
theorem carrier_orthogonality_copy_lemma : c.S.cp (ν := ν) 1 (ind c.S (pK v Y)) = pz (ι := (FrameProductIndex v).mul ν) fun j a => variableMap₂ (c.π j (c.eF j a.1.1)) (Y j) := by
  obtain ⟨a, b⟩ := copy_familyPoint (ι := P v) (ν := c.Fx) (su h) fun j x => c.π j (c.eF j x)
  have t := h.smU fun j (x : (FrameProductIndex v).ι j) => c.π j (c.eF j x.1)
  rw [ind, show pK v Y = pz fun j _ => Y j from rfl, b, op_familyPoint (ι := (P v).mul c.Fx) (κ := FrameProductIndex v) a t Ca.swap_matrix_quasiIsometry fun j _ _ z => by rw [eq_of_functionMatrix_ne_zero z, Prod.fst_swap], (copy_familyPoint (ι := FrameProductIndex v) t 1).2]
  rfl
theorem variablePoint_mem (H) : pK v Y ∈ c.BoundedElements₂ H _ := c.g.toGlobalLocalConeSystem.par_mem _ _ _ (c.heightBound_admissible _) (su h).par
theorem reduction_variablePoint : c.red v (pK v Y) = (c.pl v).pt (P v) Y :=
  (c.g.toGlobalLocalConeSystem.red_par v _ _ h.tight).trans ((c.pl v).S.par_congr h.tight (h.loc.mono fun j a => funext fun _ => (Ca.red_fz _ _ j a).symm)).symm
theorem move_fixes_variablePoint {T θ} (R : Rep e (onP v T) θ) (G : c.cov.Good e) : mv e (onP v T) (cn c.S e (pK v Y)) = cn c.S e (pK v Y) := by
  obtain ⟨Ψ, F⟩ := full_ex' G
  have V := c.bk.const Ψ (ind c.S (pK v Y)) G
  refine F.inj (R.mv_val F V) ?_
  have t := h.smU fun j (a : ((FrameProductIndex v).mul (c.β.mul e.ix)).ι j) => c.π j (c.eF j a.1.1)
  rwa [carrier_orthogonality_copy_lemma h, op_familyPoint t t (R.val G F).1 fun j a' a z => ?_, ← carrier_orthogonality_copy_lemma h]
  rw [show a'.1.1 = a.1.1 from by_contra fun b => z (by simp [onM, via, one_apply_ne b])]
theorem inner_copy_nonneg₂ (p : ∀ r, 0 ≤ ip w (pK v (Ca.vm r Y))) (ρ : RenamingFamily ν) : 0 ≤ ip (c.S.cp 1 w) (c.S.cp ρ (pK v Y)) := by
  have := pow_le_pow_left₀ dist_nonneg (c.K.S.cp_le 1 ρ w (pK v Y) √(nrm w ^ 2 + nrm (pK v Y) ^ 2) fun q => Real.le_sqrt_of_sq_le (by
    have a := p fun j => ρ j (q j)
    have b : c.K.S.ren (fun j => (1 : RenamingFamily ν) j (q j)) w = w := renaming_one_apply (S := c.S) w
    rw [dist_sq_eq, b, (c.K.S.rename_iso _).nrm_eq, show c.K.S.ren _ (pK v Y) = pK v _ from Ca.ren_pt h _]; linarith)) 2
  rw [Real.sq_sqrt (by positivity), dist_sq_eq, (c.K.S.cp_iso _).nrm_eq, (c.K.S.cp_iso _).nrm_eq] at this
  change 0 ≤ ip (c.K.S.cp 1 w) (c.K.S.cp ρ (pK v Y))
  linarith
omit h in
theorem mem_lowPart_of_mem (hC : 2 * c.h ≤ c.C) (I : c.WindowInRange v) (T : Thin v e s) (m : w ∈ c.BoundedElements₂ (s * c.τ ^ 3) _) : cn c.S e w ∈ Lo s e :=
  have G := T.good hC I; have B := c.heightBound_admissible (s * c.τ ^ 3); let ⟨Ψ, _⟩ := full_ex' G
  ⟨(c.bk.into _ _ _ (c.bk.const Ψ _ G)).1, c.g.hK.cp_mem _ _ _ _ B _ (c.g.hK.cp_mem _ _ _ _ B _ (ind_iso.2 _ B w m))⟩
variable (v Y) in
abbrev pT (o : BoxSides c.b (Fin n)) := pz (ι := (FrameProductIndex v).mul (c.Gx.mul o.ix)) fun j a => variableMap₂ (c.π j (c.eF j a.1.1) * c.π j (PeriodBoundGradedLattices.unitOrOne₂ (θ j a.2.1))⁻¹) (Y j)
omit h in
theorem eq_mul_inv_theta_of_entry_ne_zero {o : BoxSides c.b (Fin n)} {u a' a} (z : vi (rS K o) (tA v u) j a' a ≠ 0) : c.eF j a'.1.1 = c.eF j a.1.1 * (PeriodBoundGradedLattices.unitOrOne₂ (θ j a.2.1))⁻¹ := by
  obtain ⟨z₁, z⟩ := ite_ne_right_iff.1 (mt ((jetBlockDiagonal_apply (o.e j) (tA v u j a'.1 a.1) a'.2 a.2).trans ·) z)
  refine by_contra fun b => z ?_
  rw [show tA v u j a'.1 a.1 a'.2.1 = 0 from mul_eq_zero_of_left (if_neg fun q => b (by
    rw [q, z₁, Equiv.apply_symm_apply]; exact congrArg _ (Units.ext (coe_toUnit_of_isUnit (Units.isUnit _))))) _, jm, zero_mul, map_zero]
theorem op_pT {o : BoxSides c.b (Fin n)} {u} (q : c.S.AsymptoticMatrixCondition (vi (rS K o) (tA v u))) : c.S.op (vi (rS K o) (tA v u)) (pT v Y o) = c.S.cp 1 (ind c.S (pK v Y)) := by
  rw [carrier_orthogonality_copy_lemma h]
  exact op_familyPoint (h.smU _) (h.smU _) q fun j a' a z => by rw [eq_mul_inv_theta_of_entry_ne_zero z, map_mul]
theorem inner_copy_induced_nonneg {o : BoxSides c.b (Fin n)} (p : ∀ r, 0 ≤ ip w (pK v (Ca.vm r Y))) : 0 ≤ ip (c.S.cp 1 (ind c.S w)) (pT v Y o) := by
  have i : c.S.AsymptoticMatrixCondition (ι := (FrameProductIndex v).mul (c.Gx.mul o.ix)) (κ := ((P v).mul (c.Gx.mul o.ix)).mul c.Fx) _ := quasiInvertible_of_equiv fun _ => eI _ _ _
  obtain ⟨p₁, p₂⟩ := copy_familyPoint (ι := P v) (ν := c.Gx.mul o.ix) (su h) fun j x => c.π j (PeriodBoundGradedLattices.unitOrOne₂ (θ j x.1))⁻¹
  obtain ⟨p₃, p₄⟩ := copy_familyPoint (ι := (P v).mul (c.Gx.mul o.ix)) (ν := c.Fx) p₁ fun j x => c.π j (c.eF j x)
  rw [← (lw.op_iso _ i).1.cone_inner_map_map, op_copy_induced, op_familyPoint (h.smU _) p₃ i fun j _ _ z => by rw [eq_of_functionMatrix_ne_zero z]; rfl, ← p₄, (lw.cp_iso _).cone_inner_map_map, ← p₂]
  exact inner_copy_nonneg₂ h p _
section
variable (O : OmU c) (hC : 2 * c.h ≤ c.C) (I : c.WindowInRange v) (T : Thin v e s) (L : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam)) (α : At (c := c) s M)
include O hC I T L
theorem carrier_image_eq_reduction : α.see (cn c.S e (pK v Y)) = α.E.red (pT v Y α.o) := by
  obtain ⟨t₁, t₂, -⟩ := tame' (v := v) α.mem (α.ord hC I T L) α.ok.2.2.2.1 ((α.num hC I T).mono fun _ a => a.2.2.2.2.1) α.ok.2.2.2.2.2.2.1
  choose u b k using fun j => tw_near (v := v) (y := ⟨0, 0, 0⟩) O α.z α.o j (-α.r j)
  obtain ⟨q, f⟩ := α.E.act_red (θ := vi (rS K α.o) (tA v fun j => u j)) t₂.2.1 (.of_up (.of_forall k))
  refine (α.see_eq_act_reduction (c.bk.const α.Ψ _ (T.good hC I))).trans ?_
  rw [funext (readingMatrix_eq_sheet v α.z α.o), (α.E.act_mul _ _ t₂.1 (t₁ _).1).2, act_one_kronecker_of_tame α.E (t₁ _).1, ← op_pT h q]
  refine (congrArg _ (f _).symm).trans (((α.E.act_mul _ _ t₂.1 t₂.2.1).2 _).symm.trans ?_)
  rw [act_congr α.E (t₂.1.mul t₂.2.1) (t₂.2.2.mono fun j p => mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 p)), α.E.act_one]
include α
theorem inner_carrier_nonneg (a : Car s M w x) (p : ∀ r, 0 ≤ ip w (pK v (Ca.vm r Y))) : 0 ≤ ip x (cn c.S e (pK v Y)) := by
  have G := c.bk.cn (FrameProductIndex v) e (T.good hC I)
  rw [← (See.of (G.2.inter (c.isClosed_boundCone _ _)) (G.1.inter (c.isCone_boundCone _ _)) (α.sees hC I T L).2.1).ip a.1 (mem_lowPart_of_mem hC I T (variablePoint_mem h _)), carrier_image_eq_reduction h O hC I T L, a.2 α]
  exact (inner_copy_induced_nonneg h p).trans (inner_le_of_short_map (α.E.red_lip _).1 (fun x => ((α.E.red_lip _).2 x).1) _ _)
end
omit h in
theorem co_pos {X : Type} [MetricSpace X] [Hadamard X] [HCone X] {B : Set X} {x y : X} (m : x ∈ HadamardCones.co B) (p : ∀ z ∈ B, 0 ≤ ip z y) : 0 ≤ ip x y :=
  m {z | 0 ≤ ip z y} (HadamardCones.closedConvex_setOf_le_inner₂ _ _).1 ⟨(coneInner_zero_left _).ge, fun r x m => (mul_nonneg r.2 m).trans (coneInner_smul_left _ _ _).ge,
    fun x m x' m' => (add_nonneg (m.trans_eq (coneInner_comm x y)) (m'.trans_eq (coneInner_comm x' y))).trans ((coneInner_box_superadditive y x x').trans_eq (coneInner_comm _ _))⟩ p
theorem xa_pos (H : c.Regs) (I : c.WindowInRange v) {σ : Type} [Fintype σ] {ε : c.Fm σ} {f} (m : c.Sm' ε f) : 0 ≤ ip (xa v ε f) (Ca.pp v Y) := by
  obtain ⟨C, a⟩ := id h
  obtain ⟨Y', b, d⟩ : ∃ Y' : Vr Γ, (∀ᶠ j in c.UU, Y' j = Y j) ∧ ∀ j, Loc (Y' j) := ⟨fun j => if Loc (Y j) then Y j else fun _ => Y j default,
    a.mono fun j a => if_pos a.1, fun j => by dsimp only; split_ifs with z; exacts [z, ⟨∅, fun _ _ _ => rfl⟩]⟩
  have z : Ca.pp v Y = Ca.pp v Y' := Ca.pt_congr h (b.mono fun j b => by rw [b]; exact ⟨fun _ _ => id, fun _ _ => id⟩)
  rw [z]
  exact co_pos (B := Set.range (Ca.a1 v ε f)) (Ca.xa_sub H I m Function.injective_id).1 <| Set.forall_mem_range.2 fun p =>
    (Ca.rx H I m).pos p Y' C d ((a.and b).mono fun j a => by rw [a.2]; exact a.1.2)
theorem nz_perp (I : c.WindowInRange v) (al : Alg v) {σ : Type} [Fintype σ] {ρ : ∀ j, σ → c.LevelRowIndex j} (i : ∀ᶠ j in c.UU, (ρ j).Injective) (d) {𝓘} (F : c.FrR 𝓘)
    (o : ∀ j, DependsOn (Y j) (𝓘 j : Set Name)) : ip (nz v d (c.sg ρ) 0) ((c.pl v).pt (P v) Y) = 0 := by
  obtain ⟨E, t⟩ := hat_q I (f := 0) (Adm.ad ⟨0, .of_forall fun _ => ⟨∅, fun _ _ _ _ => rfl, by simp⟩⟩) (independent_rowForm i) F
  have q := lw (S := NodeModuleSystem v).op_iso _ al.jetq
  rw [← q.1.cone_inner_map_map, show (NodeModuleSystem v).op _ (nz v d (c.sg ρ) 0) = _ from @Function.invFun_eq _ _ ⟨0⟩ _ _ (q.2 _),
    show (NodeModuleSystem v).op _ ((c.pl v).pt (P v) Y) = (c.pl v).pt (P v) Y from Ca.op_pt (S := (c.pl v).S) h al.jetq]
  simp only [zq, U.jetSum_eq_of_coefficients]
  refine (congrArg (ip · _) (U.limit_intJetSum_eq_limit_scaledJetSum I.scale_at_large_prime (fun _ => U.sum_jetCoeff_le_one _) (c.pl v).S t.hh (t.wh I.scale_at_large_prime))).trans ?_
  exact U.inner_limit_eq_of_tendsto _ (U.tight_scaledJetSum I.scale_at_large_prime (fun _ => U.sum_jetCoeff_le_one _) _) h.tight (tendsto_const_nhds.congr fun u => (U.inner_scaledJetSum_eq_zero_of_indep (t.1 _ _).2
    ((U.fix_cone _).smul _ (U.fix_mono (U.fix_FZ ⟨_, o _⟩) (JetTheory.FreshCopies.funOf_coordinateRestriction₂ (o _))))).symm)

end TranscendenceDegreeOne.E.Dx
