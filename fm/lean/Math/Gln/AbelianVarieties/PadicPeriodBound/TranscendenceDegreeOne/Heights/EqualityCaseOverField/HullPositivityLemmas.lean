import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseOverField
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Square
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ProjectionsInCone
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.SumOfCopies
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.CyclicModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsInReading
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Renamings

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren coord iv nm)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetTheory.FiniteVariables X HadamardCones
namespace Ep
theorem inner_add_le_inner_add_norm_mul_norm {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] (x h F : X) : ip x (h ⊞₂ F) ≤ ip x F + nrm x * nrm h := by
  have b := product_sub_product_le x (F ⊞₂ h) F
  rw [dist_comm, dist_box_self, box_comm] at b; linarith
theorem near {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] {C : Set X} {u h h' F : X} {σ : X → X} (cl : IsClosed C) (cn : IsClosedUnderAddSmul C) (mu : u ∈ C) (mh : h' ∈ C)
    (o : ∀ z ∈ C, ip z F ≤ 0) (nu : nrm u = nrm h) (uF : ip u F = 0) (bx : u ⊞₂ F = h ⊞₂ F) (uh : ip u h' = 0) (p : Perp {h'} {h, F}) (i : Iso σ)
    (m : ∀ z ∈ C, σ z ∈ C) (fF : σ F = F) (fh : σ (h ⊞₂ h') = h ⊞₂ h') : σ (u ⊞₂ h') = u ⊞₂ h' := by
  obtain ⟨a, b, -⟩ := p.assoc
  have q : ip h' h = 0 := p.ip0 (by simp) (by simp)
  have e : nrm (u ⊞₂ h') ^ 2 = nrm (h' ⊞₂ h) ^ 2 := by rw [nrm_box_sq, nrm_box_sq, uh, q, nu]; ring
  have w : nrm (h' ⊞₂ h) ^ 2 ≤ ip (u ⊞₂ h') ((h' ⊞₂ h) ⊞₂ F) := by
    have s := coneInner_box_superadditive ((h' ⊞₂ h) ⊞₂ F) u h'
    have t := coneInner_box_superadditive u h' (u ⊞₂ F)
    rw [HadamardCones.inner_box_self₄, bx, a, uh, uF] at t
    have v := HadamardCones.inner_box_self₄ h' (h ⊞₂ F)
    rw [a, ← a, b, a] at v
    rw [coneInner_comm _ u, coneInner_comm _ h', coneInner_comm _ (u ⊞₂ h')] at s
    rw [nrm_box_sq, q, ← nu]; linarith
  refine least_uniq ((IsClosedConvex.of cl cn).inter (closedConvex_setOf_le_inner₂ ((h' ⊞₂ h) ⊞₂ F) (nrm (h' ⊞₂ h) ^ 2))) (fun z r => ?_) ⟨m _ (cn.box mu mh), ?_⟩ ⟨cn.box mu mh, w⟩
    (by rw [i.nrm_eq, e]) e.le
  · have s := (le_trans r.2 (inner_add_le_inner_add_norm_mul_norm z (h' ⊞₂ h) F))
    nlinarith [o z r.1, sq_nonneg (nrm z - nrm (h' ⊞₂ h))]
  · have : σ ((h' ⊞₂ h) ⊞₂ F) = (h' ⊞₂ h) ⊞₂ F := by rw [i.box, box_comm h', fh, fF]
    rw [Set.mem_setOf_eq, ← this, i.cone_inner_map_map]; exact w
theorem ev_all {F : Filter ℕ} {A : ℕ → Type} [∀ j, Nonempty (A j)] {P : ∀ j, A j → Prop} (h : ∀ f : ∀ j, A j, ∀ᶠ j in F, P j (f j)) : ∀ᶠ j in F, ∀ a, P j a :=
  (h fun j => epsilon fun a => ¬P j a).mono fun _ p a => by_contra fun q => epsilon_spec (p := fun a => ¬P _ a) ⟨a, q⟩ p
section
variable {b : Base} {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem b R CoverAuxTypeFamily} {ι κ ν : ExponentialSizeIndexSets b}
theorem rename_operator_comm (r) (θ : Mat R κ ι) (x) : S.ren r (S.op θ x) = S.op θ (S.ren r x) := by
  by_cases q : S.AsymptoticMatrixCondition θ
  · exact (lw S).rename_operator_comm _ _ q x
  · simp only [UltrafilterModuleSystem.op, dif_neg q]; exact ((lw S).rename_iso r).zero
theorem rename_grading_comm (r) {d} {ρ : RenamingFamily ι} (f : IsConstantOnFibres d ρ) (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ a, r j * ρ j a = ρ j a * r j) (x) : S.ren r (S.gr d ρ x) = S.gr d ρ (S.ren r x) := by
  have a := (lw S).grading_rename_compat d ρ r 1 x f
  have a' := (lw S).grading_rename_compat d ρ 1 r x f
  rw [renaming_one_apply₂] at a a'
  rw [a, a']
  exact congrFun ((lw S).gr_congr d d _ _ (h.mono fun j h => ⟨fun _ _ => .rfl, funext fun a => by simp [h]⟩) (fun j a a' z => by simp only [f j a a' z])
    fun j a a' z => by simp only [f j a a' z]) x
theorem move_rename₂ (r) (θ : Mat R ι ι) {d} {ρ : RenamingFamily ι} (f : IsConstantOnFibres d ρ) (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ a, Commute (r j) (ρ j a)) (x) :
    dist (S.op θ (S.gr d ρ (S.ren r x))) (S.ren r x) = dist (S.op θ (S.gr d ρ x)) x := by rw [← rename_grading_comm r f h, ← rename_operator_comm, ((lw _).rename_iso _).dist_eq]
theorem rename_copy_eq (r) (x : S.X ι) : S.ren r (S.cp (ν := ν) 1 x) = S.cp 1 (S.ren r x) := by
  have a := (lw S).rename_copies_rename₂ (ν := ν) 1 r 1 x
  have a' := (lw S).rename_copies_rename₂ (ν := ν) 1 1 r x
  rw [renaming_one_apply₂] at a a'
  rw [a, a']; simp
end
variable {e : BoxSides c.b c.V} {N : c.PartialDegreeName c.V c.σU} {h : HullContext c.toRc c.V} {I : ℕ → Finset Name}
theorem ht : Tendsto c.b.H₀ c.b.U atTop := tendsto_atTop_mono' _ c.H₀_ge ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp c.τ_top))
theorem family_rename {ι} {u} (f : Fam (ι := ι) e u) (r) : Fam e (c.S.ren r u) := ⟨f.1, ((Lf.vw ht c.S c.V).ren e (Lf.JetModuleFamily _ e) r u f.2.1).1, by
  have a := (mapsIntoStatement_holds _ _ _ c.S).conj _ r⁻¹ r (fun _ => 1) (fun _ => 1) (c.S.ren r u) u .one .one (by
    rw [(lw _).op_one, ← (lw _).ren_mul, inv_mul_cancel, renaming_one_apply₂]; exact f.2.2)
  rw [(lw _).op_one] at a
  exact (mapsIntoStatement_holds _ _ _ c.S).mono _ _ _ _ a (.of_forall fun j p m => Submodule.subset_span ⟨p, m, by ext1 <;> simp [m.1]⟩)⟩
theorem add_comm' (M : c.Nms c.V) (d : c.DisjointNames N.I (Base (c := c))) {R} (f : c.Fr N.I R) (x : ℕ) : ∀ᶠ j in c.UU, ∀ F : ℕ → c.σU → PolynomialsIn c.V,
    Commute (N.add R j) (N.add (fun j ω α => col (c := c) (true, x, 1) j ω • F j α) j) := ev_all fun F => by
  have f' : c.Fr N.I fun j ω α => col (c := c) (true, x, 1) j ω • F j j α :=
    TE.fr_of (J := Cx.Base (c := c)) (.of_forall fun j ω ω' z => by
      simp only [Cx.col, cond, Rc.ξ, iv]; rw [TN.co_eq (z _ (by simp [Cx.Base]))]) (TE.namesDisjoint_symm d)
  filter_upwards [(M.add N _ _ f f').2, (M.add N _ _ f' f).2] with j u u'
  rw [add_comm R] at u
  have := u.1.symm.trans u'.1
  simp only [PartialDegreeName.add] at this ⊢
  exact this
theorem hull_point_rename_fixed (M : c.Nms c.V) (d : c.DisjointNames N.I (Base (c := c))) {R} (f : c.Fr N.I R) {S : Sp₀ c} {J} {z : X₁ e} (m : z ∈ S.Fix N true J 1 e) :
    c.S.ren (N.add R) z ∈ S.Fix N true J 1 e := ⟨family_rename m.1 _, fun i x hx => by
  obtain ⟨t, y, a, v, s⟩ := m.2 i x hx
  exact ⟨t, _, a, (c.bk.ren _ _ _ (N.add R) 1 v).1, (move_rename₂ (ι := (S.r i).I) _ _ (fun j a a' z => by simp only [(equivFin _).injective (Fin.ext z)])
    ((add_comm' M d f x).mono fun j u a => u _) y).trans_le s⟩⟩
end Ep

end TranscendenceDegreeOne.E
