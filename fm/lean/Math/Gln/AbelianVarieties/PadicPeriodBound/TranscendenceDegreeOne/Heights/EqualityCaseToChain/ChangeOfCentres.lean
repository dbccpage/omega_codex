import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.IndexEquivalences
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsInReading
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Renamings
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part02
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part07
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.FK
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.UltrafilterModuleSystem Classical Lf
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S (one)
open MumfordTateTateForms.LG Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂)
open HadamardCones (IsometryFamily)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {e : BoxSides c.b c.V} {ι κ ν : ExponentialSizeIndexSets c.b}
theorem H_top : Tendsto c.b.H₀ c.b.U atTop := tendsto_atTop_mono' _ c.H₀_ge ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp c.τ_top))
theorem mem_base (j y) : nm (l ^ c.ν j) (c.nl j (.inl y)) ∈ c.Base j := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
theorem eventually_unit_action_renaming : ∀ᶠ j in c.UU, ∀ h, ∀ J ⊇ c.Base j, Renaming (c.π j h).1 J := by
  filter_upwards [c.ν_eq, c.Q_top.eventually_ge_atTop 2] with j N Q h J s
  have two : 2 ≤ l ^ c.ν j := by
    have := (Q.trans (Nat.le_self_pow (by have := c.lam_ge; omega) _)).trans N.1
    rw [mul_comm, pow_mul] at this
    exact by_contra fun z => absurd (this.trans (Nat.pow_le_pow_left (show _ ≤ 1 by omega) 2)) (by simp)
  refine TN.rn_iff.2 ⟨fun ω x m => (c.π_eq j h ω).2 x fun y z => m (z ▸ s (mem_base j y)), fun ω ω' z x m => ?_⟩
  by_cases u : ∃ y, x = nm (l ^ c.ν j) (c.nl j (.inl y))
  · obtain ⟨y, rfl⟩ := u
    refine TN.coord_inj two (congrFun ((c.π_eq j h ω).1.trans (Eq.trans ?_ (c.π_eq j h ω').1.symm)) y)
    have m₂ y : nm (c.μ' j) (c.nl j (.inr y)) ∈ c.Base j := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
    have m₃ y : nm (c.μ () j) (c.nc j y) ∈ c.Base j := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))
    simp only [Rc.ξ, iv, coord, z _ (s (mem_base j _)), z _ (s (m₂ _)), z _ (s (m₃ _))]
  · rw [(c.π_eq j h ω).2 x (not_exists.1 u), (c.π_eq j h ω').2 x (not_exists.1 u), z x m]
theorem pi_preserves {I} (d : c.DisjointNames I c.Base) (h : ∀ j, (c.AffineMapsAtLevel j)ˣ) : c.KeepsNames I fun j => c.π j (h j) :=
  d.mono fun j d ω x m => (c.π_eq j _ ω).2 x fun y z => Finset.disjoint_left.1 d m (z ▸ mem_base j y)
def kpG (I : Finset Name) : Subgroup Ren where
  carrier := {r | ∀ ω, ∀ a ∈ I, r.1 ω a = ω a}
  one_mem' _ _ _ := rfl
  mul_mem' h h' ω a m := (h _ a m).trans (h' ω a m)
  inv_mem' h := TN.off_symm.2 h
theorem indexMap_injective₂ {T : Type} [Fintype T] : Function.Injective fun q : T => (equivFin _ q : ℕ) := fun _ _ z => (equivFin _).injective (Fin.ext z)
theorem fbF (ρ : RenamingFamily c.Fx) : IsConstantOnFibres (ι := c.SideAuxiliaryType ι e) (fun _ x => equivFin _ x.1.1.1) fun j x => ρ j x.1.1.1 := fun j _ _ z => congrArg (ρ j) (indexMap_injective₂ z)
theorem rename_eq_self_of_keeps {u : X₁ e} {I} (s : Spl c.S e u) (h : ∀ r, c.KeepsNames I r → c.KeepsNames c.Bas r → c.S.ren r (unt e u) = unt e u) (r) (a : c.KeepsNames I r) (a' : c.KeepsNames c.Base r) :
    c.S.ren r u = u := by
  have gg := fun ρ ρ' : RenamingFamily c.Fx => (lw c.S).gr_gr _ _ _ _ (fbF (ι := one c.b) (e := e) ρ) (fbF ρ') fun _ _ _ z => z
  let π : RenamingFamily c.Fx := fun j x => c.π j (c.eF j x)
  have o : c.S.gr (ι := c.SideAuxiliaryType (one c.b) e) (fun _ x => equivFin _ x.1.1.1) (fun j x => π j x.1.1.1) (unt e u) = u :=
    (gg π⁻¹ π u).trans ((congrArg (c.S.gr _ · u) (funext₂ fun _ _ => mul_inv_cancel _)).trans s)
  have f := gr_fix (ι := ((one c.b).mul c.β).mul e.ix) (ν := c.Fx) (κ := c.SideAuxiliaryType (one c.b) e) (fun _ => ⟨fun x => (((x.2, x.1.1.1), x.1.1.2), x.1.2),
    fun x => (((x.1.1.2, x.1.2), x.2), x.1.1.1), fun _ => rfl, fun _ => rfl⟩) (fun _ => indexMap_injective₂) (fun j => kpG (I j ∪ c.Base j))
    (ρ := fun j x => (π j x)⁻¹ * r j * π j x) (x := unt e u) (by
      filter_upwards [eventually_unit_action_renaming, a, a'] with j z a a' q
      exact TN.conj (z _ _ Finset.subset_union_right) fun ω x m => (Finset.mem_union.1 m).elim (a ω x) (a' ω x))
    ((gg π⁻¹ 1 u).trans (congrArg (c.S.gr _ · u) (funext₂ fun _ _ => one_mul _))) fun t => h _
      (.of_forall fun j ω x m => (t j).2 ω x (Finset.mem_union_left _ m)) (.of_forall fun j ω x m => (t j).2 ω x (Finset.mem_union_right _
        ((Finset.mem_union.1 m).elim (fun m => Finset.mem_union_left _ (Finset.mem_union_left _ m)) (Finset.mem_union_right _))))
  have t := (lw c.S).grading_rename_compat _ _ r 1 (unt e u) (fbF π)
  rw [rename_one_eq_self₂, o] at t
  refine t.trans (Eq.trans ?_ ((gg (fun j x => (π j x)⁻¹ * r j * π j x) π _).symm.trans ((congrArg _ f).trans o)))
  exact congrArg (c.S.gr _ · _) (funext₂ fun _ _ => by simp [mul_assoc])

theorem widen_eq_spread (y : c.S.X (c.O e)) : wid c.S e y = renamedCopies c.S (ι := c.F₁.mul c.β) (fun j x => c.π j (c.eF j x.1.1)) y := widen_unitIndex _ y
theorem o₂_eq (t : Eqv ι κ) : o₂ c.S e (fun j => mx K (t j)) = c.S.op (ι := (ι.mul c.β).mul e.ix) (κ := (κ.mul c.β).mul e.ix)
    fun j => mx K (((t j).prodCongr (.refl _)).prodCongr (.refl _)) :=
  congrArg c.S.op ((congrArg (k1 · e.ix) (k1_eq t)).trans (k1_eq (ι := ι.mul c.β) (κ := κ.mul c.β) _))
variable (s : Bse c p)
theorem good : c.cov.Good s.e := s.T.mem.1.1.1
theorem hull_point_on_cover_properties (σ : Type) [Fintype σ] (M : c.PartialDegreeName c.V σ) (d : c.DisjointNames M.I c.Base) : s.hw M.G ∈ s.L ∧ Spl c.S s.e (s.hw M.G) ∧ IsG (dw k false) M.G s.e (hy s.h s.e s.t M.G) ∧
    s.hw M.G = renamedCopies c.S (ι := c.F₁.mul c.β) 1 (hy s.h s.e s.t M.G) ∧ unt s.e (s.hw M.G) = s.hw M.G ∧ (∀ r, c.KeepsNames M.I r → c.S.ren r (s.hw M.G) = s.hw M.G) ∧
    ∀ t : ∀ j, Equiv.Perm (c.F₁.ι j), o₂ c.S s.e (fun j => mx _ (t j)) (s.hw M.G) = s.hw M.G := by
  obtain ⟨C, N⟩ := s.num
  have gd := TE.gd_G s.hul.1 M
  have I : IsG (dw k false) M.G s.e (hy s.h s.e s.t M.G) := (s.hul.2.1.ex false _ M.G (fun _ => le_rfl) gd).2 s.e s.t s.up (by
    filter_upwards [N, c.num] with j a z u
    rw [a.2.2.2.1]
    cases u
    exacts [z.2.2.1.2, (Nat.div_le_self _ _).trans z.2.2.1.2])
  have r : ∀ r, c.KeepsNames M.I r → c.S.ren r (hy s.h s.e s.t M.G) = hy s.h s.e s.t M.G := fun r a => by
    have := s.hul.2.1.ren false (fun _ => 2 * k) _ _ r (fun _ => le_rfl) gd gd (TE.ae_eq ((TE.rename_eq_of_keeps a (TE.dep_G s.hul.1 M)).mono fun j e => ⟨e ▸ ⟨_, (s.hul.1.lo M).2 j⟩, e⟩))
    refine ((lw c.S).rename_operator_comm _ _ s.up _).trans (congrArg _ ((c.g.K.S.rename_copy_eq_copy_mul 1 r _).trans (copy_eq_copy_one_of_fixed (S := c.S) fun _ => Eq.trans ?_ this)))
    exact congrArg (c.S.ren · _) (funext fun _ => mul_one _)
  have f : ∀ h : ∀ j, (c.F₁.mul c.β).ι j → (c.AffineMapsAtLevel j)ˣ, renamedCopies c.S (fun j x => c.π j (h j x)) (hy s.h s.e s.t M.G) = renamedCopies c.S 1 _ := fun h =>
    congrArg _ (copy_eq_copy_one_of_fixed fun q => r _ (pi_preserves d _))
  have w : s.hw M.G = renamedCopies c.S (ι := c.F₁.mul c.β) 1 (hy s.h s.e s.t M.G) := (widen_eq_spread _).trans (f _)
  have gr := fun ρ : RenamingFamily c.Fx => gr_cm (S := c.S) (eS (c.F₁.mul c.β) s.e.ix) (fbF ρ) (s := fun j x => ρ j x.1.1) (fun _ _ _ _ => ⟨rfl, rfl⟩) (hy s.h s.e s.t M.G)
  rw [w]
  refine ⟨⟨by rw [spread_widening]; exact family_widening_of_modular H_top (good s) (modular_spread H_top I.2.1), (c.g.toGlobalLocalConeSystem.indexEmbedding_matrix_mem (c.heightBound_admissible _) (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (S := c.S) (eS _ _)) _).2
    (c.g.toGlobalLocalConeSystem.cp_mem _ _ _ _ (c.heightBound_admissible _) _ (boundedElements_mono 1 (.of_forall fun j => ?_) _ I.1))⟩, gr 1, I, rfl, (gr fun j x => (c.π j (c.eF j x))⁻¹).trans ?_, fun a h => (rename_induced_one_comm (eS _ _) a _).trans (by rw [r a h]; rfl), fun t => ?_⟩
  · rw [one_mul]; exact (Nat.div_le_self _ _).trans (Nat.le_self_pow four_ne_zero _)
  · simp only [← map_inv]; exact f _
  · rw [o₂_eq]
    exact op_perm_spread (ι := c.F₁.mul c.β) (fun j => (t j).prodCongr (.refl _)) _

section
open Ca
variable {Γ : ℕ → Type} {Y : Vr Γ}
variable (c) in
def uu : Ut c.b := ⟨c.lg, fun _ => Real.log_natCast_nonneg _, c.tendsto_logScale_atTop₃⟩
def CoverPointOfRenaming (Y : Vr Γ) (ρ : RenamingFamily ι) : c.S.X ι := c.g.K.S.par fun j a => (uu c).fz A.toLeveledPartitionPartyModel j (variableMap₂ (ρ j a) (Y j))
variable (h : (uu c).Sm Y)
include h
theorem party_move_eq_party_mul {σ ρ : RenamingFamily ι} : c.g.K.S.par (fun j a => A.mv (σ j a) ((uu c).fz A.toLeveledPartitionPartyModel j (variableMap₂ (ρ j a) (Y j)))) = CoverPointOfRenaming Y (σ * ρ) :=
  (c.g.K.S.par_congr (h.smU _).tight (h.loc.mono fun j a => funext fun _ => (mv_fz _ j _ (a.variableMap₅ _)).symm)).symm
theorem copy_party (σ : RenamingFamily ν) (ρ : RenamingFamily ι) : c.S.cp σ (CoverPointOfRenaming Y ρ) = CoverPointOfRenaming (ι := ι.mul ν) Y fun j a => σ j a.2 * ρ j a.1 :=
  (c.g.K.S.partition_copy σ _ (h.smU _).tight).trans (party_move_eq_party_mul h)
theorem grade_party {d} {σ : RenamingFamily ι} (f : IsConstantOnFibres d σ) (ρ) : c.S.gr d σ (CoverPointOfRenaming Y ρ) = CoverPointOfRenaming Y (σ * ρ) := (c.g.K.S.gr_par d σ _ f (h.smU _).tight).trans (party_move_eq_party_mul h)
theorem functionMatrix_op_party (t : Eqv ι κ) (ρ) : c.S.op (fun j => mx _ (t j)) (CoverPointOfRenaming Y ρ) = CoverPointOfRenaming Y fun j a => ρ j ((t j).symm a) :=
  c.g.K.S.par_op _ _ _ (PeriodBoundConeSystems.IsQuasiIsomorphism₂.equiv t) (h.smU _).tight (h.smU _).tight (.of_forall fun j a' a z => by
    rw [not_not.1 fun n => z (if_neg n)]; simp only [Equiv.symm_apply_apply])
theorem cover_point_mem_cone (ρ : RenamingFamily ι) (H) : CoverPointOfRenaming Y ρ ∈ c.BoundedElements₂ H ι := c.g.toGlobalLocalConeSystem.par_mem _ _ _ (c.heightBound_admissible _) (h.smU _).par
theorem par_eq : par e Y = CoverPointOfRenaming (ι := c.SideAuxiliaryType (one c.b) e) Y fun j x => c.π j (c.eF j x.1.1.1) := by
  change c.S.cp 1 (c.S.cp 1 (c.S.op (ι := (one c.b).mul c.Fx) (κ := c.F₁) (fun _ => mx _ (Equiv.prodComm _ _)) (c.S.cp _ (CoverPointOfRenaming Y 1)))) = _
  rw [copy_party h, functionMatrix_op_party h, copy_party h, copy_party h]; simp
theorem copy_cover_point : c.S.cp (ν := ν) 1 (c.S.cp (ν := κ) 1 (CoverPointOfRenaming (ι := ι) Y 1)) = CoverPointOfRenaming Y 1 := by rw [copy_party h, copy_party h]; exact congrArg _ (funext₂ fun _ _ => by simp)
theorem untwist_eq_copy_copy : unt e (par e Y) = c.S.cp 1 (c.S.cp 1 (c.K.pt c.F₁ Y)) := by
  rw [par_eq h]
  refine ((grade_party h (fbF fun j x => (c.π j (c.eF j x))⁻¹) _).trans (congrArg _ (funext₂ fun _ _ => ?_))).trans (copy_cover_point h).symm
  exact inv_mul_cancel _
end
def rtE {j : ℕ} (h : c.AffineMapsAtLevel j) : c.F₁.ι j ≃ c.F₁.ι j := ((c.eF j).trans ((Equiv.mulRight (PeriodBoundGradedLattices.unitOrOne₂ h)).trans (c.eF j).symm)).prodCongr (.refl _)
theorem kf : s.Kf where
  cn := have a := (c.bk.cn c.F₁ s.e (good s)).1
    have a' := c.isCone_boundCone (c.Q₀ ^ 4) ((c.F₁.mul c.β).mul s.e.ix)
    ⟨⟨a.1, a'.1⟩, fun r x m => ⟨a.2.1 r x m.1, a'.2.1 r x m.2⟩, fun x m y m' => ⟨a.2.2 x m.1 y m'.1, a'.2.2 x m.2 y m'.2⟩⟩
  kp := rename_eq_self_of_keeps s.T.mem.2 s.T.ren
  hw := hull_point_on_cover_properties s
  par Y C h := by
    have h : (uu c).Sm Y := ⟨C, h⟩
    refine ⟨⟨family_copy_copy H_top (good s) _, par_eq h ▸ cover_point_mem_cone h _ _⟩, ?_, untwist_eq_copy_copy h, untwist_eq_copy_copy h ▸ ⟨family_copy_copy H_top (good s) _, (copy_cover_point h).symm ▸ cover_point_mem_cone h 1 _⟩,
      fun Y' z => congrArg (cn c.S s.e) (c.g.K.S.par_congr h.tight (z.mono fun j z => by rw [z]; rfl)).symm, fun t => ?_, fun Λ x => ?_, fun ι κ θ d ρ r q f z =>
      ⟨s.π.w.op_par q fun _ => h.tight, (s.π.w.gr_par f h.tight).trans (congrArg _ (c.g.K.S.par_congr (h.vm r).tight ((h.loc.and z).mono fun j a => funext fun x => ?_)).symm)⟩⟩
    · rw [Spl, par_eq h, grade_party h fun _ _ _ _ => rfl, one_mul]
    · refine (congrFun (o₂_eq fun j => rtE (t j)) _).trans (Eq.trans ?_ (par_eq (h.vm fun j => (c.π j (PeriodBoundGradedLattices.unitOrOne₂ (t j)))⁻¹)).symm)
      rw [par_eq h, functionMatrix_op_party h]
      refine congrArg c.g.K.S.par (funext₂ fun j x => congrArg _ ?_)
      change variableMap₂ (c.π j (c.eF j ((c.eF j).symm (c.eF j x.1.1.1 * (PeriodBoundGradedLattices.unitOrOne₂ (t j))⁻¹)))) _ = _
      rw [Equiv.apply_symm_apply, map_mul, map_inv]; rfl
    · rw [untwist_eq_copy_copy h, (s.bar Λ x).1.const]
      have D := gradingProjectionStatement_holds s.π.w.D
      exact ((congrArg _ (D.cp _ _ 1 _).symm).trans (D.cp _ _ 1 _).symm).trans (congrArg _ (copy_cover_point h))
    · rw [a.2]; exact (Ca.mv_fz _ j _ a.1).symm
theorem _root_.TranscendenceDegreeOne.E.hull_points_on_cover_holds : TieToChainAuxiliaryLemma := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s => kf s

variable {s} (χ : s.Cut)
theorem shift_congr_of_degreeOf_eq_zero {a a' : Ax → ℕ} {F : PolynomialsIn c.V} (h : ∀ u, a u = a' u ∨ F.degreeOf (Sum.inr u) = 0) : auxiliaryTransform a F = auxiliaryTransform a' F :=
  MvPolynomial.hom_congr_vars (f₁ := (MvPolynomial.aeval _).toRingHom) (f₂ := (MvPolynomial.aeval _).toRingHom) (RingHom.ext_int _ _) (fun u m _ => by
    rcases u with u | u
    · simp
    · rcases h u with z | z
      · simp [z]
      · exact absurd z (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.1 m)) rfl
def maskedExponent (j : ℕ) (a : Ax → ℕ) (u : Ax) : ℕ := if χ.Λ'.w j u = χ.Λ.w j u then a u else 0
theorem eq_mean_grading {f : (Ax → ℕ) → ℕ} (i : f.Injective) (Λ : s.π.Loc) (x : Λ.SidesAgreeExceptOrderOne s.e (· = s.i)) : χ.um Λ = (χ.E _).av (s.π.w.S.gr (ι := Λ.I c.F₁)
    (fun j x => f (maskedExponent χ j (x.2.2 ·))) (fun j x => χ.sh 0 j (maskedExponent χ j (x.2.2 ·))) (Λ.bar s.T.u)) := congrArg _ (gr_coarse
  (fun j _ _ z => by simp only [indexMap_injective₂ z]) (fun j _ _ z => congrArg (χ.sh 0 j) (i z)) (fun j _ _ z => by simp only [indexMap_injective₂ z]) (χ.ok.mono fun j a => funext fun x => by
    have : (χ.S j).map (auxiliaryTransform (x.2.2 ·)) = (χ.S j).map (auxiliaryTransform (maskedExponent χ j (x.2.2 ·))) :=
      Matrix.ext fun α m => shift_congr_of_degreeOf_eq_zero fun u => (a.2.1 u).imp (fun z => (if_pos z).symm) fun z => z α m
    simp only [Bse.Cut.sh, PartialDegreeName.add, NameMap₂.ap, this])
  (((piecesStatement_holds _ _ _ s.π.w.S).ex _ _ fun _ => indexMap_injective₂).1 ((s.bar Λ x).1.val _ _ s.T.mem.1.1).2.2.1))
def prE (Λ : s.π.Loc) (h : ∀ j, (c.X j).G → c.AffineMapsAtLevel j) : Eqv (Λ.I c.F₁) (Λ.I c.F₁) := fun j =>
  Equiv.prodCongrLeft fun q => (rtE (h j (Λ.sh j q.1))).prodCongr (.refl _)
theorem perm_eq_op_permMatrix (Λ : s.π.Loc) (h) : Λ.sheetwiseRightProduct h = s.π.w.S.op fun j => mx _ (prE Λ h j) := rfl
section
variable {Λ Λ' : s.π.Loc} {t : Mat s.π.o.O (Λ'.o.ix.mul Λ'.B) (Λ.o.ix.mul Λ.B)}
variable (t) in
def TT : Mat s.π.o.O (Λ'.I c.F₁) (Λ.I c.F₁) := fun j y x => if y.1.1 = x.1.1 then t j (y.1.2, y.2) (x.1.2, x.2) else 0
theorem admissible_extended_matrix (q : s.π.w.S.AsymptoticMatrixCondition t) : s.π.w.S.AsymptoticMatrixCondition (TT t) :=
  (lw _).quasiIso_of_near _ _ (((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (S := s.π.w.S) (ι := c.F₁.mul (Λ'.o.ix.mul Λ'.B)) (κ := Λ'.I c.F₁) fun _ => (Equiv.prodAssoc _ _ _).symm).mul (qi0 q c.F₁)).mul
    (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := Λ.I c.F₁) (κ := c.F₁.mul (Λ.o.ix.mul Λ.B)) fun _ => Equiv.prodAssoc _ _ _)) (.of_eq (.of_forall fun j => by
      rw [MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]; ext y x; simp [TT, one_apply]))
theorem operator_permute_comm_of_sheet_eq (q : s.π.w.S.AsymptoticMatrixCondition t) (r : ∀ᶠ j in c.UU, ∀ y x, t j y x ≠ 0 → Λ'.sh j y.2.1 = Λ.sh j x.2.1) (h y) :
    s.π.w.S.op (TT t) (Λ.sheetwiseRightProduct h y) = Λ'.sheetwiseRightProduct h (s.π.w.S.op (TT t) y) := by
  rw [perm_eq_op_permMatrix, perm_eq_op_permMatrix]
  refine op_sq (admissible_extended_matrix q) (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (prE Λ h)) (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (prE Λ' h)) (admissible_extended_matrix q) (.of_eq (r.mono fun j r => ?_)) y
  rw [MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]; ext y x
  change (if y.1.1 = rtE (h j (Λ.sh j x.2.1)) x.1.1 then t j (y.1.2, y.2) (x.1.2, x.2) else 0) =
    if (rtE (h j (Λ'.sh j y.2.1))).symm y.1.1 = x.1.1 then t j (y.1.2, y.2) (x.1.2, x.2) else 0
  by_cases z : t j (y.1.2, y.2) (x.1.2, x.2) = 0
  · rw [z, ite_self, ite_self]
  · exact if_congr (by rw [Equiv.symm_apply_eq, r _ _ z]) rfl rfl
theorem gr_T (q : s.π.w.S.AsymptoticMatrixCondition t) {f : (Ax → ℕ) → ℕ} (i : f.Injective) (m : ∀ᶠ j in c.UU, ∀ y x, t j y x ≠ 0 → maskedExponent χ j (y.2.2 ·) = maskedExponent χ j (x.2.2 ·)) (y) :
    s.π.w.S.gr (ι := Λ'.I c.F₁) (fun j x => f (maskedExponent χ j (x.2.2 ·))) (fun j x => χ.sh 0 j (maskedExponent χ j (x.2.2 ·))) (s.π.w.S.op (TT t) y) =
      s.π.w.S.op (TT t) (s.π.w.S.gr (ι := Λ.I c.F₁) (fun j x => f (maskedExponent χ j (x.2.2 ·))) (fun j x => χ.sh 0 j (maskedExponent χ j (x.2.2 ·))) y) := by
  refine (lw _).gr_op _ _ _ _ _ _ ?_ ?_ (admissible_extended_matrix q) (m.mono fun j m => ?_) y
  iterate 2 exact fun j _ _ z => congrArg (χ.sh 0 j) (i z)
  have m : ∀ y x, TT t j y x ≠ 0 → maskedExponent χ j (y.2.2 ·) = maskedExponent χ j (x.2.2 ·) := fun y x z => m (y.1.2, y.2) (x.1.2, x.2) fun n => z (by rw [TT, n, ite_self])
  refine ⟨fun y x => ⟨fun z => by_contra fun n => z.ne (congrArg f (m y x n)), ?_⟩, fun y x n => congrArg (χ.sh 0 j) (m y x n)⟩
  split_ifs with z
  exacts [rfl, by_contra fun n => z (congrArg f (m y x n))]
end
theorem chg (N : χ.Nea χ.Λ') : χ.Nea χ.Λ := by
  obtain ⟨x, o, a, -, su⟩ := χ.ex
  have x' : χ.Λ'.SidesAgreeExceptOrderOne s.e (· = s.i) := by rw [Loc.SidesAgreeExceptOrderOne, o, a]; exact x
  obtain ⟨t, q, r, h⟩ := (s.bar _ x).1.chg χ.Λ' o a fun j => (su j).2.range_eq.trans (su j).1.range_eq.symm
  have h : χ.Λ'.bar s.T.u = s.π.w.S.op (TT t) (χ.Λ.bar s.T.u) := h _ _ s.T.mem.1.1
  obtain ⟨f, i⟩ := exists_injective_nat (Ax → ℕ)
  have u : χ.um χ.Λ' = s.π.w.S.op (TT t) (χ.um χ.Λ) := by
    rw [eq_mean_grading χ i _ x, eq_mean_grading χ i _ x', h, gr_T χ q i (r.mono fun j r y x z => funext fun u => if_ctx_congr .rfl ((r _ _ z).2 u) fun _ => rfl)]
    exact (op_mean_eq_mean_op (admissible_extended_matrix q) (fun q : ℕ × ℕ => χ.ξ.sw q.1 q.2) _ _ _).symm
  have I := ((lw _).op_iso _ (admissible_extended_matrix q)).1
  refine ⟨by rw [← I.dist_eq, ← h, ← u]; exact N.1, fun a => ?_⟩
  rw [← I.dist_eq, operator_permute_comm_of_sheet_eq q (r.mono fun _ r y x z => (r y x z).1), ← u]
  exact N.2 a
theorem _root_.TranscendenceDegreeOne.E.change_of_centres : ChangeOfCentresStatement := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ χ => chg χ

end TranscendenceDegreeOne.E.FK
