import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Cells.Energy
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Cells.ProfileDecomposition

noncomputable section
namespace FiniteCoverTheory.Converse
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' X Y : Flow}

theorem Sheets.cuts {Γ : Type} [Group Γ] [Fintype Γ] (P : Sheets Y X Γ) (c : GaussianFoundations.Curve L Z) (r : Onto Z Y) {K : ℝ} (n : 0 ≤ K)
    (h : c.κTotal {u | |Z.pos u| ≤ 1 / 2 ∧ P.σ (r u) ≠ 1} ≤ .ofReal K) :
    P.Cuts (fun ψ => c.energy (ψ ∘ r)) (fun ψ => c.energy (ψ ∘ P.g.comp r)) K := fun U b o small le => by
  obtain ⟨x, s⟩ : ∃ x, U ⊆ Metric.closedBall x (1 / 8) := U.eq_empty_or_nonempty.elim (fun e => ⟨1, by simp [e]⟩) (·.imp fun x m y k => small y k x m)
  have op := LieCells.isOpenProfile_of_subset o s
  refine le_trans (le_of_eq ?_) ((Cut.sum_part_le c (σ := P.σ.comp r.hom.1) (ψ := constIndicatorProfile 1 U ∘ P.g.comp r) (a := X.pos x)
    (P.locallyConstant.comp_continuous r.hom.continuous) n h (fun _ => LieCells.slab_one_le_one ..) fun z k =>
      (P.g.comp r).pos_hom z ▸ (X.abs_pos_sub_le ..).trans (s (mem_of_indicator_ne_zero (f := fun _ => (1 : ℝ)) k))).trans (add_le_add le_rfl ?_))
  · exact Finset.sum_congr rfl fun γ _ => congrArg _ (indicator_indicator (P.σ.comp r.hom.1 ⁻¹' {γ}) (P.g.comp r ⁻¹' U) fun _ => (1 : ℝ)).symm
  have : Rules.comass (constIndicatorProfile 1 U) ≤ exp b * volume.real U := by
    rw [← LieCells.mass_slab_one_eq_volume o.measurableSet, Rules.mass, ← integral_const_mul]
    exact integral_mono (op.profile.integrable_mul X.continuous_exp) (op.profile.integrable.const_mul _) fun z => by
      by_cases m : z ∈ U <;> simp [constIndicatorProfile, m, Flow.exp, le]
  grw [Onto.comass_comp _ op.lsc.measurable, this, ← mul_assoc, ENNReal.ofReal_mul (by positivity), measureReal_def, ENNReal.ofReal_toReal_le]

namespace Scene
variable (S : Scene L Z)

theorem exists_compositum [Linear Z'] (q : Onto Z Z') : ∀ᶠ j : ℕ in atTop, ∀ H, Tame j H →
    ∃ (Y : Flow) (r : Onto Z Y), S.IsCompositum q j H r ∧ ∀ k : ℝ, j ≤ k → HasRound (fun ψ => S.c.energy (ψ ∘ r)) k := by
  obtain ⟨X, l, f, A, lip⟩ := Sheets.exists_linear q
  obtain ⟨C, cross⟩ := S.crossings
  have nd := S.noDiffusion (.ofHom f)
  filter_upwards [eventually_cast_ge A, (eventually_forall_ge_atTop.2 ((Sheets.cells nd ⌈C⌉₊).and (Sheets.round nd ⌈C⌉₊))).natCast_atTop,
    (eventually_cofinite.1 (S.T.eventually_good (.comp ⟨Submonoid.subtype _, continuous_subtype_val⟩ (l.π.comp f.1)))).eventually_all.2
      fun p _ => eventually_ge_atTop p.1] with j big cells good H tame
  have ⟨E, _, gal, e, _, unram⟩ := tame
  have : H.Normal := e ▸ (InfiniteGalois.normal_iff_isGalois _).2 gal
  have o : IsOpen (H : Set GalQ) := e ▸ E.fixingSubgroup_isOpen
  have := H.quotient_finite_of_isOpen o; have := Fintype.ofFinite (GalQ ⧸ H); have := QuotientGroup.discreteTopology o
  obtain ⟨Y, r, P, eg, eσ⟩ := Sheets.exists_of_hom f ((QuotientGroup.mk' H).comp S.T.galois.1)
    ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp S.T.galois.continuous))
  have mem (u) : P.σ (r u) = 1 ↔ S.T.galois u ∈ H := eσ u ▸ QuotientGroup.eq_one_iff _
  have cut {k : ℝ} (le : j ≤ k) : P.Cuts (fun ψ => S.c.energy (ψ ∘ Onto.ofHom r)) (fun ψ => S.c.energy (ψ ∘ Onto.ofHom f)) (⌈C⌉₊ * k) := by
    rw [← show ⇑(P.g.comp (.ofHom r)).hom = (Onto.ofHom f).hom from funext eg]
    refine P.cuts S.c _ (by grw [← le]; positivity) ?_
    grw [← le, ← Nat.le_ceil]; simpa only [Onto.ofHom_apply, ne_eq, mem] using cross j H tame
  refine ⟨Y, .ofHom r, ⟨P.lie (Linear.lie X), r.map_real, fun {u} d => ⟨?_, (mem u).1 ((P.eq_of_lt d).trans (map_one _))⟩, fun {p} lt u m => ?_,
    fun m le => (cells _ le).1 (cut le) ⟨m.1, m.2.trans le⟩⟩, fun k le => (cells k le).2 (cut le)⟩
  · grw [lip, big, ← P.dist_le]; simp [eg]
  · have : (l.π (f u)).1 = 1 := not_not.1 (mt (good p) lt.not_ge) u m
    rw [Onto.ofHom_apply, ← dist_eq_zero, P.dist_of_eq (by rw [map_one, mem]; exact unram p (mod_cast lt) (S.T.galois_inertia p u m)), eg, l.dist_eq, this]
    simp [S.T.pos_inertia p u m]

instance : S.HasCells := ⟨fun q => (S.exists_compositum q).mono fun _ h H t => (h H t).imp fun _ => .imp fun _ => And.left⟩

end Scene
end FiniteCoverTheory.Converse
