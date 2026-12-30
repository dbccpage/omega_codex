import Gln.GaussianModel.AllRanks.CuspForms.DeterminantCentre
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.TranslateAverages

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {S T : Finset (Place E)} {α : Place E → Fin n → ℂ} {f f' : GA n E → ℂ}

theorem isCuspForm_iff : IsCuspForm f ↔ f ≠ 0 ∧ IsCusp f :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.left, (isCuspidal_iff h.2 h.left).1 h.cuspidal⟩,
    fun ⟨a, c⟩ => ⟨a, c.1, c.2, c.left, (isCuspidal_iff c.1 c.left).2 c.cuspidal⟩⟩

namespace IsCusp
theorem zero : IsCusp (0 : GA n E → ℂ) := ⟨continuous_const, ⟨0, by simp⟩, fun _ _ => rfl, by simp⟩

theorem add (c : IsCusp f) (d : IsCusp f') : IsCusp fun g => f g + f' g := by
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro c.bounded d.bounded
  refine ⟨c.1.add d.1, ⟨A + B, fun g => norm_add_le_of_le (a g) (b g)⟩, by simp [c.left, d.left], fun k p q g => ?_⟩
  rw [integral_add (Bounded.integrable_box (c.1.comp' (continuous_unipotent.mul_const g)))
    (Bounded.integrable_box (d.1.comp' (continuous_unipotent.mul_const g))), c.cuspidal k p q, d.cuspidal k p q, add_zero]

theorem const_mul (c : IsCusp f) (z : ℂ) : IsCusp fun g => z * f g := by
  obtain ⟨A, a⟩ := c.bounded
  exact ⟨c.1.const_mul z, ⟨‖z‖ * A, fun g => norm_mul_le_of_le le_rfl (a g)⟩, by simp [c.left],
    fun k p q g => by rw [integral_const_mul, c.cuspidal k p q, mul_zero]⟩

theorem translate (c : IsCusp f) (h : GA n E) : IsCusp fun g => f (g * h) :=
  ⟨c.1.comp' (continuous_mul_const h), c.bounded.imp fun _ b _ => b _, by simp [mul_assoc, c.left],
    fun k p q g => by simpa only [mul_assoc] using c.cuspidal k p q (g * h)⟩

theorem integrable (c : IsCusp f) {X : Type} [MeasurableSpace X] {μ : Measure X} {k : X → ℂ} (i : Integrable k μ) {h : X → GA n E}
    (m : Measurable h) : Integrable (fun x => k x * f (h x)) μ :=
  c.bounded.elim fun _ b => i.mul_bdd (c.1.measurable.comp m).aestronglyMeasurable (.of_forall fun _ => b _)

theorem integral (c : IsCusp f) {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {k : X → ℂ} (i : Integrable k μ) {h : X → GA n E}
    (m : Measurable h) : IsCusp fun g => ∫ x, k x * f (g * h x) ∂μ := by
  obtain ⟨A, a⟩ := c.bounded
  have b (g) : ∀ᵐ x ∂μ, ‖k x * f (g * h x)‖ ≤ ‖k x‖ * A := .of_forall fun _ => norm_mul_le_of_le le_rfl (a _)
  refine ⟨continuous_of_dominated (fun g => (c.integrable i (m.const_mul g)).1) b (i.norm.mul_const A)
    (.of_forall fun _ => (c.1.comp' (continuous_mul_const _)).const_mul _), ⟨_, fun g => norm_integral_le_of_norm_le (i.norm.mul_const A) (b g)⟩,
    by simp [mul_assoc, c.left], fun j p q g => ?_⟩
  simp only [mul_assoc]
  rw [integral_integral_swap (f := fun y x => k x * f (unipotent j y * (g * h x)))
    (c.integrable (i.comp_snd _) ((continuous_unipotent.measurable.comp measurable_fst).mul ((m.comp measurable_snd).const_mul g)))]
  simp only [integral_const_mul, c.cuspidal j p q, mul_zero, integral_zero]
end IsCusp

namespace IsForm
theorem zero : IsForm S α 0 := ⟨.zero, fun _ _ => ⟨fun _ _ _ => rfl, by simp⟩⟩
theorem mono (c : IsForm S α f) (l : S ⊆ T) : IsForm T α f := ⟨c.1, fun p o => c.satake p fun m => o (l m)⟩

theorem hecke (c : IsForm S α f) {p} (o : p ∉ S) (j g) : heckeOp p j f g = RamanujanBound.heckeValue p.asIdeal.absNorm (α p) j * f g :=
  congrFun ((hasSatake_iff.1 (c.satake p o)).2 j) g

theorem of_hecke (c : IsCusp f) (u : ∀ p ∉ S, IsUnramified p f)
    (h : ∀ p ∉ S, ∀ j g, heckeOp p j f g = RamanujanBound.heckeValue p.asIdeal.absNorm (α p) j * f g) : IsForm S α f :=
  ⟨c, fun p o => hasSatake_iff.2 ⟨u p o, fun j => funext (h p o j)⟩⟩

theorem add (c : IsForm S α f) (d : IsForm S α f') : IsForm S α fun g => f g + f' g :=
  of_hecke (c.1.add d.1) (fun p o k m g => congr($((c.satake p o).1 k m g) + $((d.satake p o).1 k m g))) fun p o j g => by
    rw [mul_add, ← c.hecke o, ← d.hecke o]; exact Finset.sum_add_distrib

theorem const_mul (c : IsForm S α f) (z : ℂ) : IsForm S α fun g => z * f g :=
  of_hecke (c.1.const_mul z) (fun p o k m g => congr(z * $((c.satake p o).1 k m g))) fun p o j g => by
    rw [mul_left_comm, ← c.hecke o]; exact (Finset.mul_sum ..).symm

theorem translate (c : IsForm S α f) {h : GA n E} (m : h ∈ unitsOff n S) : IsForm S α fun g => f (g * h) := by
  refine ⟨c.1.translate h, fun p o => ?_⟩
  have s := c.satake p o
  replace m := mem_unitsOff.1 m p o
  refine ⟨fun k l g => ?_, fun ϖ e j a b g => (Bounded.cosetOp_translate s.1 _ m g).trans (s.hecke ϖ e j a b _)⟩
  beta_reduce
  rw [← s.1 _ (mul_mem (mul_mem (inv_mem m) l) m) (g * h), mul_assoc g h, mul_matrixAt h]
  simp [mul_assoc]

theorem integral (c : IsForm S α f) {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {k : X → ℂ} (i : Integrable k μ) {h : X → GA n E}
    (m : Measurable h) (o : ∀ᵐ x ∂μ, k x ≠ 0 → h x ∈ unitsOff n S) : IsForm S α fun g => ∫ x, k x * f (g * h x) ∂μ := by
  have : ∀ᵐ x ∂μ, IsForm S α fun g => k x * f (g * h x) := o.mono fun x o => by
    by_cases z : k x = 0
    · simpa only [z, zero_mul] using! zero
    · exact (c.translate (o z)).const_mul _
  refine of_hecke (c.1.integral i m) (fun p o l u g => integral_congr_ae (this.mono fun x d => (d.satake p o).1 l u g)) fun p o j g => ?_
  rw [← integral_const_mul]
  exact (integral_finsetSum _ fun _ _ => c.1.integrable i (m.const_mul _)).symm.trans (integral_congr_ae (this.mono fun x d => d.hecke o j g))
end IsForm

open scoped BoundedContinuousFunction

variable (S α) in
def forms : Submodule ℂ (GA n E →ᵇ ℂ) where
  carrier := {f | IsForm S α f}
  zero_mem' := IsForm.zero
  add_mem' := IsForm.add
  smul_mem' z _ c := IsForm.const_mul c z

theorem mem_forms {f : GA n E →ᵇ ℂ} : f ∈ forms S α ↔ IsForm S α f := .rfl

theorem IsCusp.exists_bounded (c : IsCusp f) : ∃ F : GA n E →ᵇ ℂ, F = f := c.bounded.elim fun _ b => ⟨.ofNormedAddCommGroup f c.1 _ b, rfl⟩

theorem isClosed_cusps : IsClosed {f : GA n E →ᵇ ℂ | IsCusp f} := by
  obtain ⟨M, c, e⟩ := Spectrum.exists_cusps n E
  convert c
  exact Set.ext fun f => ⟨fun c => (e f).2 ⟨c.left, c.cuspidal⟩, fun m => ⟨f.continuous, ⟨_, f.norm_coe_le_norm⟩, ((e f).1 m).1, ((e f).1 m).2⟩⟩

theorem isClosed_forms : IsClosed (forms S α : Set (GA n E →ᵇ ℂ)) := by
  rw [show (forms S α : Set (GA n E →ᵇ ℂ)) = {f : GA n E →ᵇ ℂ | IsCusp f} ∩ {f : GA n E →ᵇ ℂ | ∀ p ∉ S, HasSatake p f (α p)} from
    Set.ext fun _ => ⟨fun c => ⟨c.1, c.2⟩, fun c => ⟨c.1, c.2⟩⟩]
  simp only [Spectrum.satake_iff, Spectrum.isUnramified_iff, Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_cusps.inter (isClosed_iInter fun p => isClosed_iInter fun _ => .inter (isClosed_iInter fun _ => isClosed_iInter fun _ => ?_)
    (isClosed_iInter fun _ => ?_))
  exacts [isClosed_eq (ContinuousLinearMap.continuous _) continuous_id, isClosed_eq (ContinuousLinearMap.continuous _) (continuous_const_smul _)]

end Grand.Cusp
