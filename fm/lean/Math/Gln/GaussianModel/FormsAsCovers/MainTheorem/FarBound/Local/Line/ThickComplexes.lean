import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.ExtensionToComplexes
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SpecialFibreAngles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.ConeSlicing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.ComplexSlices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.ThickComplexes
import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.StandardCondition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.ClosureProperties

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset GenericFibreTheory.Rational FormsAsCovers.Language Transport Grand.GradedComplexes ZeroObject Filter Topology
open RamanujanBound.Descent (ext_cone)
open FormsAsCovers.Shear (tw twAdd twZero sec)
open Transport.Frame (IsSharp Lens irreg Below)
open FormsAsCovers.Rate.Fast (IsSemi)
open Tests.Mods (Avoids avoidsClass nilClass kills_iso kills_ext)
open Language.Thick (coh)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {μ : 𝔸.Mod R → ℝ} {X Y : 𝔸.Mod R} {a b g h k : G} {σ : Stability (𝔸.Mod R)} {U : Set B} {y z : Form 𝒜} {c ε δ θ : ℝ}

theorem act_of_kills (k : Kills y (𝟙 X.obj)) (j a b) : (coh j X).act a b y.x = 0 := by
  obtain rfl | n := eq_or_ne (a + y.g) b
  · rw [← RamanujanBound.rank_eq_zero_iff, ← Robustness.Ranks.hrank_sec X y.cen, show (sec y.cen y.g X).hom = 0 from (Category.id_comp _).symm.trans k]; simp
  · exact (coh j X).act_of_ne y.mem (add_comm a _ ▸ n)

variable [Module ℝ G] {A : Rich 𝔸}

variable (A U) in
def narrow : Filter (G × B) := ⨅ δ ∈ Set.Ioi (0 : ℝ), 𝓟 {p | Dom A (δ • 𝔸.h) p.1 ∧ p.2 ∈ U ∧ p.2 ∈ 𝒜 p.1}

theorem basis_narrow : (narrow U A).HasBasis (0 < ·) fun δ : ℝ => {p | Dom A (δ • 𝔸.h) p.1 ∧ p.2 ∈ U ∧ p.2 ∈ 𝒜 p.1} :=
  hasBasis_biInf_principal (S := Set.Ioi 0) (fun a p b q => ⟨min a b, Set.mem_Ioi.2 (lt_min p q), fun _ m => ⟨m.1.of_le A.mem (min_le_left ..), m.2⟩,
    fun _ m => ⟨m.1.of_le A.mem (min_le_right ..), m.2⟩⟩) Set.nonempty_Ioi

theorem eventually_dom (am : IsAmple A h) (p : 0 < δ) : ∀ᶠ p in narrow U A, Dom A (δ • h) p.1 :=
  let ⟨_, q, m⟩ := am.smul p; basis_narrow.eventually_iff.2 ⟨_, q, fun _ d => d.1.mono m⟩

variable (A U) in
def NarrowSectionsNearlyInvertibleOn (X : 𝔸.Mod R) : Prop := Tendsto (fun p : G × B => loss 𝔸.h p.1 p.2 X) (narrow U A) (𝓝 0)

namespace NarrowSectionsNearlyInvertibleOn

theorem of_le (am : IsAmple A h) (l : ∀ ε > 0, ∀ᶠ p in narrow U A, loss h p.1 p.2 X ≤ ε) : NarrowSectionsNearlyInvertibleOn U A X :=
  let ⟨K, d⟩ := (am.eventually 𝔸.h).exists
  squeeze_zero (fun _ => loss_nonneg ..) (fun _ => loss_le am.nef d ..) <| mul_zero (cost r K) ▸ Tendsto.const_mul _
    (Metric.nhds_basis_closedBall.tendsto_right_iff.2 (by simpa [abs_of_nonneg, loss_nonneg] using l))

theorem of_tendsto (am : IsAmple A h) (mul : ∀ s ∈ U, ∀ t ∈ U, s * t ∈ U) (ex : ∀ g ∈ A.nef, ∃ t ∈ U, t ∈ 𝒜 g)
    (t : Tendsto (fun θ : ℝ => thin U h (θ • h) X) (𝓝[>] 0) (𝓝 0)) : NarrowSectionsNearlyInvertibleOn U A X := of_le am fun ε p => by
  obtain ⟨θ, l, m⟩ := (((t.const_mul (1 + cost r 2)).eventually_le_const (u := ε) (by simpa)).and (Ioc_mem_nhdsGT one_pos)).exists
  filter_upwards [eventually_dom am m.1, basis_narrow.mem_of_mem one_pos] with s d k
  obtain ⟨t, u, v⟩ := ex _ d.2
  exact (loss_le_thin k.2.1 k.2.2).trans ((thin_mono am.nef ((((Dom.refl d.nef).sub d).congr (a := (2 * θ) • h) (e' := rfl)).of_le am.nef (by linarith [m.2])) v
    (fun s w => ⟨mul t u s w, mul s w t u⟩) (add_sub_cancel ..) X).trans l)

variable (t : NarrowSectionsNearlyInvertibleOn U A X)
include t

theorem tendsto (h : G) : Tendsto (fun p : G × B => loss h p.1 p.2 X) (narrow U A) (𝓝 0) :=
  let ⟨K, d⟩ := ((IsAmple.polar (A := A)).eventually h).exists
  squeeze_zero (fun _ => loss_nonneg ..) (fun _ => loss_le A.mem d ..) (mul_zero (cost r K) ▸ t.const_mul _)

theorem eventually (am : IsAmple A h) (c) (p : 0 < ε) : ∀ᶠ p in narrow U A, ∀ ⦃w Y⦄, Below A h c w Y X → w * loss h p.1 p.2 Y ≤ ε := by
  obtain ⟨δ, l, m⟩ := (Eventually.and (nhdsWithin_le_nhds (((by fun_prop : Continuous fun δ => c * (0 + δ * size h X)).tendsto' 0 0 (by simp)).eventually_lt_const p))
    (Ioc_mem_nhdsGT one_pos)).exists
  filter_upwards [eventually_dom am m.1, (((t.tendsto h).add_const _).const_mul c).eventually_le_const l] with s d l w Y b using (b.loss _ m.1.le m.2 d).trans l

theorem tendsto_thin (h g : G) : Tendsto (fun θ : ℝ => thin U h (θ • g) X) (𝓝[>] 0) (𝓝 0) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => by
  obtain ⟨δ, z, l⟩ := basis_narrow.eventually_iff.1 ((t.tendsto h).eventually_le_const p)
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (((IsAmple.polar (A := A)).smul z).eventually g), self_mem_nhdsWithin] with θ d (q : 0 < θ)
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (thin_nonneg ..)]
  exact thin_le_of p.le fun s u m => @l (θ • g, s) ⟨by simpa [q.ne'] using d.smul q.le, u, m⟩

end NarrowSectionsNearlyInvertibleOn

end FormsAsCovers.Summit.Far.Line
