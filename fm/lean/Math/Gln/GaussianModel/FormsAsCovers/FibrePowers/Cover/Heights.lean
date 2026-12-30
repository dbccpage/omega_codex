import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Defs
import Gln.GaussianModel.AllRanks.Heights.Embeddings
import Gln.GaussianModel.AllRanks.Variety.DensePoints
import Gln.GaussianModel.AllRanks.Volume.FiniteOperatorSets
import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.InfiniteProducts

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Integers (constants)
open Grand.Far (Const)
variable {L M : Lin} [World L] [Arith L] [World M] {ι : Type} [Finite ι] {s δ T : ℝ}

namespace Cover
variable (M)

theorem exists_modelUltralimit : ∃ (N : Lin) (_ : World N), Nonempty (ModelUltralimit (hyperfilter ℕ) (fun _ => M) (fun _ => 1) N) :=
  HasLimits.out _ _ _ Nat.hyperfilter_le_atTop fun _ => one_pos

def ConstantUltralimit : Lin := (exists_modelUltralimit M).choose
instance : World (ConstantUltralimit M) := (exists_modelUltralimit M).choose_spec.choose
def constantModelUltralimit : ModelUltralimit (hyperfilter ℕ) (fun _ => M) (fun _ => 1) (ConstantUltralimit M) := (exists_modelUltralimit M).choose_spec.choose_spec.some

def stay : Ext M (ConstantUltralimit M) := (constantModelUltralimit M).exists_ext.choose
theorem keeps_stay : (stay M).Keeps := (constantModelUltralimit M).exists_ext.choose_spec.1

variable {M}

theorem to_stay (X : M.Sub ι) : (constantModelUltralimit M).To (fun _ => X) (stay M X) := (constantModelUltralimit M).exists_ext.choose_spec.2.2 X
@[simp] theorem toUProd_stay (X : M.Sub ι) : (constantModelUltralimit M).toUProd (stay M X) = udiag _ M X := by simpa using (constantModelUltralimit M).to_iff.1 (to_stay X)

end Cover

namespace CoverField
open Cover
variable (F : CoverField L)

@[simps] def height : Height F.consts ⊤ := ⟨L, F.incl.toPartialFieldEmb ⊤, le_top, F.consts_iff.1⟩

theorem tiltHt_flow (X : F.lin.Sub ι) (t) (z : 0 ≤ T) : tiltHt (Real.exp t * T) (F.incl (F.flow t X)) = Real.exp t * tiltHt T (F.incl X) := by
  rw [incl_flow, tiltHt_frob (F.closure_incl X) z]

theorem scales : F.scaling.Scales F.height := fun A t T p z => by
  have := F.tiltHt_flow A t.log z
  rwa [Real.exp_log p] at this

theorem hasSize_flow {X : F.lin.Sub ι} (h : HasSize (F.incl X) s δ) (t) : HasSize (F.incl (F.flow t X)) (Real.exp t * s) δ :=
  (hasSize_of_scale t.exp_pos fun _ => F.tiltHt_flow X t).2 h

theorem eventually_small (X : F.lin.Sub ι) (p : 0 < δ) : ∀ᶠ t in atBot, HasSize (F.incl (F.flow t X)) δ δ := by
  obtain ⟨s, h⟩ := exists_hasSize (F.incl X) p
  filter_upwards [(Real.tendsto_exp_atBot.mul_const s).eventually_le_const (u := δ) (by simpa)] with t l
  obtain ⟨B, b, x, y⟩ := F.hasSize_flow h t
  exact ⟨B, b, x.trans l, y⟩

theorem exists_neutral (φ : Ext L M) {ξ : ℕ → ℝ} (t : Tendsto ξ (hyperfilter ℕ) atBot) : ∃ a : SitedFieldEmbedding F.lin (ConstantUltralimit M),
    ∀ ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι), (constantModelUltralimit M).To (fun i => φ (F.incl (F.flow (ξ i) X))) (a X) ∧ Neutral (a X) := by
  have small {ι : Type} [Finite ι] (X : F.lin.Sub ι) {δ} (p : 0 < δ) :
      ∀ᶠ i in hyperfilter ℕ, ∃ B, Bdl B ∧ dist B (φ (F.incl (F.flow (ξ i) X))) ≤ δ ∧ ht B / 1 ≤ δ :=
    (t.eventually (F.eventually_small X p)).mono fun i ⟨B, b, x, y⟩ => ⟨φ B, φ.bdl_iff.2 b, by rwa [Emb.dist_eq], by rwa [φ.ht_eq b, div_one]⟩
  obtain ⟨a, e⟩ := (constantModelUltralimit M).toUProd.exists_lift (.ulim _ fun i => φ.toFieldEmbedding.comp (F.incl.comp (F.flow (ξ i)))) fun _ _ X =>
    (constantModelUltralimit M).range_toUProd.2 fun δ p => ⟨δ, small X p⟩
  refine ⟨a, fun _ _ X => ?_⟩
  have h : (constantModelUltralimit M).To (fun i => φ (F.incl (F.flow (ξ i) X))) (a X) := (constantModelUltralimit M).to_iff.2 (e X)
  exact ⟨h, neutral_iff_le.2 (((constantModelUltralimit M).ht_le_iff h).2 fun δ p => by simpa only [zero_add] using small X p)⟩

def frozen : SitedFieldEmbedding F.lin (ConstantUltralimit L) := (F.exists_neutral (.id L) tendsto_past).choose

theorem to_frozen (X : F.lin.Sub ι) : (constantModelUltralimit L).To (fun i => F.incl (F.flow (-i) X)) (F.frozen X) := ((F.exists_neutral (.id L) tendsto_past).choose_spec X).1
theorem neutral_frozen (X : F.lin.Sub ι) : Neutral (F.frozen X) := ((F.exists_neutral (.id L) tendsto_past).choose_spec X).2

theorem isFree_frozen : F.IsFree ((stay L).toFieldEmbedding.comp F.incl) F.frozen :=
  .of_tendsto (tendsto_past.mono_right atBot_le_cocompact) fun _ _ X Y => by
    simp only [← incl_flow]; exact ((to_stay (F.incl X)).inf (F.to_frozen Y)).tendsto_rk

def sight : SitedFieldEmbedding F.Sq (ConstantUltralimit L) := F.isFree_frozen.lift

@[simp] theorem sight_leg₁ (X : F.lin.Sub ι) : F.sight (F.leg₁ X) = stay L (F.incl X) := IsFree.lift_leg₁ ..
@[simp] theorem sight_leg₂ (X : F.lin.Sub ι) : F.sight (F.leg₂ X) = F.frozen X := IsFree.lift_leg₂ ..

theorem to_sight {A : F.Sq.Sub ι} {X : ℕ → F.lin.Sub ι} [HasLim X] (e : ulim (hyperfilter ℕ) X = F.slices A) :
    (constantModelUltralimit L).To (fun i => F.incl (X i)) (F.sight A) := by
  refine (constantModelUltralimit L).to_iff.2 ((ext_legs ((constantModelUltralimit L).toUProd.comp F.sight) ((F.incl.upow _).comp F.slices) (by simp) (fun _ _ Y => ?_) A).trans (by simp [← e]))
  have := HasLim.fEmb (X := fun _ : ℕ => Y) fun i => F.flow (-i)
  simpa [past] using (constantModelUltralimit L).to_iff.1 (F.to_frozen Y)

theorem slices_flows (t) (A : F.Sq.Sub ι) : F.slices (F.flows t t A) = (F.flow t).upow _ (F.slices A) :=
  ext_legs (F.slices.comp (F.flows t t)) (((F.flow t).upow _).comp F.slices) (by simp) (fun _ _ Y => by
    have := HasLim.fEmb (X := fun _ : ℕ => Y) fun i => F.flow (-i)
    simp [past, add_comm]) A

theorem tiltHt_sight_flows (A : F.Sq.Sub ι) (t) (z : 0 ≤ T) :
    tiltHt (Real.exp t * T) (F.sight (F.flows t t A)) = Real.exp t * tiltHt T (F.sight A) := by
  obtain ⟨X, _, e⟩ := exists_ultralimit_eq (F.slices A)
  have h := F.to_sight (A := F.flows t t A) (X := fun i => F.flow t (X i)) (by simp [slices_flows, ← e])
  refine tendsto_nhds_unique (ModelUltralimit.tendsto_tiltHt h (by positivity)) (((ModelUltralimit.tendsto_tiltHt (F.to_sight e) z).const_mul _).congr fun i => ?_)
  simp only [mul_one, div_one, F.tiltHt_flow _ t z]

theorem neutral_sight_const (C : (Const L).Sub ι) : Neutral (F.sight (F.sqConst C)) := by
  rw [← leg₂_const, sight_leg₂]; exact F.neutral_frozen _

def height₁ : Height F.sqConsts ⊤ := ⟨ConstantUltralimit L, F.sight.toPartialFieldEmb ⊤, le_top, by rintro _ _ _ ⟨C, -, rfl⟩; exact F.neutral_sight_const C⟩

def height₂ : Height F.sqConsts ⊤ := ⟨ConstantUltralimit L, (F.sight.comp F.swap).toPartialFieldEmb ⊤, le_top, by
  rintro _ _ _ ⟨C, -, rfl⟩
  show Neutral (F.sight (F.swap (F.sqConst C)))
  rw [swap_const]; exact F.neutral_sight_const C⟩

open scoped Classical in
def sqSizes : Count.Sizes F.sqConsts := {F.height₁, F.height₂}

theorem forall_sqSizes {p : Height F.sqConsts ⊤ → Prop} : (∀ h ∈ F.sqSizes, p h) ↔ p F.height₁ ∧ p F.height₂ := by simp [sqSizes]

theorem scales₁ : F.sqScaling.Scales F.height₁ := fun A t T p z => by
  have := F.tiltHt_sight_flows A t.log z
  rwa [Real.exp_log p] at this

theorem scales₂ : F.sqScaling.Scales F.height₂ := fun A t T p z => by
  have := F.tiltHt_sight_flows (F.swap A) t.log z
  rwa [Real.exp_log p, ← swap_flows] at this

theorem sqScales : ∀ h ∈ F.sqSizes, F.sqScaling.Scales h := F.forall_sqSizes.2 ⟨F.scales₁, F.scales₂⟩

end CoverField
end FormsAsCovers.Powers
