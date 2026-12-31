import Gln.GaussianModel.AllRanks.Units.FarHeights
import Gln.GaussianModel.AllRanks.Heights.FarHeight.Flow
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Main
import Gln.GaussianModel.AllRanks.Growth.Defs
import Gln.GaussianModel.AllRanks.Volume.Units
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.UnitPowerSpans
import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.InfiniteProducts

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Grand.Count Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι I : Type} [Finite ι]

open GaussianFoundations.Laurent GaussianFoundations.Laurent.Op in
instance Sht.exact : Exact (Sht.consts (matrices L) n) where
  packings := Sht.packings _ n
  exchanges t _ c g R r fix := by
    have : Exact (Integers.constants L) := ⟨fun ι _ _ => (exists_fresh_packing L ι Set.countable_empty).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩,
      QuaternionForms.Global.exchanges_constants L⟩
    have := Exact.products (Integers.constants L)
    choose X _ e using fun a : Elem (Sht (matrices L) n) => exists_ultralimit_eq (Sht.incl _ n a.X)
    obtain ⟨θ, m, u, o, h⟩ := QuaternionForms.Global.exchanges_constants L _ (Set.subset_univ _) (c.image2 Set.countable_univ fun a i => ⟨X a i⟩) g R r fix
    obtain ⟨x, rfl⟩ := (range_graph_iff (Integers.constants L).incl).1 ((SubField.range_incl _).ge m)
    obtain ⟨y, unit, graph⟩ := exists_unit ((isPacking_graph.2 (isUnit_iff_rank.2 (show ‖x‖ = 1 by simpa using isUnit_iff_rank.1 u))).hom (Sht.const (matrices L) n).toHom)
    refine ⟨y, ⟨_, trivial, graph.symm⟩, unit, Op.lies_iff.2 (graph ▸ (Sht.const _ n).on (Op.lies_iff.1 ((OpHom.lies_iff _).1 o))),
      fun a i => (Sht.incl _ n).isometry.injective ?_⟩
    have eq (j) := h _ (Set.mem_image2_of_mem i (Set.mem_univ j))
    simp only [graph_ofFEmb] at eq
    rw [graph, map_turn, Sht.incl_const, SitedFieldEmbedding.map_perm, ← e, ← ultralimit_perm]
    simp only [← eq]; exact (ultralimit_turn ..).symm

instance : GaussianFoundations.Laurent.Products (Sht (matrices L) n) := Exact.products (Sht.consts _ n)

variable (L n) in
@[ext] structure FarHeightComposite extends Sight n (Sht (matrices L) n) where
  isFar : toSight.IsFar

namespace FarHeightComposite

abbrev second (H : FarHeight (matrices L) n) : FarHeightComposite L n := ⟨_, .second H⟩
abbrev first (μ : Mirror (matrices L) n) (H : FarHeight (matrices L) n) : FarHeightComposite L n := ⟨_, .first H μ⟩
abbrev flow (s : FarHeightComposite L n) (ξ : ℝ) : FarHeightComposite L n := ⟨_, s.isFar.flow ξ⟩
abbrev act (s : FarHeightComposite L n) (g : linearGL n) : FarHeightComposite L n := ⟨_, s.isFar.act g⟩

variable [NeZero n] (s : FarHeightComposite L n)

theorem neutral_const (C : (Far.Const L).Sub ι) : Neutral (s.emb (Sht.const _ n C)) := by
  obtain ⟨s, h⟩ := s
  induction h with
  | second H => simpa using H.neutral_coeff C
  | first H μ => simpa using H.neutral_coeff C
  | flow _ _ ih | act _ _ ih => simpa using ih

theorem tiltHt_flow (A : (Sht (matrices L) n).Sub ι) (ξ : ℝ) {Λ : ℝ} (l : 0 ≤ Λ) : tiltHt (ξ.exp * Λ) (s.emb (Sht.flow _ n ξ A)) = ξ.exp * tiltHt Λ (s.emb A) := by
  obtain ⟨s, h⟩ := s
  induction h generalizing A with
  | second H => exact H.tiltHt_flow A ξ l
  | first H μ => simpa [μ.map_flow] using H.tiltHt_flow (μ A) ξ l
  | flow _ η ih => simpa [Sht.flow_flow, add_comm] using ih (Sht.flow _ n η A)
  | act _ g ih => simpa [Sht.act_flow] using ih (Sht.act _ g A)

@[reducible] def height : Maass.Height (Sht.consts (matrices L) n) ⊤ where
  L := s.world
  emb := s.emb.toPartialFieldEmb ⊤
  le := le_top
  neutral := by rintro _ _ _ ⟨C, -, rfl⟩; exact s.neutral_const C

theorem scales : (Sht.scaling (matrices L) n).Scales s.height := fun A t T p l => by simpa only [Real.exp_log p] using! s.tiltHt_flow A t.log l

theorem disc_map (v : InvertibleMatrixClass (Sht (matrices L) n)) (ψ) : disc (v.map s.height.emb) (s.ρ ψ) = s.gap v ψ := by rw [InvertibleMatrixClass.map_toPartialFieldEmb]; rfl

theorem agree_of_gap {l : Filter I} {v w : I → InvertibleMatrixClass (Sht (matrices L) n)} {ψ : I → Test (Fin n) ℝ} (a : Tendsto (fun i => s.gap (v i) (ψ i)) l (𝓝 0)) (b : Tendsto (fun i => s.gap (w i) (ψ i)) l (𝓝 0)) :
    s.height.matrixSizes.Agree l v w :=
  (s.height.agree_matrixSizes (fun _ => trivial) fun _ => trivial).2 <| squeeze_zero (fun _ => disc_nonneg ..) (fun i => by
    grw [disc_triangle _ (s.ρ (ψ i)), disc_comm (s.ρ _), s.disc_map, s.disc_map]) (add_zero (0 : ℝ) ▸ a.add b)

open Classical in
def heights (S : Finset (FarHeightComposite L n)) : Count.Sizes (Sht.consts (matrices L) n) := S.image height

variable {s} {S S' : Finset (FarHeightComposite L n)}

theorem forall_heights {P : _ → Prop} : (∀ h ∈ heights S, P h) ↔ ∀ s ∈ S, P s.height := by simp [heights]
theorem mem_heights (m : s ∈ S) : s.height ∈ heights S := forall_heights.1 (fun _ => id) s m
theorem heights_mono (l : S ⊆ S') : heights S ⊆ heights S' := forall_heights.2 fun _ m => mem_heights (l m)
theorem scales_heights : ∀ h ∈ heights S, (Sht.scaling (matrices L) n).Scales h := forall_heights.2 fun s _ => s.scales

end FarHeightComposite

namespace Lower
open FarHeightComposite

def Tracks (S : Finset (FarHeightComposite L n)) (l : Filter I) (v : I → InvertibleMatrixClass (Sht (matrices L) n)) (ψ : I → Test (Fin n) ℝ) : Prop :=
  ∀ s ∈ S, ∀ t : ℚ, 0 < t → Tendsto (fun i => s.gap (InvertibleMatrixClass.emb ((Sht.scaling _ n).emb t) (v i)) ((t : ℝ) • ψ i)) l (𝓝 0)

theorem emb_congr {Ω : Lin} [Tensor Ω] {σ σ' : SitedFieldEmbedding Ω Ω} (h : ∀ A : Ω.Sub (Unit ⊕ Unit), σ A = σ' A) (v : InvertibleMatrixClass Ω) : InvertibleMatrixClass.emb σ v = InvertibleMatrixClass.emb σ' v := by
  obtain ⟨a, rfl⟩ := v.exists_rep
  rw [InvertibleMatrixClass.emb_matrixClass σ']; exact InvertibleMatrixClass.emb_eq σ ((h _).trans σ'.toHom.map_graph)

theorem exists_tracks [HasFarUnits (matrices L) n] (S : Finset (FarHeightComposite L n)) : ∃ u : Exponent n → ℕ → InvertibleMatrixClass (Sht (matrices L) n),
    ∀ {l : Filter ℕ} {f : ℕ → ℕ}, Tendsto f l atTop → ∀ ψ : ℕ → Exponent n, Tracks S l (fun i => u (ψ i) (f i)) (ψ ·) := by
  classical
  choose u h using fun (ψ : Exponent n) (i : ℕ) => HasFarUnits.out ψ _ (Nat.one_div_pos_of_nat (n := i))
    (.image2 (fun s j => (s.flow (Real.log (Denumerable.ofNat ℚ j))).toSight) (S : Set (FarHeightComposite L n)) (.Iic i))
    (Set.forall_mem_image2.2 fun _ _ _ _ => FarHeightComposite.isFar _) (.image2 _ S.finite_toSet (Set.finite_Iic i))
  refine ⟨u, fun lim ψ s m t p => squeeze_zero' (.of_forall fun _ => s.gap_nonneg ..) ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp lim)⟩
  filter_upwards [lim.eventually_ge_atTop (Denumerable.eqv ℚ t)] with i le
  have := h (ψ i) _ _ (Set.mem_image2_of_mem m le)
  rwa [show Denumerable.ofNat ℚ _ = t from (Denumerable.eqv ℚ).symm_apply_apply t, Sight.gap_comp, Operator.smul_apply, Real.exp_log (mod_cast p)] at this

theorem agree_of_sizes {Ω : Lin} [Tensor Ω] {k : SubField Ω} {h : Maass.Height k ⊤} {l : Filter I} {v w} (a : h.matrixSizes.Agree l v w) :
    Agree (fun _ => tiltedCostHeight h 1 rfl) l v w := tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (Cost.nonneg ..), fun ε e =>
  (a (ε / 3) (by positivity)).mono fun i z => by
    dsimp only at z; rw [← InvertibleMatrixClass.matrixClass_rep (_ / _)] at z
    simpa using! ((h.matrixSizes_matrixClass_iff.1 z).2.tiltHt_le zero_le_one).trans_lt (by linarith)⟩

namespace Tracks
variable {S S' : Finset (FarHeightComposite L n)} {l : Filter I} {v w : I → InvertibleMatrixClass (Sht (matrices L) n)} {ψ χ : I → Test (Fin n) ℝ} {s : FarHeightComposite L n} {b : ℝ} (h : Tracks S l v ψ)
include h

theorem mono (le : S' ⊆ S) : Tracks S' l v ψ := fun s m => h s (le m)

theorem gap (m : s ∈ S) : Tendsto (fun i => s.gap (v i) (ψ i)) l (𝓝 0) := by
  simpa only [Rat.cast_one, one_smul, emb_congr (σ' := .id _) (Sht.scaling _ n).emb_one, InvertibleMatrixClass.emb_id] using h s m 1 one_pos

protected theorem mul (h' : Tracks S l w χ) : Tracks S l (v * w) (ψ + χ) := fun s m t p =>
  squeeze_zero (fun _ => s.gap_nonneg ..) (fun i => by simpa using s.gap_mul ..) (add_zero (0 : ℝ) ▸ (h s m t p).add (h' s m t p))

protected theorem pow : ∀ j : ℕ, Tracks S l (v ^ j) (j • ψ)
  | 0 => fun _ _ _ _ => by simpa using tendsto_const_nhds
  | j + 1 => by simpa only [pow_succ, succ_nsmul] using (Tracks.pow j).mul h

variable [NeZero n]

theorem within (m : s ∈ S) (z : ∀ i, (s.ρ (ψ i)).Size b 0) : s.height.matrixSizes.Within l v b :=
  (s.height.within_matrixSizes fun _ => trivial).2 <| (agree_iff.2 (by simpa only [s.disc_map] using h.gap m)).within (Y := fun i => s.ρ (ψ i))
    (.of_tendsto (.of_forall z) tendsto_const_nhds tendsto_const_nhds)

theorem agree_pow (m : s ∈ S) (j : ℕ) : Agree (fun _ => tiltedCostHeight s.height 1 rfl) l (fun i => InvertibleMatrixClass.emb ((Sht.scaling _ n).emb (2 ^ j)) (v i)) (v ^ 2 ^ j) :=
  agree_of_sizes (s.agree_of_gap (by simpa [← Nat.cast_smul_eq_nsmul ℝ, -nsmul_eq_mul] using h s m (2 ^ j) (by positivity)) ((h.pow _).gap m))

end Tracks

theorem isUnits_of_tracks [NeZero n] {E : Type} [AddCommGroup E] [Module ℚ E] {S : Finset (FarHeightComposite L n)} {𝒰 : Ultrafilter I} {u} {π : I → E →+ Test (Fin n) ℝ}
    (h : ∀ ψ, Tracks S 𝒰 (u ψ) (π · ψ)) (z : ∀ s ∈ S, ∀ ψ, ∃ b, ∀ i, (s.ρ (π i ψ)).Size b 0) : IsUnits (Sht.scaling _ n) (heights S) 𝒰 u :=
  ⟨@(forall_heights.2 fun s m ψ => (z s m ψ).imp fun _ => (h ψ).within m),
    @(forall_heights.2 fun s m ψ χ => s.agree_of_gap ((h _).gap m) (by simpa using ((h ψ).mul (h χ)).gap m)),
    @(forall_heights.2 fun s m ψ t p => s.agree_of_gap (by simpa only [← map_ratCast_smul _ ℚ ℝ, Rat.cast_id] using (h (t • ψ)).gap m) (h ψ s m t p))⟩

end Lower
end Grand
