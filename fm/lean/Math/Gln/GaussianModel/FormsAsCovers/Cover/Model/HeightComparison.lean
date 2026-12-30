import Gln.GaussianModel.FormsAsCovers.Cover.Model.HeightBoundCost
import Gln.GaussianModel.FormsAsCovers.Cover.Model.MultiplicityComparison
import Gln.GaussianModel.FormsAsCovers.FibrePowers.JointVariety.Main

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology FormsAsCovers.Powers
open Grand.Volume (Exact Rep IsUnits vol counter)
open Grand.Variety (late)
open Grand.Toric (points)
open Grand.Lower (push)
open scoped Pointwise Grand.Volume

section
variable (𝓕 : Factor) {H : Count.Sizes 𝓕.k} {u : 𝓕.E → ℕ → InvertibleMatrixClass 𝓕.F} (U : IsUnits 𝓕.φ H late u) (𝓢 : Stable 𝓕.φ H late 𝓕.d) {ε : ℝ}

theorem exists_both {γ : SitedFieldEmbedding 𝓕.F 𝓕.F} {f : 𝓕.E →+ 𝓕.E} (const : ∀ {A : 𝓕.F.Sub (Unit ⊕ Unit)}, 𝓕.k A → 𝓕.k (γ A))
    (comm : ∀ t > 0, ∀ A : 𝓕.F.Sub Unit, γ (𝓕.φ.emb t A) = 𝓕.φ.emb t (γ A)) (agree : ∀ {ψ a}, 𝓕.isUnits.Agrees ψ a → U.Agrees (f ψ) fun n => Auto.hom γ.toHom (a n))
    {P} (p : IsPolytope P) (z : 0 ≤ P) : ∃ X, 𝓕.isUnits.Fills 𝓕.stable X (points P) ∧ 𝓕.H.Bounded late X ∧ U.Fills 𝓢 (fun n => sysMap γ (X n)) (points (push f P)) := by
  obtain ⟨s, o, e⟩ := Volume.exists_digits p z
  have this (ψ : s) : ∃ a, 𝓕.isUnits.Agrees ψ a ∧ (ψ.1 = 0 → a = 1) := by
    by_cases e : ψ.1 = 0; exacts [⟨1, e ▸ 𝓕.isUnits.agrees_one, by simp⟩, ⟨_, 𝓕.isUnits.agrees_rep _, by simp [e]⟩]
  choose a left one using this
  have : Nonempty s := ⟨0, o⟩
  choose X r using fun n => Lower.exists_spans 𝓢.rich fun b => (a b n).1
  obtain ⟨l, ⟨x, w⟩, y, -⟩ := ((Lower.fills_push 𝓕.isUnits 𝓕.stable (.id _) p z e left (one ⟨0, o⟩ rfl) r).and (Lower.fills_push U 𝓢 f p z e (agree <| left ·) (o := ⟨0, o⟩)
    (by simp [one ⟨0, o⟩ rfl, Pi.one_def]) fun n => (r n).map γ const)).exists
  refine ⟨_, x, w, ?_⟩
  convert y using 2 with n
  obtain ⟨N, A, e⟩ := (X n).exists_rep
  simp only [Scaling.box, map_prod, ← e, 𝓕.φ.flow_sys, sysMap_sys, comm _ (zpow_pos two_pos _)]

structure Suffice : Prop where
  swaps : 𝓕.k.Swaps ⊤
  le : H ⊆ 𝓕.H
  agree {ψ a} : 𝓕.isUnits.Agrees ψ a → U.Agrees ψ a
  big : ∃ Q, IsPolytope Q ∧ 0 < vol (U.numbers 𝓢) Q

theorem agrees_id {ψ a} : U.Agrees ψ (fun n => Auto.hom (SitedFieldEmbedding.id _).toHom (a n)) ↔ U.Agrees ψ a := by simp only [IsUnits.Agrees, ← InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_id]

namespace Suffice
variable {𝓕 U 𝓢} (h : Suffice 𝓕 U 𝓢)
include h

theorem exists_common (e : 0 < ε) : ∃ W V v v', Common 𝓢 𝓕.stable W v v' ∧ 𝓕.H.Within late W 1 ε ∧ (∀ n, Rep 𝓕.k (W n) (V n)) ∧ (1 : ℕ → Finset _) ≤ V := by
  obtain ⟨⟨P, p, a⟩, Q, q, b⟩ := h.big, 𝓕.big
  have r := (p.sup q).sup .zero
  obtain ⟨X, x, bounded, y⟩ := exists_both 𝓕 U 𝓢 (γ := .id _) (f := .id _) id (fun _ _ _ => rfl) (fun a => (agrees_id ..).2 (h.agree a)) r le_sup_right
  simp only [sysMap_id] at y
  have c : Common 𝓢 𝓕.stable X _ _ := ⟨h.le, bounded, a.trans_le (Volume.vol_mono _ p r (le_sup_of_le_left le_sup_left)),
    b.trans_le (Volume.vol_mono _ q r (le_sup_of_le_left le_sup_right)), fun _ => y.hull_eq r, fun _ => x.hull_eq r⟩
  obtain ⟨j, low⟩ := (tendsto_two_zpow.eventually (bounded.eventually_flow 𝓕.stable.scales one_pos e)).exists
  obtain ⟨V, rep, one, -⟩ := x (2 ^ j) (by positivity)
  exact ⟨_, V, _, _, c.dyadic j, low, by simpa [Scaling.dyadic] using rep, one⟩

theorem exists_tilt_le (e : 0 < ε) : ∃ δ > 0, ∀ X, X.Over 𝓕.k ⊤ → H.tilt X 1 < δ → 𝓕.H.tilt X 1 ≤ ε := by
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt e (3 + 2 * 𝓕.H.card)
  obtain ⟨⟨W, V, v, w, c, within, rep, one⟩, θ, θ0, move⟩ := h.exists_common η0, 𝓕.exists_precision η0
  have w0 := c.pos'
  refine (c.exists_small (Λ := w + w) (ε := θ * w / 3) (by positivity) (by positivity)).imp fun δ => .imp_right fun small _ =>
    tilt_le_of_finite 𝓕.upLow fun X s size tiny => ?_
  obtain ⟨Q, N, const, r, mem⟩ := Volume.exists_rep size.over
  have le (H : Count.Sizes 𝓕.k) {T} (l : 0 ≤ T) : H.tilt (X * Q) T ≤ H.tilt X T := by
    have : H.tilt Q T = 0 := Finset.sum_eq_zero fun h _ => Q.sys_source ▸ h.tilt_const const.source const.kernel l
    linarith [H.tilt_mul_le_two size.over const.top l]
  have o := size.over.mul const.top
  specialize small (fun _ => X * Q) (Count.Sizes.Size.bounded ⟨o, fun l => (le _ l).trans (size.le l)⟩ _) (.of_forall fun _ => ⟨o, (le _ zero_le_one).trans tiny.le⟩)
  obtain ⟨g, apart⟩ := Volume.exists_separatedFamilies_smul V fun _ => N
  replace one := Volume.one_le_copy one g
  replace rep (n) : Rep 𝓕.k (W n) ((g • V) n) := (rep n).copy _
  generalize g • V = V at apart one rep
  have mult : (counter 𝓕.stable).HasMult V w := fun Λ l => (Volume.tail_eq 𝓕.stable rep one l).trans (c.eq' Λ l.le)
  have unit : 1 ≤ fun _ : ℕ => N := fun _ => Finset.one_subset.2 mem
  obtain ⟨Z, ⟨Y, rep', one', neg⟩, off, f⟩ := move _ V V w w mult mult w0 one apart.symm apart.symm (by
    rw [sup_eq_left.2 ((Volume.le_mul_of_one unit V).trans apart.commute.eq.le),
      Volume.tail_eq 𝓕.stable (X := (fun _ => X * Q) * W) (fun n => r.mul (rep n) (apart.symm.1 n)) (unit.trans (Volume.le_mul_of_one one _)) (add_pos w0 w0)]
    linarith [mul_pos θ0 w0]) V
  obtain ⟨n, f, -, l⟩ := (f.and (within.mul (neg η η0) zero_le_one)).exists
  refine (𝓕.H.tilt_le_mul 𝓢.rich h.swaps size.over const.top zero_le_one).trans ((Finset.sum_le_sum fun h _ =>
    tilt_le_of_frac f r ((rep n).mul (rep' n) (off.1 n)) mem (Finset.one_subset.1 (one.trans (Volume.le_mul_of_one one' V) n)) h).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact (add_le_add l le_rfl).trans (by linarith)

theorem negligible {I : Type} {𝒰 : Ultrafilter I} {Z} (z : H.Negligible 𝒰 Z) : 𝓕.H.Negligible 𝒰 Z := fun _ e =>
  let ⟨_, p, le⟩ := h.exists_tilt_le e
  Eventually.mono (z _ (half_pos p)) fun _ k => ⟨k.1, le _ k.1 (k.2.trans_lt (half_lt_self p))⟩

theorem agrees {ψ a} (x : U.Agrees ψ a) : 𝓕.isUnits.Agrees ψ a := fun s m ε e => by
  replace x (s) (m : s ∈ H) : s.matrixSizes.Agree late (fun n => matrixClass (a n)) (𝓕.u ψ) := by simpa using (x s m).trans (h.agree (𝓕.isUnits.agrees_rep ψ) s m).symm
  filter_upwards [h.negligible (fun t p => Volume.within_pairSys (s := 0) (fun s m => by simpa [Grand.Sizes.Within] using! x s m) zero_le_one (by simpa))
    _ (half_pos e)] with n ⟨_, l⟩
  replace l := ((𝓕.H.le_tilt m _ zero_le_one).trans l).trans_lt (half_lt_self e)
  rw [Volume.tilt_pairSys _ zero_le_one] at l
  have : Nonempty {B : s.L.Sub (Unit ⊕ Unit) // Bdl B} := ⟨⊥, by simp⟩
  obtain ⟨B, l⟩ := exists_lt_of_ciInf_lt l
  rw [one_mul] at l
  have p := (le_add_of_nonneg_right dist_nonneg).trans l.le
  have q := (le_add_of_nonneg_left (ht_nonneg B.2)).trans l.le
  exact (matrixClass (a n) / 𝓕.u ψ n).matrixClass_rep ▸ s.matrixSizes_matrixClass_iff.2 ⟨trivial, B, B.2, by assumption, by assumption⟩

end Suffice
end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 𝓖' : Setting L n}

theorem suffice (le : 𝓖.sights ⊆ 𝓖'.sights) : Suffice 𝓖'.factor 𝓖.isUnits 𝓖.stable :=
  ⟨Sht.swaps _ _, FarHeightComposite.heights_mono le, fun a => (agrees_id 𝓖.factor _).1 ((Joint.maps_id le).agrees a), 𝓖.factor.big⟩

variable (𝓖 𝓖')

theorem maps_act (g : linearGL n) : 𝓖.factor.Maps 𝓖'.factor (Sht.act _ g.1) (g.1 • ·) := by
  classical
  obtain ⟨𝓗, le, -⟩ := Graph.exists_setting (𝓖.sights ∪ 𝓖'.sights.image (·.act g)) Set.countable_empty
  have a := suffice (Finset.subset_union_left.trans le)
  have b := Joint.maps_act (𝓖 := 𝓖') g fun s m => le (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))
  exact ⟨fun z => b.negligible (a.negligible z), fun x => b.agrees (a.agrees x)⟩

end FormsAsCovers.Cover.Model
