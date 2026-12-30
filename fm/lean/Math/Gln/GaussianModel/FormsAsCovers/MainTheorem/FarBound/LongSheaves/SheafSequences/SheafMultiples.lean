import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SizeOneMultiples
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.MatchedPairSubmodules

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over
open Summit.Transport (Dom IsAmple cost thinAt IsFine lossAt)
open Transport.Frame (rowsOf)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {p h g : Deg H} {E F : Y.Cx H} {s : ℝ} {𝒵 : Set (P → ℝ)}

variable (s p 𝒵 E F) in
structure Scaled : Prop where
  pos : 0 < s
  fine : IsFine 𝒵 p F
  chi : E.obj.chi = s • F.obj.chi
  le {a b} (x) : Dom (Y.all.rich H) p a → Dom (Y.all.rich H) p b → s * lossAt a b (Y.all.of (b - a) x) F ≤ lossAt a b (Y.all.of (b - a) x) E

theorem lossAt_null (a) (E : Y.Cx H) : lossAt a a 0 E = 2 * Tests.Mods.row E a :=
  (Transport.hasSum_lossAt ..).unique (((Transport.hasSum_row E a).mul_left 2).congr_fun fun _ => by simp [isoError_eq, two_mul])

namespace Scaled
variable (k : Scaled p E F s 𝒵) (nef : IsConvex h.1)
include k nef

theorem loss_le (cv : IsConvex g.1) (room : IsConvex (p.1 - (d : ℝ) • h.1 - g.1)) (x) : 
    s * Transport.loss h g (Y.all.of g x) F ≤ Transport.loss h g (Y.all.of g x) E := by
  rw [Transport.loss_eq_sum, Transport.loss_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n m => ?_
  have more := room.add (nef.const_mul (sub_nonneg.2 (Nat.cast_le.2 (Finset.mem_range_succ_iff.1 m))))
  have first : n • h ∈ (Y.all.rich H).nef := nsmul_mem (S := (Y.all.rich H).nef) nef n
  simpa only [add_sub_cancel_left] using k.le x ((Dom.refl first).mono ((more.add cv).congr fun q => by change _ = p.1 q - n • h.1 q; simp; ring))
    ((Dom.refl (add_mem first cv)).mono (more.congr fun q => by change _ = p.1 q - (n • h.1 q + g.1 q); simp; ring))

theorem size_le (room : IsConvex (p.1 - (d : ℝ) • h.1)) : s * Transport.size h F ≤ Transport.size h E := by
  obtain ⟨x, -, zero⟩ := Tests.Filtration.exists_of (zero_mem (Y.all.deg H 0))
  have := k.loss_le nef (g := 0) .zero (room.congr fun _ => (sub_zero _).symm) x
  simp only [Transport.loss_eq_sum, add_zero, show Y.all.of (0 : Deg H) x = 0 by rw [zero], lossAt_null, ← Finset.mul_sum, ← Transport.size_eq_sum] at this; linarith

theorem thin_le (cv : IsConvex g.1) (room : IsConvex (p.1 - (d : ℝ) • h.1 - g.1)) (U) : s * Transport.thin U h g F ≤ Transport.thin U h g E :=
  (le_div_iff₀' k.pos).1 (Transport.thin_le_of (div_nonneg (Transport.thin_nonneg ..) k.pos.le) fun x u m => by
    obtain ⟨x, -, rfl⟩ := Tests.Filtration.exists_of m
    exact (le_div_iff₀' k.pos).2 ((k.loss_le nef cv room x).trans (Transport.loss_le_thin u m)))

end Scaled

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_scaled [NeZero d] : ∃ J ≥ (1 : ℝ), ∀ {Y : X.Over} {H} {p : Deg H} {𝒵 s} {E : Y.Cx H}, X.IsBig H → IsAmple (Y.all.rich H) p → (∀ z ∈ 𝒵, 0 ≤ z) → 0 < s →
    IsFine 𝒵 (J • p) E → ∃ F, Scaled p E F s 𝒵 := by
  have d0 := d.cast_nonneg (α := ℝ); have J0 : (0 : ℝ) < d + 1 := by positivity
  refine ((eventually_ge_atTop 1).and (exists_deep X (K := 26 * (2 * (d + 1))) (by positivity))).exists.imp fun J ⟨one, deep⟩ =>
    ⟨one, fun {Y H p 𝒵 s E} big am nonneg pos fine => ?_⟩
  have lim := (Transport.isThick_iff am).1 fine.thick
  obtain ⟨M, deep, same, Z, f, g, null, iso⟩ := deep (s := Transport.size p E ⊔ 1) big am fine ⟨le_sup_left, fun _ _ => le_mul_of_one_le_left (Transport.thin_nonneg ..) le_sup_right⟩ lim
  obtain ⟨N, m, plain⟩ := exists_plain_multiple deep.plain (inv_pos.2 pos)
  have fin := deep.finite
  replace deep := deep.times am (by positivity) m (inv_pos.2 pos) plain
  obtain ⟨L, -, thin⟩ := deep.rounding am le_rfl
  have thick : Transport.IsThick L.cx := (Transport.isThick_iff am).2 (squeeze_zero' (.of_forall fun _ => Transport.thin_nonneg ..) (mem_of_superset (Ioc_mem_nhdsGT one_pos) thin)
    (tendsto_modulus (by simpa using (lim.const_mul (Transport.size p E ⊔ 1)).const_mul s⁻¹) d _))
  have inside {a} (x : Dom (Y.all.rich H) p a) {K : ℝ} (l : 1 ≤ K) : Dom (Y.all.rich H) (K • p) a := Dom.of_le am.nef (by rwa [one_smul]) l
  have mem {a} (x) {K : ℝ} (l : 1 ≤ K) : In K p a := ⟨(@inside a x K l).1, (inside x l).2⟩
  refine ⟨L.cx, pos, IsFine.of_subset (h := (d + 1 : ℝ) • p) ⟨L.regular fun _ => id, thick, L.isOver (fun a _ => plain.isOver a) fun z k a x b y =>
    deep.kills z k (nonneg z k) a b (Dom.of_le am.nef x (by linarith)) (Dom.of_le am.nef y (by linarith))⟩ fun _ x => inside x (by linarith), ?_, fun {a b} t u v => ?_⟩
  · exact congr(⇑$(Transport.polyFun_ext_range (am.smul J0) (p := Grand.GradedComplexes.hilbert E) (q := s • Grand.GradedComplexes.hilbert L.cx) fun a x => show E.obj.chi a = s * L.cx.obj.chi a by
      rw [show L.cx.obj.chi a = dim N a from L.chi_eq x, m.dim, mul_inv_cancel_left₀ pos.ne', same a (In.mono (K := d + 1) ⟨x.1, x.2⟩ am.nef (by linarith))]))
  have times := m.reach a b t
  unfold Model.reach at times
  generalize Y.all.of (b - a) t = x at times ⊢
  have len {a} (x : Dom (Y.all.rich H) p a) : dim M a = RamanujanBound.len ((Language.Thick.coh 0 E).obj a) := (same a (mem x (by linarith))).trans (eq_of_abs_sub_nonpos
    ((Transport.Frame.abs_chi_le E a).trans (fine.regular.irreg (inside x one)).le))
  have rank : Rk ((rowsOf E).act a b x).hom.range ⊥ ≤ Rk (M.act a b x).hom.range ⊥ := calc
    _ ≤ Rk (((rowsOf E).act a b x).hom.range.map (f.app b).hom) (.map (f.app b).hom ⊥) := by grw [Rk.map_map, bot_sup_eq, Rk.triangle _ (f.app b).hom.ker ⊥, (null b).1, add_zero]
    _ ≤ Rk ((M.act a b x).hom.range.map (g.app b).hom) (.map (g.app b).hom ⊥) := Rk.mono (by
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      obtain ⟨z, e⟩ := (iso a (mem u (by linarith))).2 (f.app a y)
      exact ⟨_, ⟨z, rfl⟩, congr($(g.comm a b x) z).trans ((congrArg (Z.act a b x) e).trans congr($(f.comm a b x) y).symm)⟩) (by simp)
    _ ≤ _ := Rk.map_le ..
  replace rank : RamanujanBound.rank ((Language.Thick.coh 0 E).act a b x) ≤ (Rk (M.act a b x).hom.range ⊥).toReal :=
    le_of_eq_of_le (by rw [← Transport.Seeds.erank_eq_Rk, Transport.Frame.erank_gradedPoints_act, ENNReal.toReal_ofReal (RamanujanBound.rank_nonneg _)])
      (ENNReal.toReal_mono (Rk_row_ne_top (fin b) _ _) rank)
  refine le_trans ?_ (Transport.isoError_le_lossAt 0 a b x E)
  rw [L.lossAt_eq (inside u (by linarith)) (inside v (by linarith)), isoError_eq, ← len u, ← len v, Transport.Seeds.erank_eq_Rk]
  change s * (dim N a + dim N b - _) ≤ _
  rw [m.dim, m.dim, times]; field_simp; linarith

end FormsAsCovers.Summit.Robustness.Covers
