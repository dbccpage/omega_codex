import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.NestedFolnerSets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.SectionLimits

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Transport Filter Topology Set
open Diagonal (termwise)

local notation:10000 n "!" => Nat.factorial n

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] {d d' T : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} (f : Product ι X X') (Y : X.Over)

variable (ι) in
abbrev shifts : Shifts Y.C (ι → ℚ) := nested ι Y.full.change.j

def byTerms : X.self.Fn →ₒ Y.flat.Fn := UltraPower.map late (UltraPower.map late Y.flat.change.hom)

theorem byTerms_self : byTerms X.self = termwise X := rfl

theorem byTerms_mk₂ (s : ℕ × ℕ → X.F) : byTerms Y (mk₂ s) = mk₂ (Y.flat.change.hom <| s ·) :=
  (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => UltraPower.map_mk ..))

theorem flat_const (c) : Y.flat.change.hom (emb X.k X.F c) = UltraPower.diag late (emb Y.C Y.Fn (Y.full.change.j c)) := congrArg (UltraPower.diag late) (Y.full.change.const c)

theorem same_limit {s : ℕ → X.k} {c} : UltraPower.mk late (fun k => od (emb Y.C Y.Fn (Y.full.change.j (s k)))) = Y.flat.change.hom (emb X.k X.F c) ↔
    Tendsto (fun k => ‖od (s k) - c‖) late (𝓝 0) := by
  rw [flat_const]; exact (UltraPower.mk_eq_mk late).trans (by simp only [← map_oddEmbedding, Pi.constRingHom_apply, Function.const, ← map_sub, OpHom.rank_map])

theorem exists_slide (w : ι → ℚ) : ∃ c, ∀ Y : X.Over, slides Y.Fn (shifts ι Y) w = Y.flat.change.hom (emb X.k X.F c) := by
  have e (Y : X.Over) : slides Y.Fn (shifts ι Y) w = _ := (congrArg od (emb_mk _)).trans (oddEmbedding_mk _)
  exact (slides_mem X.self.Fn X.self.full.change.j w).imp fun c h Y => (e Y).trans ((same_limit Y).2 ((same_limit X.self).1 (((flat_const _ c).trans (h.trans (e _))).symm)))

theorem exists_indicator_eq_embed (p : 0 < T) (i : ι) (l h) : ∃ c, ∀ Y : X.Over, ind (shifts ι Y) T i l h = byTerms Y (X.self.embed (emb X.k X.F c)) := by
  have e (Y : X.Over) a : spread Y.Fn (shifts ι Y) ((ratCastCenter Y).compLeft _ a) = .mk late fun k =>
      od (emb Y.C Y.Fn (Y.full.change.j (along' ((exists_nested ι X.k).choose.κ k) fun v => algebraMap ℚ _ (a v)))) := congrArg (UltraPower.mk late) <| funext fun k =>
    letI φ := od.comp ((emb Y.C Y.Fn).comp Y.full.change.j).toRingHom
    .symm ((map_sum φ ..).trans (Finset.sum_congr rfl fun v _ => (map_mul φ ..).trans (congrArg _ (RingHom.congr_fun
      (Subsingleton.elim (φ.comp (algebraMap ℚ _)) ((Subring.subtype _).comp (ratCastCenter Y))) _))))
  refine (spread_mem X.self.Fn X.self.full.change.j (ratCastCenter _) ((periodicSlab T i l h).indicator 1) fun ε z => ?_).imp fun c k Y =>
    .trans (congrArg mk₂ (funext fun _ => compLeft_indicator_one (Y := Y) (periodicSlab T i l h) ▸
      (e Y _).trans ((same_limit Y).2 ((same_limit X.self).1 ((flat_const _ c).trans (k.trans (e ..))).symm)))) (byTerms_mk₂ Y fun _ => _).symm
  obtain ⟨n, le, small⟩ := ((eventually_ge_atTop T).and (((tendsto_const_div_atTop_nhds_zero_nat 1).comp factorial_tendsto_atTop).eventually_le_const (half_pos z))).exists
  have thin l : ‖weights (shifts ι X.self) ((periodicSlab T i l (l + 1 / n !)).indicator 1)‖ ≤ ε / 2 := (norm_ind _ p).trans_le
    ((div_le_self le_sup_left (mod_cast p)).trans (max_le (half_pos z).le (min_le_of_right_le (by simpa using small))))
  have mean := isMean_weights (shifts ι X.self)
  refine ⟨n, periodicSlab T i l (l + 1 / n !) ∪ periodicSlab T i h (h + 1 / n !) \ periodicSlab T i l (l + 1 / n !), ((X.self.flat.embed.rank_map _).symm.trans (mean.add disjoint_sdiff_right)).trans_le
    ((add_le_add (thin l) ((mean.mono sdiff_subset).trans (thin h))).trans (add_halves ε).le), fun a t near out => ?_⟩
  obtain ⟨⟨z, x, y⟩, q, e⟩ := And.intro (near i) (Nat.dvd_factorial p le)
  have : (z * n ! : ℝ) = z * q * T := by rw [e]; push_cast; ring
  rw [union_sdiff_self, mem_union, not_or] at out
  rify at x y
  refine indicator_const_eq_indicator_const ⟨fun ⟨m, u, v⟩ => ?_, fun ⟨m, u, v⟩ => ⟨m - z * q, ?_, not_le.1 fun w => out.2 ⟨_, w, ?_⟩⟩⟩
  · have w := not_lt.1 fun w => out.1 ⟨m, u, w⟩
    exact ⟨m + z * q, by push_cast [Pi.add_apply] at v w ⊢; constructor <;> linarith⟩
  all_goals push_cast [Pi.add_apply]; linarith

variable (X) in
theorem exists_cell (p : 0 < T) (c : ι × Bool → ℝ) : ∃ e, ∀ Y : X.Over, weights (shifts ι Y) ((cell T c).indicator 1) = byTerms Y (X.self.embed (emb X.k X.F e)) := by
  rw [← cellOn_univ]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => exact ⟨1, by simp [cellOn]⟩
  | insert i J _ h =>
    obtain ⟨⟨a, k⟩, b, h⟩ := And.intro (exists_indicator_eq_embed (X := X) p i (-c (i, false)) (c (i, true))) h
    exact ⟨a * b, fun Y => by rw [cellOn, Finset.set_biInter_insert, inter_indicator_one]; simp only [map_mul]; exact congrArg₂ _ (k Y) (h Y)⟩

namespace Product

theorem dense {S : Subring X'.F} (new : ∀ w, f.x w ∈ S) (old : ∀ s, f.hom.change.hom s ∈ S) (z) {ε} (p : 0 < ε) : ∃ q ∈ S, ∃ a ∈ S, IsUnit q ∧ ‖z * q - a‖ ≤ ε := by
  have R := Summit.Line.rational X.k X.F (ι → ℚ)
  obtain ⟨α, a, b⟩ := R.exists_hom _ _ f.fixed f.free
  obtain ⟨y, rfl : α y = z⟩ := f.onto (.id _) α (⟨_, b ·⟩) (⟨_, a ·⟩) z
  have mem {z} (m : z ∈ R.polys) : α z ∈ S := Submodule.span_induction (by rintro _ ⟨w, -, rfl⟩; simp [b, new]) (by simp) (fun _ _ _ _ => by simpa using add_mem)
    (fun c x _ m => show α (x * emb _ _ c.unop) ∈ S by rw [map_mul, a]; exact mul_mem m (old _)) m
  obtain ⟨_, m, u, _, n, l⟩ := R.isFraction y ε p
  exact ⟨_, mem m, _, mem n, u.map α, by rwa [← map_mul, ← map_sub, α.rank_map]⟩

theorem exists_lower : ∃ ψ : X'.F →+* X.F, (∀ a, ‖ψ a‖ = ‖a‖) ∧ ∀ {Y : X.Over} {χ} (M : Moving f (shifts ι Y) χ), χ = 1 → ∀ a, M.ψ a = Y.flat.change.hom (ψ a) := by
  choose t e using exists_slide (X := X) (ι := ι)
  have new {Y : X.Over} (M : Moving f (shifts ι Y) 1) w : M.ψ (f.x w) = Y.flat.change.hom (emb _ _ (t w)) := (M.new w).trans ((congrArg₂ _ (e w Y) (map_one _)).trans (mul_one _))
  have old {Y : X.Over} (M : Moving f (shifts ι Y) 1) s := (M.old s).trans (map_ev ..).symm
  have M : Moving f (shifts ι X.self) 1 := Classical.arbitrary _
  let j := X.self.flat.change.hom
  have mem z : M.ψ z ∈ j.toRingHom.range := mem_range_of_near j fun ε p => by
    obtain ⟨q, ⟨r, x : j r = _⟩, a, ⟨b, y : j b = _⟩, u, l⟩ := f.dense (S := j.toRingHom.range.comap M.ψ) (fun w => ⟨_, (new M w).symm⟩) (fun s => ⟨_, (old M s).symm⟩) z p
    obtain ⟨r, rfl⟩ : IsUnit r := isUnit_iff_rank.2 (by rw [← j.rank_map, x, M.norm, isUnit_iff_rank.1 u])
    exact ⟨b * ↑r⁻¹, by rwa [← rank_mul_unit (r.isUnit.map j), sub_mul, ← map_mul j, Units.inv_mul_cancel_right, x, y, ← map_mul, ← map_sub, M.norm]⟩
  obtain ⟨ψ, k⟩ : ∃ ψ : X'.F →+* X.F, ∀ a, j (ψ a) = M.ψ a :=
    let e := RingEquiv.ofBijective j.toRingHom.rangeRestrict ⟨fun _ _ e => j.injective (congrArg Subtype.val e), RingHom.rangeRestrict_surjective _⟩
    ⟨e.symm.toRingHom.comp (M.ψ.codRestrict _ mem), fun _ => congrArg Subtype.val (e.apply_symm_apply _)⟩
  have norm a : ‖ψ a‖ = ‖a‖ := by rw [← j.rank_map, k, M.norm]
  refine ⟨ψ, norm, ?_⟩
  rintro Y _ N rfl z
  refine eq_of_forall_dist_le fun ε p => ?_
  let φ := Y.flat.change.hom.toRingHom.comp ψ
  obtain ⟨q, x : N.ψ q = φ q, a, y : N.ψ a = φ a, u, l⟩ := f.dense (S := N.ψ.eqLocus φ) (fun w => (new N w).trans (congrArg _ (j.injective ((k _).trans (new M w))).symm))
    (fun s => (old N s).trans (congrArg _ (j.injective ((k _).trans (old M s))).symm)) z (half_pos p)
  rw [dist_eq_norm, ← rank_mul_unit (u.map N.ψ), show (N.ψ z - Y.flat.change.hom (ψ z)) * N.ψ q = N.ψ (z * q - a) - φ (z * q - a) by
    simp only [map_sub, map_mul, x, y, sub_mul, sub_sub_sub_cancel_right]; rfl]
  exact (norm_sub_le_of_le ((N.norm _).trans_le l) (((Y.flat.change.hom.rank_map _).trans (norm _)).trans_le l)).trans (add_halves ε).le

def lower : X'.self.Fn →+* X.self.Fn :=
  letI φ : UltraPower X'.F late →+* UltraPower X.F late := ultraMap f.exists_lower.choose f.exists_lower.choose_spec.1
  ultraMap φ <| (UltraPower.mk_surjective late).forall.2 fun s => (congrArg _ (ultraMap_mk ..)).trans <|
    tendsto_nhds_unique ((UltraPower.tendsto_rank late _).congr fun _ => f.exists_lower.choose_spec.1 _) (UltraPower.tendsto_rank late s)

end Product

namespace Moving
variable {f Y} {χ : AddChar (ι → ℚ) (Subring.center Y.Fn)} (M : Moving f (shifts ι Y) χ)

theorem ring_eq (one : χ = 1) (s) : M.ring s = byTerms Y (f.lower (X'.self.fn s)) := by
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  simp only [Product.lower, ultraMap_mk, Function.comp_def]
  exact (ringOf_mk ..).trans ((congrArg _ (funext fun _ => f.exists_lower.choose_spec.2 M one _)).trans (byTerms_mk₂ Y fun q => f.exists_lower.choose (s q.1 q.2)).symm)

theorem ring_eq_byTerms_ev {s} {a : X.self.Fn} (e : X'.self.fn s = UltraPower.map late (UltraPower.map late f.hom.change.hom) a) : M.ring s = byTerms Y (ev a) := by
  obtain ⟨a, rfl⟩ := mk₂_surjective a
  rw [map_ev, byTerms_mk₂, show M.ring s = M.ring fun n => .mk late fun k => f.hom.change.hom (a (n, k)) by
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, M.norm_ring, map_sub, e]; simp [mk₂_apply, UltraPower.map_mk, Function.comp_def]]
  exact (ringOf_mk ..).trans ((congrArg _ (funext fun _ => M.old _)).trans (move_mk₂ ..).symm)

end Moving

variable [Nonempty P]

def Product.shiftOf : Shift f.lines Y := (Classical.arbitrary (Moving f (shifts ι Y) 1)).toShift rfl

theorem Product.shiftOf_ring (s) : (f.shiftOf Y).ring s = byTerms Y (f.lower (X'.self.fn s)) := Moving.ring_eq _ rfl s

theorem Product.shiftOf_diag (A : Set (ι → ℚ)) : (f.shiftOf Y).diag (A.indicator 1) = weights (shifts ι Y) (A.indicator 1) := congrArg (weights _) (compLeft_indicator_one A)

theorem Product.lower_ultraPower_map_eq_ev (a) : f.lower (UltraPower.map late (UltraPower.map late f.hom.change.hom) a) = ev a := by
  obtain ⟨s, e⟩ := UltraPower.mk_surjective late (UltraPower.map late (UltraPower.map late f.hom.change.hom) a)
  exact (byTerms X.self).injective (e ▸ (f.shiftOf_ring X.self s).symm.trans ((Classical.arbitrary (Moving f (shifts ι X.self) 1)).ring_eq_byTerms_ev e))

theorem Product.lower_unit (w) : ∃ c, f.lower (X'.self.fn (f.unit w)) = X.self.embed (emb X.k X.F c) := (exists_slide w).imp fun _ e =>
  have M : Moving f (shifts ι X.self) 1 := Classical.arbitrary _
  (byTerms X.self).injective <| (M.ring_eq rfl _).symm.trans <| (ringOf_mk M.ψ M.norm fun _ _ => f.x w).trans <|
    .trans (congrArg _ (funext fun _ => (M.new w).trans ((congrArg₂ _ (e X.self) (map_one _)).trans (mul_one _)))) (byTerms_mk₂ X.self fun _ => _).symm

theorem Product.lower_mem {D s} (m : s ∈ X'.self.all.sec D) : f.lower (X'.self.fn s) ∈ Diagonal.secs X (D ∘ f.lines.zero) :=
  Diagonal.mem_sections_iff_termwise.2 (mem_of_eq_of_mem (f.shiftOf_ring X.self s).symm ((f.shiftOf X.self).mem m))

end FormsAsCovers.Summit.Far.Line
