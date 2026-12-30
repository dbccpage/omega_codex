import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HodgeVolumes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ProductLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.BasePreservedSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FormalSheafLengths

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Half

open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open QuaternionForms hiding ulim
open Robustness.Bridge (ulim le_ultralimit ultralimit_le Lifted Widths LevelIndexing Whole HasSlopes Generates Among)
open FormsAsCovers.Blur.True (Polarised)
open MulOpposite (op)
open Submodule (span subset_span span_le)
open scoped ENNReal

variable {P P' K I : Type} [Divisors P] [Divisors P'] [OpField K] {d d' e : ℕ} {X : Model P d} {X' : Model P' d'} {π : (P → ℝ) →ₗ[ℝ] P' → ℝ} (h : Half X X' π)
  (Y : Polarised K Unit e)

local notation "𝚽" => UltraPower X'.F tripleUltrafilter
local notation "𝕂" => UltraPower X'.k tripleUltrafilter

theorem _root_.FormsAsCovers.Summit.Far.Halves.Loom.mul_mem_within (S : Loom X') {E φ} : ∀ c, φ ∈ within X' S.base E → φ * emb 𝕂 𝚽 c ∈ within X' S.base E :=
  (UltraPower.mk_surjective _).forall.2 fun c ⟨p, ⟨lim, mem⟩, e⟩ => ⟨p * fun q => emb X'.k X'.F (c q), ⟨systems_span lim (.of_forall fun q =>
    ⟨finite_singleton _, singleton_subset_iff.2 (Submodule.mem_span_singleton.2 ⟨op (c q), rfl⟩)⟩), mem.mono fun _ m => mul_mem m (S.const_mem _)⟩, by rw [map_mul, e, ← emb_mk]⟩

theorem exists_le {A} (c : IsConvex A) : ∃ D, IsConvex D ∧ ∃ E ∈ h.cone, A ≤ π D + E := by
  obtain ⟨⟨M, le⟩, D, cv, E, m, l⟩ := And.intro (Divisors.exists_le c) h.covers
  refine ⟨_, Divisors.smul_mem (abs_nonneg M) cv, _, h.cone.smul_mem (abs_nonneg M) m, ?_⟩
  rw [map_smul, ← smul_add]
  exact fun p => (le_abs_self _).trans ((le p).trans (mul_le_mul (le_abs_self M) (l p) (majorant_pos p).le (abs_nonneg M)))

structure Holds where
  hom : Y.F →ₒ X'.F
  small : X'.k →ₒ K
  legs (c : K) : hom (emb K Y.F c) ∈ range (emb h.B.L (moved X X' h.change).F)
  const (c : X'.k) : hom (emb K Y.F (small c)) = emb X'.k X'.F c
  hull : ∀ᶠ i in late, ∀ t, ∀ Λ > 0, excess K Λ (Y.tower.pad t i) ∅ ≤ excess (F := (moved X X' h.change).F) h.B.L Λ (hom '' Y.tower.pad t i) ∅

variable {h Y}

namespace IsFreeOverOtherHalf

variable {S : Loom X'} (w : h.IsFreeOverOtherHalf S)
include w

theorem hasBases {D} {ε : ℝ} (c : IsConvex D) (p : 0 < ε) : ∃ b ≥ (0 : ℝ), ∀ E ∈ h.cone, ∀ A ≤ π D + E, S.pairing.HasBases 𝕂 (within X' S.base (b • π h.B.Z + E)) A ε :=
  (w.bases c p).imp fun b => .imp_right fun k E m A le L sub fin => by
  have := fin.to_subtype
  choose a v near eq using fun x : L => Loom.exists_near (image2_subset_right (sections_mono₂ le) (sub x.2))
  obtain ⟨n, u, e, sum, k⟩ := k (E := fun _ => ⟨E, m⟩) near
  choose x wide k using k
  obtain ⟨u', e', sum, same⟩ := exists_sharp (Φ := 𝚽) u e (sum.trans (add_le_add (Rk.mono_left (span_le.2 (range_subset_iff.2 fun i => k i ▸
    Submodule.sum_mem _ fun j _ => by rw [MulOpposite.op_mul, mul_smul]; exact Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)))) le_rfl)) (span _ L)
  refine ⟨n, u', e', sum, fun y i => ⟨fun j => x ⟨y, i⟩ j * emb 𝕂 𝚽 (a ⟨y, i⟩), fun j => S.mul_mem_within _ (wide ⟨y, i⟩ j), ?_⟩⟩
  have := (eq ⟨y, i⟩).symm
  simp only [k, Finset.smul_sum, smul_smul, ← MulOpposite.op_mul, mul_assoc] at this
  exact this.trans (same _ (this ▸ subset_span i))

end IsFreeOverOtherHalf

theorem hasSlopes {S : I → Loom X'} (w : ∀ i, h.IsFreeOverOtherHalf (S i)) : HasSlopes 𝕂 (S · |>.pairing) h.cone := by
  refine ⟨fun i _ g _ => (S i).copy g, fun i A c => ?_, fun i A _ c _ p => ?_⟩ <;>
    obtain ⟨D, c, E, m, le⟩ := h.exists_le c
  · rw [Pairing.Rk_gen]
    exact ne_top_of_le_ne_top ((w i).finite c) (Rk.mono_left (span_le.2 fun v k => let ⟨_, _, k, e⟩ := Loom.exists_near (image2_subset_right (sections_mono₂ le) k)
      e ▸ Submodule.smul_mem _ _ (subset_span (mem_iUnion_of_mem ⟨E, m⟩ k))))
  obtain ⟨b, z, k⟩ := (w i).hasBases c p
  exact ⟨_, h.cone.add_mem (h.cone.smul_mem z h.box) m, k E m A le⟩

namespace Holds

variable (B : h.Holds Y)

abbrev fn : Y.F →ₒ X'.self.Fn := X'.self.embed.comp B.hom

abbrev consts : Consts K X'.self.Fn := ⟨B.fn.comp (emb K Y.F)⟩

theorem raise_small (c) : raise (B.fn (emb K Y.F (B.small c))) = .mk tripleUltrafilter fun _ => emb X'.k X'.F c := (raise_mk fun _ => _).trans (congrArg _ (funext fun _ => B.const c))

abbrev lifted {S : Loom X'} (w : h.IsFreeOverOtherHalf S) : letI := B.consts; Lifted K 𝕂 S.pairing := letI := B.consts
  { k₀ := X'.k
    E := S.E
    algebra := ((emb X'.k X'.F).toRingHom.comp (algebraMap ℚ _) |> (UltraPower.diag tripleUltrafilter).toRingHom.comp).toAlgebra' fun q x => by
      rw [← q.num_div_den, div_eq_mul_inv, map_mul, map_intCast]
      exact (Int.cast_commute ..).mul_left (Commute.units_inv_left (u := Units.map _ (.mk0 (q.den : ℚ) (by simp))) (by simp [Nat.cast_commute]))
    ρ := Module.toModuleEnd _ _
    x := S.x
    small := B.small
    x_emb c := let ⟨a, e⟩ := B.legs c; show S.x (X'.self.embed (B.hom _)) = emb 𝚽 S.E (raise (X'.self.embed (B.hom _))) from e ▸ w.agree a
    swaps g T x count fix := by
      choose z e using fun n => UltraPower.mk_surjective tripleUltrafilter (x n)
      obtain ⟨u, onto⟩ := exists_surjective_nat (ℕ × ℕ × ℕ × ℕ)
      obtain ⟨θ, unit, off, k⟩ := Serves.out (K := X'.k) g T (z.uncurry ∘ u) count fix
      refine ⟨θ, unit, off, fun n => ?_⟩
      change raise (B.fn (emb K Y.F (B.small θ))) * _ = _ * raise (B.fn (emb K Y.F (B.small θ)))
      rw [← e, raise_small, UltraPower.smul_mk, ← map_mul, ← map_mul]
      exact congrArg _ (funext fun q => onto.forall (p := fun p => emb X'.k X'.F θ * z.uncurry p = g • z.uncurry p * emb X'.k X'.F θ) |>.2 k (n, q))
    const c := ⟨.mk _ fun _ => c, (emb_mk ..).trans (B.raise_small c).symm⟩
    eq _ _ := rfl
    gens := S.gens
    plain := S.isPlain
    emb_smul c u m := (S.on c u m).trans (congrArg (op · • u) (move_move' ..)) }

variable [NeZero e] (f : h.Flows) (dim : e + h.B.e = d) {Q : ℕ → P → ℝ} (convex : ∀ j, IsConvex (Q j)) (fits : ∀ᶠ j in atTop, f.Fits (Q j))
  (close : ∀ a > (1 : ℝ), ∀ᶠ j in atTop, ∀ m, h.Below (π (Q m)) (a • π (Q j)))
include dim convex fits close

theorem exists_isFree : ∃ (S : ℕ → Loom X') (w : ∀ k, h.IsFreeOverOtherHalf (S k)),
    (∀ t ≥ (0 : ℝ), ∀ r > t ^ e, ∀ᶠ k in atTop, ∀ m A, h.Below A (t • π (Q m)) → (S k).rank h.cone A ≤ .ofReal r) ∧
    ∀ {far : Bool} {Z : Widths X' far}, Z.Holds B.fn Y.tower (π ∘ Q) → Generates (π ∘ Q) B.fn → (∃ C > (0 : ℝ), ∀ m, ∃ j, h.Below (Z.W m) (C • π (Q j))) →
      ∀ {I : Type} {c : LevelIndexing I} {𝒰 : Ultrafilter I} {k : I → ℕ}, c.Runs 𝒰 → Tendsto k 𝒰 atTop → ∀ {base : I → Set 𝚽},
        (∀ i a, raise (B.fn (emb K Y.F a)) ∈ closure (base i)) → (∀ i (g : 𝔖), ∀ φ ∈ base i, g • φ ∈ base i) →
        letI := B.consts; Z.IsFree (S := fun i => (B.lifted (w (k i))).whole) (π ∘ Q) B.fn c 𝒰 (fun i => (S (k i)).gens) base 1 := by
  obtain ⟨S, w, vol⟩ := f.exists_looms dim (NeZero.ne e) convex fits close
  have up (t : ℝ) (z : t ≥ 0) (r) (lt : r > t ^ e) : ∀ᶠ k in atTop, ∀ m A, h.Below A (t • π (Q m)) → (S k).rank h.cone A ≤ .ofReal r := by
    obtain ⟨s, l : t < s, lt⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := Ioi t) (((continuous_pow e).tendsto t).eventually_lt_const lt))).exists
    obtain ⟨q, l, u⟩ := exists_rat_btwn l
    have p := z.trans_lt l
    exact ((vol q (mod_cast p) r).1 (lt_of_le_of_lt (by gcongr) lt)).mono fun _ k m A le => (Below.rank_le (le.trans fun a a0 => ⟨0, zero_mem _,
      (Effective.of_convex (Divisors.smul_mem (mul_pos a0 (sub_pos.2 l)).le (h.pull (convex m)))).mono (le_of_eq (by module))⟩)
        (Divisors.smul_mem p.le (h.pull (convex m))) _).trans (k m)
  refine ⟨S, w, up, fun {_ Z} holds gen ⟨C, C0, wide⟩ I c 𝒰 k runs top base dense copy => ?_⟩
  let _ := B.consts
  let size (D i) := Rk (span 𝚽ᵐᵒᵖ ((S (k i)).lat D)) ⊥
  have mono {D D' i} (l : D ≤ D') : size D i ≤ size D' i := Rk.mono_left (Submodule.span_mono (image2_subset_right (Over.IsCleared.sections_le_of_le l)))
  have lower {t : ℚ} (p : 0 < t) : ENNReal.ofReal (t ^ e) ≤ ulim 𝒰 (c.row (π ∘ Q) size t) := le_of_forall_lt_imp_le_of_dense fun r lt => by
    obtain ⟨j, low⟩ := (vol t p _).2 (ENNReal.toReal_lt_of_lt_ofReal lt)
    exact le_ultralimit (((top.eventually low).and (runs.later fun _ => j)).mono fun _ h => (ENNReal.ofReal_toReal lt.ne_top).ge.trans
      (h.1.trans (mono (smul_le_smul_of_nonneg_left (holds.mono h.2) (mod_cast p.le)))))
  have volumes : Z.Volumes (π ∘ Q) c 𝒰 size e (.ofReal 1) := by
    refine ⟨by simpa using @lower, fun {t} z => ?_⟩
    have t0 : (0 : ℝ) ≤ t := mod_cast z
    rw [ENNReal.ofReal_one, one_mul]
    refine tendsto_order.2 ⟨fun r lt => eventually_mem_nhdsWithin.mono fun ε (p : 0 < ε) => lt.trans_le ((lower (z.lt_of_ne (by rintro rfl; simp [NeZero.ne e] at lt))).trans
      (Robustness.Bridge.ultralimit_mono (.of_forall fun _ => mono (le_add_of_nonneg_right (smul_nonneg p.le (Z.nonneg _)))))), fun x lt => ?_⟩
    obtain ⟨r, -, l, u⟩ := ENNReal.lt_iff_exists_real_btwn.1 lt
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (((by fun_prop : Continuous fun ε : ℝ => (t + ε * C) ^ e).tendsto 0).eventually_lt_const (u := r)
      (by simpa using (ENNReal.ofReal_lt_ofReal_iff'.1 l).1))] with ε (p : 0 < ε) l
    refine lt_of_le_of_lt (ultralimit_le ((top.eventually (up _ (by positivity) r l)).mono fun i up => ?_)) u
    obtain ⟨j, le⟩ := wide (c.idx i)
    exact (Loom.le_rank _ h.cone.zero_mem).trans (up (max (c.idx i) j) _ (((Below.of_le le_rfl).add (le.smul p)).trans (.of_le (by
      rw [add_smul, mul_smul]; gcongr; exacts [holds.mono (le_max_left ..), holds.mono (le_max_right ..)]))))
  refine ⟨holds, ⟨(h.pull <| convex ·), by intros; trivial⟩, dense, copy, ⟨Widths.Seeds.grows ⟨one_pos, (volumes.lattices (ℓ := fun _ => Rk) ENNReal.ofReal_ne_top holds.nonneg runs ?_).1,
    fun i u m a _ => (B.lifted (w (k i))).emb_smul a u m, fun ε p => ⟨ε, p, .of_forall fun _ => le_rfl⟩, fun {a r} p z lt => ?_⟩ gen holds.le, fun _ => rfl, ?_⟩, volumes⟩
  · intro D D' s i m
    refine span_le (p := (span 𝚽ᵐᵒᵖ ((S (k i)).lat (D + D'))).comap ((B.lifted (w (k i))).whole.act s)).2 (image2_subset_iff.2 fun a j u l => subset_span
      ⟨_, Over.mul_mem_sections_add (Over.move_mem_sections_of_mem TestsBoundedBy.even (Over.move_mem_sections_of_mem TestsBoundedBy.even m)) j, u, l, ?_⟩)
    exact (congrArg (· • u) (map_mul (S (k i)).x ..)).trans (mul_smul ..)
  · obtain ⟨s, l, u⟩ := exists_between lt
    exact ((vol a p s).2 (by linarith)).imp fun _ low => (top.eventually low).mono fun _ => ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg z.le).2 l).trans_le
  refine B.hull.mono fun i hull q t A ε Λ fin p among => ?_
  have a := (hull t Λ p).trans ((w (k q)).hull ((Y.tower.finite ..).image _) p)
  have b := Whole.le_excess (S := (B.lifted (w (k q))).whole) (Λ := Λ) among
  rw [← image_comp X'.self.embed] at a
  refine (sub_le_iff_le_add'.2 (a.trans b)).trans (le_of_eq ?_)
  obtain ⟨γ, e⟩ := exists_move_on (TestsBoundedBy.even.trans TestsBoundedBy.odd) fin.countable
  change excess 𝚽 Λ ((S (k q)).x '' A) ∅ = excess 𝚽 Λ ((S (k q)).x '' _) ∅
  rw [← excess_copy γ, image_empty]
  simp only [image_image]
  exact congrArg (excess 𝚽 Λ · ∅) (image_congr fun a m => (map_smul ..).symm.trans (congrArg _ ((move_move' ..).trans (e a m)).symm))

end Holds

end FormsAsCovers.Summit.Far.Halves.Half
