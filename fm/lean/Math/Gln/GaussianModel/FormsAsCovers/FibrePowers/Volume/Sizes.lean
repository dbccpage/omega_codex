import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Sequence
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.IntersectionNumbers

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Vol
open Grand.Volume (Exact vol Apt Rep single Monos)
open Grand.Variety (late familyProduct tens excess Ray Term HasPoints one_le_excess mul_excess_le ev od)
open Grand.Variety.Cover (Row)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {φ : Flow k}

def Smallness.Finer (𝓣 𝓣' : Smallness φ) : Prop := ∀ δ > 0, ∃ η > 0, ∀ X, 𝓣.Tiny η X → 𝓣'.Tiny δ X

theorem Smallness.Finer.negligible {𝓣 𝓣' : Smallness φ} (h : 𝓣.Finer 𝓣') {Z : ℕ → Sys Ω} (z : 𝓣.Negligible late Z) : 𝓣'.Negligible late Z :=
  fun δ p => let ⟨η, q, l⟩ := h δ p; Eventually.mono (z η q) fun _ => l _

variable [Complete Ω] [Products Ω] [Exact k] {J E E' : Type} [Fintype J] {𝓕 : J → Factor} [AddCommGroup E] [AddCommGroup E'] {δ s : ℝ} {d : ℕ}

local notation "K" => Op k.lin

theorem Smallness.Finer.sets {𝓣 𝓣' : Smallness φ} (h : 𝓣.Finer 𝓣') (p : 0 < δ) : ∃ η > 0, ∀ {R}, 𝓣.TinySet η R → 𝓣'.TinySet δ R :=
  (h δ p).imp fun _ => .imp_right fun l _ ⟨X, A, r, o, s, t⟩ => ⟨X, A, r, o, s, l X t⟩

def Vol.comap {𝓒 : Volume.Counter K (Op Ω) late} (𝓜 : Monos E' 𝓒) (f : E →+ E') : Monos E 𝓒 where
  Mono ψ := 𝓜.Mono (f ψ)
  exists_mono _ := 𝓜.exists_mono _
  mul a b := map_add f _ _ ▸ 𝓜.mul a b
  inv a := map_neg f _ ▸ 𝓜.inv a
  copy := 𝓜.copy
  zero a := 𝓜.zero (map_zero f ▸ a)

theorem Vol.fills_comap [Module ℚ E] [Module ℚ E'] {𝓒 : Volume.Counter K (Op Ω) late} {𝓜 : Monos E' 𝓒} {f : E →+ E'} {P V} (p : IsPolytope P) :
    (Vol.comap 𝓜 f).Fills V (points P) ↔ 𝓜.Fills V (points fun G => P (G.comp f)) := by
  rw [points_comp p]
  exact ⟨fun w => ⟨fun N M a h => w.1 N M a fun ψ m => h _ ⟨ψ, m, rfl⟩, Set.forall_mem_image.2 w.2⟩,
    fun w => ⟨fun N M a h => w.1 N M a (Set.forall_mem_image.2 h), fun ψ m => w.2 _ ⟨ψ, m, rfl⟩⟩⟩

omit [Complete Ω] in
theorem Vol.vol_comap (Y : Numbers E' d) (f : E →+ E') {P} (p : IsPolytope P) : vol (Y.comap f) P = vol Y fun G => P (G.comp f) := by
  simp [Volume.vol, Chow.map_of _ p.toric]

theorem Smallness.Stable.exists_terms {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {𝓣 : Smallness φ} {W} (𝓢 : 𝓣.Stable 𝒰 W)
    (zero : ∀ Λ > 0, 𝓢.counter.tail 1 Λ = 0) : ∃ 𝔏 : Ultrafilter (Term (Op Ω) I), Tendsto Term.κ 𝔏.toFilter atTop ∧
    (∀ (M : I → Finset (Op Ω)) {Λ : ℝ}, 0 < Λ → Tendsto (fun j => excess K (j.κ * Λ) (tens (M j.n : Set (Op Ω)) j.P) ∅) 𝔏.toFilter (𝓝 (𝓢.counter.tail M Λ))) ∧
    ∀ Φ : I → Finset (Op Ω) → Prop, (∀ (Y : I → Sys Ω) (Z : I → Finset (Op Ω)), (∀ n, Volume.Rep k (Y n) (Z n)) → 1 ≤ Z → 𝓣.Negligible 𝒰 Y → ∀ᶠ n in 𝒰, Φ n (Z n)) →
      ∀ᶠ j in 𝔏.toFilter, Φ j.n j.P := by
  classical
  choose Y κ Z r o neg reads using fun s : Finset (I → Finset (Op Ω)) => 𝓢.exists_base fun M : Option s => M.elim 1 (↑)
  have pos s := (reads s none).pos
  have top s : Tendsto (κ s) 𝒰 atTop := (atTop_basis_Ioi' 0).tendsto_right_iff.2 fun a p => by
    filter_upwards [((reads s none).tendsto (inv_pos.2 p)).eventually_lt_const ((zero _ (inv_pos.2 p)).trans_lt one_pos)] with n l
    exact not_le.1 fun h => l.not_ge (one_le_excess (by simpa using o s n) ((inv_mul_le_one₀ p).2 h))
  let ℱ : Filter (Term (Op Ω) I) := atTop.bind fun s => 𝒰.toFilter.map fun n => ⟨n, Z s n, ⌈κ s n⌉₊, Nat.ceil_pos.2 (pos s n)⟩
  have : ℱ.NeBot := ⟨fun e => by simpa only [ℱ, eventually_bind, eventually_map, eventually_const] using show ∀ᶠ _ in ℱ, False by simp [e]⟩
  have key {P : Term (Op Ω) I → Prop} (h : ∀ᶠ s in atTop, ∀ᶠ n in 𝒰, P ⟨n, Z s n, ⌈κ s n⌉₊, Nat.ceil_pos.2 (pos s n)⟩) : ∀ᶠ j in (Ultrafilter.of ℱ).toFilter, P j :=
    Ultrafilter.of_le ℱ h
  refine ⟨.of ℱ, fun _ m => key (.of_forall fun s => tendsto_nat_ceil_atTop.comp (top s) m), fun M Λ p _ m => key ((eventually_ge_atTop {M}).mono fun s l => ?_),
    fun Φ h => key (.of_forall fun s => h _ _ (r s) (o s) (neg s))⟩
  have h := reads s (some ⟨M, by simpa using l⟩)
  have t := (h.tendsto p).congr fun n => (h.apart.1 n).excess_tens.symm
  have u : Tendsto (fun n => κ s n / ⌈κ s n⌉₊) 𝒰 (𝓝 1) := by simpa using (tendsto_nat_ceil_div_atTop.comp (top s)).inv₀ one_ne_zero
  replace u := u.mul t
  rw [one_mul] at u
  refine u.squeeze (f := fun n => excess K (⌈κ s n⌉₊ * Λ) (tens (M n : Set (Op Ω)) (Z s n)) ∅) t (fun n => ?_) (fun n => ?_) m <;> simp only [mul_comm _ Λ]
  · rw [div_mul_eq_mul_div, div_le_iff₀' (by simpa using pos s n)]; exact mul_excess_le (pos s n) (Nat.le_ceil _) Λ
  · grw [← Nat.le_ceil]; rfl

theorem Vol.exists_rays {Y : ∀ j, ℕ → Sys (𝓕 j).F} (b : ∀ j, (𝓕 j).H.Bounded late (Y j)) (p : 0 < δ) (q : 0 < s) : ∃ e, ∃ C : ℕ, 0 < C ∧
    ∀ (𝓚 : Compositum 𝓕 φ) {X Z : ℕ → Sys Ω} {S : ℕ → Set (Op Ω)}, (∀ n, Row k (X n) (S n)) → Systems k late X → 𝓚.smallness.Negligible late Z →
      (∀ᶠ n in late, Sys.Covers k (δ / 2) (𝓚.family Y n * Z n) (X n)) →
        ∀ᶠ n in late, ∃ μ ≥ 1, ∃ R : Ray K (Op Ω) e μ δ, 𝓚.smallness.TinySet s R.prod ∧ excess K (C * μ) (tens (S n) R.prod) ∅ ≤ δ := by
  choose size b using b
  obtain ⟨s₀, big⟩ := Finite.exists_le size
  obtain ⟨T, t, e, C, pos, ray⟩ := hasRays 𝓕 (δ / 4) (by positivity) _ (half_pos q) (s₀ + 2 * 1)
  refine ⟨e, ⌈C⌉₊, by simpa, fun 𝓚 X Z S r x z c => ?_⟩
  obtain ⟨P, neg, under⟩ := 𝓚.exists_under z
  filter_upwards [eventually_all.2 fun j => ((b j T t).mono (big j)).mul ((neg j).within t.le one_pos) t.le, eventually_all.2 fun j => (b j T t).systems, x, c,
    under (δ / 4) (by positivity)] with n small y x c under
  obtain ⟨μ, l, L, V, v, one, rich, size, few⟩ := ray 𝓚 (Exact.rich k) ((Y · n) * (P · n)) small
  obtain ⟨R, S', row, sub⟩ := Variety.Cover.exists_ray_of_sys (L := L) (by positivity) (fun l => 𝓚.over_prod (v l)) (fun l h => by rw [one l h, map_one]) rich
  simp only [← map_pow, ← map_prod] at row
  have tiny := 𝓚.tiny_prod (half_pos q).le fun j => ⟨(size j).1, (size j).le zero_le_one⟩
  have o := 𝓚.smallness.over tiny
  refine ⟨μ, l, R.weaken (by linarith), (Smallness.TinySet.of_row tiny q.le row).subset sub, ?_⟩
  have le := (under.mul_right (𝓚.over_prod y)).trans (mul_comm _ (Z n) ▸ c) _ o (C * μ) (by positivity)
  rw [map_mul, map_mul, mul_comm (𝓚.prod (Y · n))] at few
  change excess K _ (tens _ R.prod) ∅ ≤ δ
  grw [← Nat.le_ceil, sub, ((r n).tens row).excess_eq (x.mul o) (by positivity), div_le_iff₀ (by positivity), le, Compositum.family, few]
  exact le_of_eq (by ring)

namespace Compositum
variable [DecidableEq J] (𝓚 : Compositum 𝓕 φ) {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R))

theorem exists_covers {Q X} (q : IsPolytope Q) (x : Holds (𝓚.monos 𝓢) X (points Q)) : ∃ Y : ∀ j, ℕ → Sys (𝓕 j).F, (∀ j, (𝓕 j).H.Bounded late (Y j)) ∧
    ∀ ε > 0, ∃ Z, 𝓚.smallness.Negligible late Z ∧ ∀ᶠ n in late, Sys.Covers k ε (𝓚.family Y n * Z n) (X n) := by
  obtain ⟨d, e⟩ := 𝓚.exists_nat 𝓢
  let P j := ((fun G => Q (G.comp (Pi.evalAddMonoidHom (fun j => (𝓕 j).E) j))) ⊔ 0 : Val (𝓕 j).E → ℝ) + (R j).Q
  have p j : IsPolytope (P j) := ((q.comp _).sup .zero).add (R j).polytope
  have ruler := IsPolytope.sum (s := .univ) fun j _ => isPolytope_lift (R j).polytope
  obtain ⟨Y, y, h⟩ := 𝓚.exists_family 𝓢 p fun j => add_nonneg le_sup_right (R j).nonneg
  obtain ⟨M, m, om, fm⟩ : Holds (𝓚.monos 𝓢) (𝓚.family Y) (points (∑ j, lift j (P j))) := by simpa using h 1 (by simp)
  obtain ⟨_, h⟩ := (𝓚.sized 𝓢 (𝓚.isRow R)).exists_fills ruler (Finset.sum_nonneg fun j _ _ => (R j).nonneg _)
  obtain ⟨V, -, ov, fv⟩ := h 1 one_pos
  rw [one_smul] at fv
  obtain ⟨N, r, o, f⟩ := x
  obtain ⟨g, a⟩ := Volume.exists_separatedFamilies_smul N (V ⊔ M)
  have mult := 𝓚.hasMult 𝓢 e (.sum fun j _ => isPolytope_lift (p j)) fm
  have pos := mult.nonneg.trans_lt (lt_add_one _)
  have le : Q ≤ ∑ j, lift j ((fun G => Q (G.comp (Pi.evalAddMonoidHom (fun j => (𝓕 j).E) j))) ⊔ 0) := fun G => by
    obtain ⟨ψ, e, l⟩ := q.exists_vertex G
    rw [← e, ← Finset.univ_sum_single ψ, map_sum, Finset.sum_apply]
    exact Finset.sum_le_sum fun j _ => le_sup_of_le_left (l ((G.comp (.single _ j)).comp (Pi.evalAddMonoidHom (fun j => (𝓕 j).E) j)))
  have sub := ((f.copy g).mul fv (Volume.separatedFamilies_sup_right.1 a).1).sub fm <| by
    rw [← Toric.points_add q ruler]; exact Toric.points_mono ((add_le_add le le_rfl).trans Finset.sum_add_distrib.ge)
  refine ⟨Y, fun j => (y j).2, fun ε z => let ⟨θ, z, h⟩ := 𝓢.exists_precision z
    h mult (𝓚.vol_ruler 𝓢 e ▸ 𝓚.hasMult 𝓢 e ruler fv) one_pos (Volume.one_le_copy o g) ov om a (fun n => (r n).copy _) m ?_⟩
  exact (mul_le_mul_of_nonneg_left (sub.le _ pos) pos.le).trans_lt (((mult _ pos).trans_le (min_le_left ..)).trans_lt (by simpa))

open Classical in
def units (f : E →+ ∀ j, (𝓕 j).E) : E → ℕ → Op Ω := Function.update (𝓚.unit ∘ f) 0 1

omit [DecidableEq J] in
theorem mono_units (f : E →+ ∀ j, (𝓕 j).E) (ψ) : (𝓚.monos 𝓢).Mono (f ψ) (𝓚.units f ψ) := by
  by_cases e : ψ = 0 <;> simp [units, e, 𝓚.mono_unit 𝓢, Monos.one]

theorem exists_sizes [Module ℚ E] [Module.Finite ℚ E] (e : 𝓢.D = d) (dim : 0 < d) (f : E →+ ∀ j, (𝓕 j).E) {G : Type} [OpField G] [Variety.Consts K G]
    [Variety.Consts (Op Ω) G] [HasPoints K G] {x : AddChar E G} (scalar : ∀ (g : Laurent.Sym) ψ, g • x ψ = x ψ) (adjoins : Variety.Adjoins K (Op Ω) x) :
    ∃ c : Variety.Cover (Vol.comap (𝓚.monos 𝓢) f) ((𝓚.numbers 𝓢 e).comap f), c.u = 𝓚.units f ∧ Receives (Op Ω) x c.x ∧
      (∀ Φ : ℕ → Finset (Op Ω) → Prop, (∀ (Y : ℕ → Sys Ω) (Z : ℕ → Finset (Op Ω)), (∀ n, Rep k (Y n) (Z n)) → 1 ≤ Z → 𝓚.smallness.Negligible late Y →
        ∀ᶠ n in late, Φ n (Z n)) → ∀ᶠ j in c.𝔏.toFilter, Φ j.n j.P) ∧
      ∀ 𝓣 : Smallness φ, 𝓣.Finer 𝓚.smallness → 𝓚.smallness.Finer 𝓣 → ∃ σ : c.Sizes, σ.Tiny = 𝓣.TinySet := by
  classical
  have S := 𝓚.sized 𝓢 (𝓚.isRow R)
  obtain ⟨𝔏, top, reads, base⟩ := 𝓢.exists_terms fun Λ p => by
    simpa [Volume.vol, dim.ne', p.le, p.ne'] using 𝓚.hasMult 𝓢 e .zero (by simpa using Monos.Fills.one) Λ p
  let c : Variety.Cover (Vol.comap (𝓚.monos 𝓢) f) ((𝓚.numbers 𝓢 e).comap f) := ⟨fun p w => vol_comap _ f p ▸ 𝓚.hasMult 𝓢 e (p.comp f) ((fills_comap p).1 w),
    fun p => ((𝓚.filled 𝓢 e).fill (p.comp f)).imp fun _ h => (fills_comap p).2 h.1, 𝔏, fun S m => base (fun n _ => n ∈ S) fun _ _ _ _ _ => m, reads,
    𝓚.units f, 𝓚.mono_units 𝓢 f, by simp [units], G, x, adjoins.tower, scalar, adjoins.free⟩
  refine ⟨c, rfl, .refl x, base, fun 𝓣 up down => ?_⟩
  have tiny {δ} (p : 0 < δ) : ∀ᶠ Z in 𝓢.counter.small, ∀ᶠ n in late, 𝓣.TinySet δ (Z n : Finset (Op Ω)) :=
    let ⟨_, q, l⟩ := down.sets p; (𝓢.eventually_tiny S.ruler q).mono fun _ h => h.mono fun _ => l
  refine ⟨⟨𝓣.TinySet, Smallness.TinySet.finite, fun g t l => (t.copy g).subset l, Smallness.TinySet.tens, fun W Λ ε p q => ?_, fun {s δ} fin m p => ?_, top,
    fun h => base _ fun Y Z r o neg => ?_, fun {H} p z => ?_, fun {Q δ s} p z d q => ?_⟩, rfl⟩
  · obtain ⟨δ, z, h⟩ := 𝓢.exists_tiny ((Vol.tendsto_small.1 tendsto_id).2 W Λ p ε q)
    refine (up.sets z).imp fun η => .imp_right fun l Z t => le_trans (𝓢.counter.tail_le_of_le p fun n => Finset.coe_subset.1 ?_) (h (1 ⊔ Z) le_sup_left
      (t.mono fun n ⟨X, A, r, o, s, t⟩ => l ⟨X, A, r, o, Finset.coe_subset.2 (Finset.union_subset (Finset.one_subset.2 o) s), t⟩))
    simp only [Pi.sup_apply, Finset.sup_eq_union, Finset.coe_union, Variety.coe_familyProduct, id, Variety.union_tens, subset_rfl]
  · suffices ∃ Z : ℕ → ℕ → Finset (Op Ω), Tendsto Z late 𝓢.counter.small ∧ ∀ m n, ∀ p ∈ s, ev (c.u p.1 n) * od (p.2 m) ∈ Z m n from
      let ⟨Z, lim, l⟩ := this; (lim.eventually (tiny p)).mono fun m h => h.mono fun n => .subset (Set.image_subset_iff.2 (l m n))
    induction s, fin using Set.Finite.induction_on with
    | empty => exact ⟨_, small_one, by simp⟩
    | @insert p s _ _ ih =>
      obtain ⟨Z, lim, l⟩ := ih fun _ i => m _ (.inr i)
      have u := Variety.mono_move (c.mono p.1) TestsBoundedBy.even
      have v := Variety.mono_move (m p (.inl rfl)) TestsBoundedBy.odd
      have one := Vol.Agree.trans (add_neg_cancel p.1 ▸ (Vol.comap (𝓚.monos 𝓢) f).mul u v : (Vol.comap (𝓚.monos 𝓢) f).Mono 0 _) (.symm (Vol.comap (𝓚.monos 𝓢) f).one)
      obtain ⟨b, null, eq⟩ := ((Vol.Agree.trans v (.symm v)).3.mul_left fun _ n => ev (c.u p.1 n)).trans one.2
      obtain rfl := (one_mul b).symm.trans eq
      exact ⟨_, small_sup null.2 lim, fun i n => Set.forall_mem_insert.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)),
        fun p m => Finset.mem_union_right _ (l i n p m)⟩⟩
  · have lim := 𝓢.tendsto_small (l := pure ()) (fun _ => r) (fun _ => o) neg
    exact h Z (Monos.Fills.one.1.of_sub (.of_small (lim.frequently (.of_forall fun _ => ⟨1, .one, .of_le (by simp)⟩)))) fun δ p => lim.eventually (tiny p)
  · obtain ⟨X, x⟩ := S.exists_fills (p.comp f) fun _ => z _
    choose W r o w using fun m : ℕ => x (m + 1)⁻¹ (by positivity)
    refine ⟨W, fun m => (fills_comap (p.smul (by positivity))).2 ?_, fun δ q => (S.tendsto_small (t := fun m => (m + 1)⁻¹)
      (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)) (p.comp f) o fun m => (w m).1).eventually (tiny q)⟩
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact (Volume.points_smul (t := (m + 1)⁻¹) (by positivity) fun G => H (G.comp f)).symm ▸ w m
  obtain ⟨X, x⟩ := S.exists_fills (p.comp f) fun _ => z _
  replace x : Holds (𝓚.monos 𝓢) X (points fun G => Q (G.comp f)) := by simpa using x 1 one_pos
  obtain ⟨Y, b, h⟩ := 𝓚.exists_covers 𝓢 (p.comp f) x
  obtain ⟨Z, neg, covers⟩ := h _ (half_pos d)
  obtain ⟨W, r, o, w⟩ := x
  obtain ⟨η, q, l⟩ := down.sets q
  obtain ⟨e, C, pos, ray⟩ := exists_rays (φ := φ) b d q
  refine ⟨W, (fills_comap p).2 w, e, C, by simpa, base (fun n P => ∃ μ ≥ 1, ∃ R : Ray K (Op Ω) e μ δ, 𝓣.TinySet s R.prod ∧
    excess K (C * μ) (tens (tens (W n) P) R.prod) ∅ ≤ δ) fun B P r' o' neg' => ?_⟩
  have o'' n := (r' n).over (Finset.one_subset.1 (o' n))
  exact (ray 𝓚 (fun n => (Row.of_rep (r n) (o n)).tens (.of_rep (r' n) (o' n))) (.of_forall fun n => ((r n).over (Finset.one_subset.1 (o n))).mul (o'' n)) (neg.mul neg')
    (covers.mono fun n h => by simpa only [Pi.mul_apply, mul_assoc] using h.mul_right (o'' n))).mono fun n ⟨μ, z, R, t, few⟩ => ⟨μ, z, R, l t, few⟩

end Compositum
end FormsAsCovers.Powers
