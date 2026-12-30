import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.BaseEnlargement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ComposedGenerators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ThinDiagonals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.MonomialGeneration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.FamilyLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Main

noncomputable section

namespace FormsAsCovers.Summit

open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Limit Set Filter Topology Diagonal Seeds
open Grand.Variety hiding Term
open Submodule (span)
open scoped Pointwise

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} {X : Model P d} {X₀ : Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ} {u : P₀ → ℝ} {E : P → ℝ}

local notation "I" => ℕ × ℕ × ℕ

namespace Model.Hom

variable (f : X₀.Hom X pull)

abbrev up : X₀.self.Fn →ₒ X.self.Fn := twice f.change.hom

include f in
theorem pull_linear (u v : P₀ → ℝ) (t : ℝ) : pull (u + v) = pull u + pull v ∧ pull (t • u) = t • pull u := ⟨f.isPull.linear.map_add u v, f.isPull.linear.map_smul t u⟩

theorem tendsto_nearby (c : IsConvex u) : Tendsto (X.self.embed <| f.change.hom ·) ((X₀.systems u).comap singleton) (X.self.nearby (pull u)) := by
  have cv := f.isPull.convex c
  have first := f.isPull.convex X₀.isConvex_first
  refine Over.nearby_of_fractions cv fun U m V n ε p => ?_
  obtain ⟨w, m, n, w0 : 0 < w⟩ := ((Over.eventually_mem_nearby convex_zero first m).and ((Over.eventually_mem_nearby cv first n).and eventually_mem_nhdsWithin)).exists
  obtain ⟨⟨δ, δ0, m⟩, η, η0, n⟩ := And.intro ((Over.hasBasis_nearby _).mem_iff.1 m) ((Over.hasBasis_nearby _).mem_iff.1 n)
  rw [zero_add, ← (f.pull_linear _ u w).2] at m
  rw [← (f.pull_linear _ u w).2, ← (f.pull_linear _ _ w).1] at n
  have big := X₀.isBig_first.smul w0
  obtain ⟨⟨Q, a⟩, T, b⟩ := And.intro (X₀.exists_near c) (X₀.exists_near big.1)
  have pad {u Q} (q : X₀.Near u Q) : Tendsto (f.change.hom '' X₀.tailChartSectionSet Q ·) iteratedPairUltrafilter (X.systems (pull u)) := fun _ m =>
    Variety.eventually_pair_iff_eventually_eventually.2 (((f.near_pull q).eventually_sections m).mono fun n m => (f.maps n).tendsto_image (Q n) m)
  filter_upwards [tendsto_comap.eventually (systems_fraction a b big.3 p)] with x frac
  obtain ⟨i, ⟨σ, mem, v, γ, y, l, frac⟩, a, b⟩ := (frac.and ((tendsto_systems.1 (pad (a.add b)) η η0).and (tendsto_systems.1 (pad b) _ (half_pos δ0)))).exists
  have map {A s} (m : s ∈ span X₀.kᵐᵒᵖ A) : {f.change.hom s} ⊆ (span X.kᵐᵒᵖ (f.change.hom '' A) : Set X.F) :=
    singleton_subset_iff.2 (map_mem_span f.change.j.toRingHom f.change.hom.toRingHom.toAddMonoidHom (by simp [f.change.const]) m)
  obtain ⟨⟨β, k, e⟩, g, eq : ev x = _⟩ := And.intro (mem_share.1 (frac x rfl)) (QuaternionForms.exists_move_eq TestsBoundedBy.even x)
  obtain ⟨r, inv : g⁻¹ • od σ * r = 1⟩ := ((v.map od).map (MulSemiringAction.toRingHom _ X₀.F g⁻¹)).exists_right_inv
  refine ⟨X.self.embed (f.change.hom (g⁻¹ • od σ)), m ?_, X.self.embed (f.change.hom (g⁻¹ • β)), n ?_, X.self.embed (f.change.hom r), ?_, .inl ?_⟩
  · exact (((((b.union ((isSystem_one (half_pos δ0)).mono le_rfl (f.isPull.linear.map_zero.ge.trans (f.isPull.monotone big.2)))).of_span (finite_singleton _)
      (by simpa only [image_union, image_one, map_one] using! map mem)).move TestsBoundedBy.odd).copy g⁻¹).mono (add_halves δ).le).isNearly
      ⟨_, ⟨_, rfl, rfl⟩, by rw [map_smul, map_oddEmbedding]; rfl⟩
  · exact (((a.copy γ).of_span (finite_singleton _) (by simpa only [image_image, map_smul] using map k)).copy g⁻¹).isNearly ⟨_, rfl, (map_smul f.change.hom ..).symm⟩
  · rw [← map_mul X.self.embed, ← map_mul f.change.hom, inv]; simp [p.le]
  · rw [← map_mul X.self.embed, ← map_sub, ← map_mul f.change.hom, ← map_sub, OpHom.rank_map, OpHom.rank_map, ← mul_one x, ← inv, ← mul_assoc, ← sub_mul]
    grw [rank_mul_le_left, ← rank_smul g, smul_sub, smul_mul', smul_inv_smul, smul_inv_smul, ← eq, norm_le_of_dvd e, l]

theorem up_mem (c : IsConvex u) {s} (m : s ∈ secs X₀ u) : f.up s ∈ secs X (pull u) := by
  obtain ⟨s, rfl⟩ := mk₂_surjective s
  exact mem_of_eq_of_mem (twice_mk ..) ((mk_mem_secs' (f.isPull.convex c)).2 ((f.tendsto_nearby c).comp (tendsto_comap_iff.2 ((mk_mem_secs_iff_tendsto c).1 m))))

def pulled (A : (P₀ → ℝ) → Set X₀.self.Fn) (E : P → ℝ) : Set X.self.Fn := {s | ∃ u, IsConvex u ∧ pull u ≤ E ∧ ∃ t ∈ A u, f.up t = s}

def base : Base X where
  cone := ⟨⟨⟨pull '' {u | IsConvex u ∧ 0 ≤ u}, fun ⟨u, a, e⟩ ⟨v, b, k⟩ => ⟨u + v, ⟨Divisors.add_mem a.1 b.1, add_nonneg a.2 b.2⟩, by rw [(f.pull_linear u v 0).1, e, k]⟩⟩,
    0, ⟨convex_zero, le_rfl⟩, f.isPull.linear.map_zero⟩,
    fun t _ ⟨u, a, e⟩ => ⟨t.1 • u, ⟨Divisors.smul_mem t.2 a.1, smul_nonneg t.2 a.2⟩, (f.pull_linear u u t).2.trans (congrArg _ e)⟩⟩
  convex := fun ⟨_, c, e⟩ => e ▸ f.isPull.convex c.1
  secs := f.pulled (secs X₀ ·)
  le _ _ := fun ⟨_, c, l, _, m, e⟩ => e ▸ sections_mono₂ l (f.up_mem c m)
  one z := ⟨0, convex_zero, f.isPull.linear.map_zero.trans_le z, 1, one_mem_secs_of_nonneg le_rfl, map_one _⟩
  copy γ _ _ := fun ⟨u, c, l, _, m, e⟩ => ⟨u, c, l, _, smul_mem_sections₃ γ m, by rw [map_smul, e]⟩
  mul := fun ⟨u, c, l, _, m, e⟩ ⟨v, c', k, _, n, o⟩ =>
    ⟨_, Divisors.add_mem c c', (f.pull_linear u v 0).1.trans_le (add_le_add l k), _, mul_mem_sections₂ m n, by rw [map_mul, e, o]⟩

theorem mem_cone (c : IsConvex u) (z : 0 ≤ u) : pull u ∈ f.base.cone := ⟨u, ⟨c, z⟩, rfl⟩

def wide (n : ℕ) : Set (UltraPower X.F tripleUltrafilter) :=
  {s | ∃ z : I → X₀.F, Tendsto (fun q => ({z q} : Set X₀.F)) tripleUltrafilter (X₀.systems ((n : ℝ) • majorant)) ∧ .mk tripleUltrafilter (f.change.hom <| z ·) = s}

theorem exists_coordinates (c : IsConvex u) : ∃ (M : ℕ × ℕ → Set X₀.F) (t : Fin (d₀ + 1) → ℕ × ℕ → X₀.F), Tendsto M iteratedPairUltrafilter (X₀.systems u) ∧
    (∀ q, M q ⊆ range (X₀.chart q.1).x) ∧ (∀ i q, t i q ∈ span X₀.kᵐᵒᵖ (M q)) ∧
    Spans (exact X) 1 (range (f.up <| mk₂ <| t ·)) ((d₀ : ℝ) • pull u + pull u) ((d₀ : ℝ) • pull u) := by
  obtain ⟨Q, near⟩ := X₀.exists_near c
  obtain ⟨s, a, le, all⟩ := Transport.exists_toric near
  obtain ⟨y, chart, e⟩ := all (f.under X.self)
  let t (i) (q : ℕ × ℕ) : X₀.F := ∑ φ ∈ s q.1, (X₀.chart q.1).x φ * emb X₀.k _ (a i q.1 φ q.2)
  replace e (i) : (y i).1 = fun n => .mk late fun k => (f.under X.self).change.hom (t i (n, k)) := by
    simp only [e, t, Transport.toric_eq, map_sum (f.under X.self).change.hom, map_mul, (f.under X.self).change.const]
  have same (i) : f.up (mk₂ (t i)) = X.self.fn ((f.same X.self).ring (y i)) := by
    rw [e]; exact (twice_mk ..).trans (congrArg X.self.fn (funext fun n => (UltraPower.map_mk (.id X.F) _).symm))
  refine ⟨fun q => (X₀.chart q.1).x '' s q.1, t, fun _ m => Variety.eventually_pair_iff_eventually_eventually.2 ((near.eventually_sections m).mono fun n m => ?_), fun _ => image_subset_range ..,
    fun i q => Submodule.sum_mem _ fun φ m => Submodule.smul_mem _ (MulOpposite.op _) (Submodule.subset_span ⟨φ, m, rfl⟩), ?_⟩
  · exact ((Powers.tendsto_monomials (X := (X₀.chart n).variety.toPads) (D := Q n) (tendsto_const_pure.mono_right fun _ => (X₀.chart n).variety.one_mem_sections)
      (fun _ : ℕ => (s n).finite_toSet) fun _ => le n).congr fun _ => mul_one _) m
  rintro R r _ ⟨s, mem, rfl⟩
  obtain ⟨z, m, e⟩ := (f.same X.self).exists_sum chart r (s := s) (by rwa [succ_nsmul, add_comm, ← Nat.cast_smul_eq_nsmul ℝ])
  refine mem_products.2 ⟨(X.self.fn <| z ·), fun i => ⟨z i, by rw [add_comm, Nat.cast_smul_eq_nsmul]; exact m i, rfl⟩,
    .trans ?_ ((congrArg X.self.fn e).trans (one_mul _).symm)⟩
  exact .trans (Finset.sum_congr rfl fun i _ => (congrArg (· * _) (same i)).trans (map_mul X.self.fn ..).symm) (map_sum X.self.fn ..).symm

theorem generates {K : Type} [OpField K] {φ : K →ₒ X.F} {R} (const : range (emb X.k X.F) ⊆ range φ)
    (quot : ∀ n ψ, IsInSubringUpToUnit (φ.toRingHom.range.comap f.change.hom.toRingHom) ((X₀.chart n).x ψ)) (c : IsConvex u) (big : X₀.IsBig R) :
    (f.base.within (twice φ)).Generates (pull R) (pull u) ((d₀ : ℝ) • pull u + pull u) ((d₀ : ℝ) • pull u + pull R) := by
  obtain ⟨M, t, lim, scalar, mem, spans⟩ := f.exists_coordinates c
  obtain ⟨z, mz, inv, n, v, mv, cover⟩ := exists_sum_sections_eq_unit_mul (𝒰 := φ.toRingHom.range.comap f.change.hom.toRingHom) (fun c => const ⟨_, (f.change.const c).symm⟩)
    (fun γ a ⟨b, (e : φ b = f.change.hom a)⟩ => ⟨γ • b, show φ _ = f.change.hom _ by rw [map_smul, e, map_smul]⟩) c big lim fun i _ m => (scalar i m).elim fun ψ e => e ▸ quot _ ψ
  have cv := Divisors.smul_mem d₀.cast_nonneg (f.isPull.convex c)
  refine ⟨_, f.up_mem big.1 mz, inv.map _, range fun j => f.up (mk₂ (v j · |>.1)), range_subset_iff.2 fun j => ⟨⟨u, c, le_rfl, _, mv j, rfl⟩, ?_⟩, finite_range _, fun W w s m => ?_⟩
  · choose s e using (v j · |>.2)
    exact ⟨mk₂ s, (twice_mk ..).trans ((congrArg mk₂ (funext e)).trans (twice_mk f.change.hom (v j · |>.1)).symm)⟩
  obtain ⟨a, ma, e⟩ := mem_products.1 (spans.widen (finite_range _) (Divisors.add_mem cv (f.isPull.convex c)) cv w s m)
  choose b mb eq using fun i => cover _ (mem i)
  rw [← one_mul s, ← e]
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul f.up, ← eq]
  simp only [map_sum f.up, map_mul f.up, Finset.sum_mul, mul_assoc]
  exact sum_mem fun i _ => sum_mem fun j _ => AddSubmonoid.subset_closure (mul_mem_mul (mem_range_self j)
    (sections_mono₂ (le_of_eq (by abel)) (mul_mem_sections₂ (f.up_mem big.1 (mb i j)) (ma i))))

theorem isBased {z : I → X₀.F} {e : ℝ} (c : IsConvex u) (h : Tendsto (fun q => ({z q} : Set X₀.F)) tripleUltrafilter (X₀.systems u)) (le : pull u ≤ e • E) (deep : pull X₀.first ≤ E) :
    IsBased (f.pulled (X₀.self.secs ·)) E e (.mk tripleUltrafilter (f.change.hom <| z ·)) := by
  obtain ⟨x, k⟩ := exists_diagonal_choice_eventually (p := fun k q (x : X₀.self.Fn × X₀.self.Fn) => letI ε : ℝ := 1 / (k + 1)
      x.1 ∈ X₀.self.secs (ε • X₀.first) ∧ x.2 ∈ X₀.self.secs (u + ε • X₀.first) ∧ 1 - ε ≤ ‖x.1‖ ∧ ‖X₀.self.embed (z q) * x.1 - x.2‖ ≤ ε) fun j =>
    (tendsto_systems.1 h _ (Nat.one_div_pos_of_nat (n := j))).mono fun q h => let ⟨τ, a, β, b, large, near⟩ := h.isNearly rfl
    ⟨(X₀.self.fn τ, X₀.self.fn β), fun k l => have l := Nat.one_div_le_one_div (α := ℝ) l
      ⟨⟨τ, X₀.self.sec_le (first_mono X₀ l) a, rfl⟩, ⟨β, X₀.self.sec_le (add_le_add le_rfl (first_mono X₀ l)) b, rfl⟩, (sub_le_sub_left l 1).trans large, near.trans l⟩⟩
  refine ⟨fun q => f.up (x q).1, fun q => f.up (x q).2, fun θ p => ?_, isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (le_of_forall_sub_le fun ε p => ?_)), ?_⟩
  · obtain ⟨j, l⟩ := exists_nat_one_div_lt p
    have cv := convex_first X₀ (Nat.one_div_pos_of_nat (α := ℝ) (n := j)).le
    have small := (f.pull_linear _ u _).2.trans_le (smul_le_smul l.le deep (by positivity) ((f.isPull.linear.map_zero.ge.trans (f.isPull.monotone X₀.first_nonneg)).trans deep))
    exact (k j).mono fun q h => ⟨⟨_, cv, small, _, h.1, rfl⟩, _, Divisors.add_mem c cv, (f.pull_linear _ _ 0).1.trans_le ((add_le_add le small).trans (add_smul ..).ge), _, h.2.1, rfl⟩
  · obtain ⟨j, l⟩ := exists_nat_one_div_lt p
    exact ge_of_tendsto (tendsto_mk₃ _) ((k j).mono fun q h => by rw [OpHom.rank_map]; linarith [h.2.2.1])
  rw [wild_mk, ← map_mul]
  refine mk₃_eq_iff.2 (Metric.tendsto_nhds.2 fun ε p => ?_)
  obtain ⟨j, l⟩ := exists_nat_one_div_lt p
  filter_upwards [k j] with q h
  rw [dist_zero_right, norm_norm, Pi.mul_apply, ← show f.up (X₀.self.embed (z q)) = X.self.embed (f.change.hom (z q)) from twice_mk f.change.hom fun _ => z q, ← map_mul, ← map_sub,
    OpHom.rank_map]
  exact h.2.2.2.trans_lt l

theorem eventually_above (c : IsConvex u) {e : ℝ} (p : 0 < e) : ∀ᶠ E : f.base.cone in f.base.deep, pull u ≤ e • E.1 :=
  (f.base.eventually_le ⟨_, f.mem_cone (Divisors.sup_mem c convex_zero) le_sup_right⟩ p).mono fun _ => (f.isPull.monotone le_sup_left).trans

theorem up_exact {s} : s ∈ X₀.self.secs u → f.up s ∈ X.self.secs (pull u) := by
  rintro ⟨s, m, rfl⟩
  refine ⟨_, (f.same X.self).mem_sec (PartialClassEmbedding.ground_mem (Y := f.under X.self) m), .trans (congrArg X.self.fn (funext fun n => ?_)) (UltraPower.map_mk _ s).symm⟩
  obtain ⟨z, e⟩ := UltraPower.mk_surjective late (UltraPower.map late f.change.hom (s n))
  exact e.subst (motive := fun x => UltraPower.map late (.id X.F) x = x) (UltraPower.map_mk (.id X.F) z)

theorem spans (c : IsConvex u) {x} (pos : 0 < pull u x) : f.base.Spans (f.pulled (X₀.self.secs ·)) f.wide := by
  have deep := f.eventually_above X₀.isConvex_first one_pos
  simp only [one_smul] at deep
  refine ⟨deep.mono fun E deep e _ s ⟨u, c, l, t, m, eq⟩ => ?_, fun n e p => (deep.and (f.eventually_above (Pairing.convex_majorant n) p)).mono
    fun E l s ⟨z, h, eq⟩ => eq ▸ f.isBased (Pairing.convex_majorant n) h l.2 l.1,
    fun ⟨_, _, l, _, m, e⟩ => e ▸ Over.IsCleared.sections_le_of_le l (f.up_exact m), fun E => ⌊E.1 x / pull u x⌋₊, tendsto_atTop.2 fun n => ?_⟩
  · obtain ⟨z, rfl⟩ := mk₂_surjective t
    rw [← eq, twice_mk, raise_mk]; exact f.isBased c (((mk_mem_secs_iff_tendsto c).1 m).comp tendsto_outer) l deep
  · exact (f.eventually_above (Divisors.smul_mem n.cast_nonneg c) one_pos).mono fun E l => Nat.le_floor ((le_div_iff₀ pos).2 (by simpa [(f.pull_linear u u n).2] using l x))

end Model.Hom

namespace Diagonal.True.Fibred.Flows

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] {B : Fibred 𝓖 X ι} (Φ : B.Flows) (f : X₀.Hom X pull)

structure Footing : Prop where
  quot (m φ) : ∀ V ∈ X₀.systems 0, ∃ q : X₀.Fˣ, {q.1} ∈ V ∧ f.change.hom ((X₀.chart m).x φ * q) ∈ range (emb B.L X.F)
  cube : ∃ u, IsConvex u ∧ B.Z ≤ pull u
  maps : ∃ (j : B.Ω →ₒ X₀.F) (m e : _), (∀ a, f.change.hom (j a) = emb B.Ω X.F a) ∧ (∀ a, j (emb X.k _ a) ∈ range (emb X₀.k X₀.F)) ∧ B.chart.Maps (X₀.chart m) j e
  flow {t : ℚ} : 0 < t → ∃ φ, X₀.Scales X₀ φ id t ∧ ∀ a, Φ.hom t (f.change.hom a) = f.change.hom (φ a)

variable {Φ f} (h : Φ.Footing f)
include h

theorem Footing.chart : ∃ j : B.Ω →ₒ X₀.F, (∀ a, f.change.hom (j a) = emb B.Ω X.F a) ∧
    ∀ b : ℕ, ∃ u, IsConvex u ∧ Tendsto (j '' ·) (B.chart.variety.sections ((b : ℝ) • B.cube)) (X₀.systems u) := by
  obtain ⟨j, m, e, eq, const, maps⟩ := h.maps
  refine ⟨j, eq, fun b => ?_⟩
  have q : IsPolytope ((b : ℝ) • B.cube) := by simpa only [Rat.cast_natCast] using! (Lower.isPolytope_cube B.box).ratCast_smul b.cast_nonneg
  exact ⟨_, X₀.isConvex (n := m) (q.comp e), Far.Halves.sections_systems (X := X₀) (m := m) (f := e) (A := B.chart) const maps q⟩

theorem Footing.spans : f.base.Spans (f.pulled (X₀.self.secs ·)) f.wide := let ⟨_, c, l⟩ := h.cube; let ⟨x, p⟩ := B.exists_pos B.dim; f.spans c (p.trans_le (l x))

theorem Footing.isBase : Φ.IsBase f.base f.wide where
  cube := let ⟨_, c, l⟩ := h.cube; ⟨_, f.mem_cone (Divisors.sup_mem c convex_zero) le_sup_right, l.trans (f.isPull.monotone le_sup_left)⟩
  spans := forall_mem_image.2 fun u c _ p => Base.Generates.of_steps (B := f.base.within (twice (emb B.L X.F))) (n := d₀) (f.isPull.convex c.1)
    (f.isPull.linear.map_zero.ge.trans (f.isPull.monotone c.2)) (f.isPull.convex X₀.isConvex_first) p fun s a r b => by
      simpa only [fun u t => (f.pull_linear u u t).2] using f.generates (B.const.trans B.le)
        (fun m ψ => ⟨((X₀.chart m).smul_x · ψ), fun _ p => h.quot m ψ _ (Model.eventually_isSystem 0 p)⟩) (Divisors.smul_mem a.le c.1) (X₀.isBig_first.smul b)
  flow {t D s} p := by
    rintro ⟨u, c, l, s, m, rfl⟩
    obtain ⟨⟨φ, scales, e⟩, s, rfl⟩ := And.intro (h.flow p) (mk₂_surjective s)
    have cv := Divisors.smul_mem scales.pos.le c
    exact ⟨_, cv, (f.pull_linear u u t).2.trans_le (smul_le_smul_of_nonneg_left l scales.pos.le), _, twice_mem (scales.systems c cv fun _ => le_rfl) c cv m,
      by simp only [twice_mk, e]⟩
  wide {t} b p := by
    obtain ⟨⟨φ, scales, e⟩, j, same, chart⟩ := And.intro (h.flow p) h.chart
    obtain ⟨u, c, lim⟩ := chart b
    filter_upwards [Pairing.eventually_le_majorant (Divisors.smul_mem scales.pos.le c)]
    rintro n l _ ⟨z, k, rfl⟩
    exact ⟨(φ <| j <| z ·), by simpa [Function.comp_def] using ((scales.systems c (Pairing.convex_majorant n) l).comp lim).comp k, by simp only [UltraPower.map_mk, ← e, same]⟩

end Diagonal.True.Fibred.Flows

end FormsAsCovers.Summit
