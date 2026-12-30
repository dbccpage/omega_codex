import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SheetRelations.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.ComplementarySections

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Far.Halves.Kept
open Grand.Variety (emb late tens)
open Diagonal.Seeds (twice twice_mk)
open Diagonal.True (subset_field tensAll)
open Bridge (span₀)
open scoped Pointwise Grand.Volume

variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n}
  (D : Data X c) {E F u : P → ℝ} {s t : X.self.Fn} {S T : Set X.self.Fn} {x y : ℝ}

abbrev below := D.footed.ready.B.toFibration

def poles (i : D.ι) : D.outline.E →+ P → ℝ := (-AddMonoidHom.pi fun p => (D.χ (D.projectionDatum i p)).val).comp D.outline.E.subtype.toAddMonoidHom

theorem comes_nil : D.footed.Comes 0 := zero_smul ℝ D.footed.size ▸ D.footed.comes_size.smul le_rfl

theorem atMost_of (h : D.footed.Comes u) (le : E ≤ F + u) : D.slow.AtMost D.footed.size E F := let ⟨_, l⟩ := (h.sup D.comes_nil).exists_le
  Summit.Model.Negligible.of_le D.footed.size_nonneg (.of_nonneg (sub_nonneg.2 ((sup_le_sup_right (sub_le_iff_le_add'.2 le) _).trans l)))

theorem slight (h : D.footed.Comes u) : D.slow.Negligible D.footed.size u :=
  Summit.Model.Negligible.mono (D.atMost_of (F := 0) h (zero_add _).ge) ((sub_zero u).ge.trans (le_posPart _))

theorem isConvex_poles_and_embed_mem (i ψ) : IsConvex (D.poles i ψ) ∧ D.slow.self.embed (D.outline.x i ψ) ∈ D.slow.self.secs (D.poles i ψ) := by
  obtain ⟨m, φ, x, e : _ = D.poles i ψ⟩ := (D.charts_x i ψ).exists
  replace x := x 1
  simp only [one_smul] at x
  exact e ▸ x ▸ ⟨Divisors.unit_mem (D.slow.unit m φ), Far.Halves.scalar_mem (X := D.slow) φ⟩

def aside (E : P → ℝ) : AddSubmonoid X.self.Fn where
  carrier := {s | (∃ u, D.footed.Comes u ∧ s ∈ X.self.secs (E + u)) ∧ ∀ γ : Laurent.Sym, γ • s ∈ termsIn D.covered}
  zero_mem' := ⟨⟨0, D.comes_nil, zero_mem _⟩, fun _ => ⟨0, fun _ => zero_mem _, by simp⟩⟩
  add_mem' := fun ⟨⟨_, a, x⟩, p⟩ ⟨⟨_, b, y⟩, q⟩ => ⟨⟨_, a.sup b, add_mem (Compare.mem_sections_of_le₂ (add_le_add le_rfl le_sup_left) x) (Compare.mem_sections_of_le₂ (add_le_add le_rfl le_sup_right) y)⟩,
    fun γ => let ⟨z, i, e⟩ := p γ; let ⟨w, j, f⟩ := q γ; ⟨z + w, fun p => add_mem (i p) (j p), by rw [map_add, e, f, smul_add]⟩⟩

variable {D}

theorem aside_mono (le : E ≤ F) : D.aside E ≤ D.aside F := fun _ => .imp_left (.imp fun _ => .imp_right (Compare.mem_sections_of_le₂ (add_le_add le le_rfl) ·))

theorem aside_mul : s ∈ D.aside E → t ∈ D.aside F → s * t ∈ D.aside (E + F) := fun ⟨⟨_, a, x⟩, p⟩ ⟨⟨_, b, y⟩, q⟩ =>
  ⟨⟨_, a.add b, Compare.mem_sections_of_le₂ (add_add_add_comm ..).le (Summit.Model.Over.mul_mem_sections_add x y)⟩,
    fun γ => let ⟨z, i, e⟩ := p γ; let ⟨w, j, f⟩ := q γ; ⟨z * w, fun p => mul_mem (i p) (j p), by rw [map_mul, e, f, smul_mul']⟩⟩

theorem aside_shared (γ : Laurent.Sym) : s ∈ D.aside E → ∃ u, D.footed.Comes u ∧ γ • s ∈ D.shared (E + u) := fun ⟨⟨u, a, z, i, e⟩, p⟩ =>
  ⟨u, a, ⟨γ • z, X.self.hasSwaps.copy γ i, e ▸ (UltraPower.smul_mk ..).symm⟩, p γ⟩

theorem aside_move (J) (h : s ∈ D.aside E) : QuaternionForms.move J s ∈ D.aside E := let ⟨γ, e⟩ := QuaternionForms.exists_move_eq J s
  e ▸ ⟨(aside_shared γ h).imp fun _ => .imp_right (·.1), fun g => mul_smul g γ s ▸ h.2 _⟩

theorem mul_aside (a : S ⊆ D.aside E) (b : T ⊆ D.aside F) : S * T ⊆ D.aside (E + F) := mul_subset_iff.2 fun _ i _ j => aside_mul (a i) (b j)

theorem tens_aside (a : S ⊆ D.aside E) (b : T ⊆ D.aside F) : tens S T ⊆ D.aside (E + F) :=
  Variety.tens_subset.2 fun _ i _ j => aside_mul (aside_move _ (a i)) (aside_move _ (b j))

theorem faster : s ∈ D.slow.self.secs E → s ∈ X.self.secs E := fun ⟨z, i, e⟩ => ⟨z, D.same_ring z ▸ D.same.mem i, e⟩

theorem scalar_aside {a : X.F} (m : a ∈ D.covered) (fixed : ∀ γ : Laurent.Sym, γ • a = a) (h : D.footed.Comes u) (k : D.slow.self.embed a ∈ D.slow.self.secs F) (le : F ≤ E + u) :
    X.self.embed a ∈ D.aside E := ⟨⟨u, h, Compare.mem_sections_of_le₂ le (faster k)⟩, fun γ => by rw [← map_smul, fixed]; exact ⟨fun _ => a, fun _ => m, rfl⟩⟩

variable (D)

theorem base_scalars : X.self.embed '' range ((D.slow.chart D.below.stage).x <| D.below.exp ·) ⊆ D.aside 0 := image_subset_iff.2 <| range_subset_iff.2 fun ψ =>
  scalar_aside (D.lower_le (subset_field _ (.inr ⟨_, D.below.maps.x ψ⟩))) ((D.slow.chart _).smul_x · _) (D.grounds.chart ψ) (Far.Halves.scalar_mem (X := D.slow) _) (zero_add _).ge

theorem span_baseSections_subset : (Submodule.span D.slow.self.Cᵐᵒᵖ (baseSections D.below) : Set D.slow.self.Fn) ⊆ (D.aside 0 : Set X.self.Fn) := fun s m => by
  have terms {K : Type} [OpField K] (f : K →ₒ X.F) (h : ∀ a, f a ∈ D.covered) (a) (γ : Laurent.Sym) : γ • twice f a ∈ termsIn (X := X) D.covered :=
    let ⟨z, e⟩ := Summit.mk₂_surjective (γ • a); ⟨_, (h <| z ·), (twice_mk ..).symm.trans (e ▸ map_smul ..)⟩
  refine Submodule.span_induction (p := fun s _ => s ∈ D.aside 0) ?_ (zero_mem _) (fun _ _ _ _ => add_mem) (fun k s _ i => aside_mono (add_zero _).le (aside_mul i
    ⟨⟨0, D.comes_nil, Compare.mem_sections_of_le₂ (add_zero _).ge (Summit.Model.Over.emb_const_mem_sections (Y := X.self) k.unop)⟩,
      terms (emb X.k X.F) (fun a => D.lower_le (subset_field _ (.inr (D.footed.ready.B.const ⟨a, rfl⟩)))) k.unop⟩)) m
  rintro _ ⟨⟨a, rfl⟩, Q, poly, m⟩
  exact ⟨(D.chart_le poly).imp fun _ => .imp_right fun le => Compare.mem_sections_of_le₂ (le.trans (zero_add _).ge) (faster m), terms _ (fun a => D.lower_le (subset_field _ (.inr ⟨a, rfl⟩))) a⟩

variable {D} {A : D.P₀ → ℝ} (large : Diagonal.IsLarge A)
include large

theorem clears (pos : 0 < x) : D.outline.shape.Clears ({D.o}ᶜ : Finset _).toList (D.aside (x • D.others A) : Set X.self.Fn) := by
  have all (l : List D.ι) : tensAll (fun i => (D.aside (x • A ∘ D.projectionDatum i) : Set X.self.Fn)) l ⊆ D.aside (l.map (x • A ∘ D.projectionDatum ·)).sum := by
    induction l with
    | nil => exact one_subset.2 (D.base_scalars ⟨_, ⟨0, rfl⟩, by simp⟩)
    | cons i l h => exact (tens_aside h subset_rfl).trans (aside_mono (add_comm ..).le)
  have clears := D.outline.shape.clears (𝔉 := fun i => (D.aside (x • A ∘ D.projectionDatum i) : Set X.self.Fn)) (l := ({D.o}ᶜ : Finset _).toList) (fun _ z _ => D.outline.left z) fun i m ε z => by
    obtain ⟨t, le, t0⟩ := ((large.eventually_le D.second.isConvex_first).and (eventually_gt_atTop 0)).exists
    obtain ⟨η, p, small, thin⟩ := ((eventually_le_nhds (half_pos z)).and (eventually_le_nhds (div_pos pos t0))).exists_gt
    refine (D.systems i η p).imp fun δ => .imp_right fun h s => (h s).mono fun j h R mem tiny => ?_
    obtain ⟨N, system, e⟩ := h R mem tiny
    refine e ▸ Left.mono (X := X) (by linarith) (image_subset_iff.2 fun s k => ?_) (left_of_system (D.toSecond i).change.hom system)
    have cv := Divisors.smul_mem p.le D.second.isConvex_first
    replace le : η • D.second.first ≤ x • A := by have := large.nonneg; grw [le, smul_smul, (le_div_iff₀ t0).1 thin]
    refine ⟨⟨0, D.comes_nil, Compare.mem_sections_of_le₂ (fun _ => (le _).trans (add_zero _).ge) ((D.toSecond i).up_exact k)⟩, fun γ => ?_⟩
    obtain ⟨z, terms, e⟩ := up_mem_termsIn (D.toSecond i) (S := D.covered) (fun a => subset_field _ (D.lower_le (subset_field _ (.inr (D.footed.ready.B.const ⟨a, rfl⟩)))))
      (fun k => ((D.other_le i (by simpa using m)).2 k).mono fun _ h Q => (h Q).trans (subset_field _)) cv (Diagonal.smul_mem_sections₃ γ (s := s) (let ⟨_, i, e⟩ := k; e ▸ Diagonal.PartialClassEmbedding.fn_mem i))
    exact ⟨z, (Diagonal.True.field_le D.isSub subset_rfl <| terms ·), e.trans (map_smul ..)⟩
  refine fun ε z => (clears ε z).imp fun _ => .imp_right fun h s => (h s).mono fun _ h B a b R k => (h B a b R k).mono le_rfl
    ((tens_aside (mul_aside (E := 0) (image_subset_iff.2 fun b m => ?_) D.span_baseSections_subset) (all _)).trans (aside_mono (by simp [Finset.smul_sum])))
  obtain ⟨u, comes, k⟩ := D.low_mem b m
  exact scalar_aside (D.lower_le (subset_field _ (.inl m))) (D.outline.light b m).1 comes k (zero_add _).ge

omit large in
variable (D) in
def IsSpanned (E F : P → ℝ) : Prop := ∃ (Q : ℕ → _) (𝓜 : _), (∀ k, Monomials (X := D.slow) (Q k) 𝓜) ∧ 𝓜 ⊆ D.outline.shape.scalars D.o ∧
  D.slow.ExcessTendstoZero D.footed.size atTop (fun _ => E) Q ∧ X.self.embed '' 𝓜 ⊆ D.aside F

theorem isSpanned_one (rich : D.IsInscribed) (cv : IsConvex A) (pos : 0 ≤ x) (lt : x < y) {i} (ne : i ≠ D.o) : D.IsSpanned (x • A ∘ D.projectionDatum i) (y • A ∘ D.projectionDatum i) := by
  classical
  obtain ⟨t, t0, le⟩ := large
  obtain ⟨ε, -, mem, lim⟩ := exists_seq_strictAnti_tendsto' (div_pos (sub_pos.2 lt) t0)
  choose m Q poly near using fun k => rich.1 (Divisors.smul_mem pos cv) _ (mem k).1
  choose s inside eq using fun k => isPolytope_iff.1 (poly k)
  choose ψ comes using rich.2
  let C : Set D.outline.E := {ψ | ∃ u, D.footed.Comes u ∧ D.poles i ψ ≤ y • A ∘ D.projectionDatum i + u}
  have up : 0 ≤ A := Diagonal.IsLarge.nonneg ⟨t, t0, le⟩
  have hull : Convex ℚ C := fun φ ⟨u, a, p⟩ χ ⟨v, b, q⟩ α β z w sum => ⟨_, (a.smul (t := α) (mod_cast z)).add (b.smul (t := β) (mod_cast w)), by
    simp only [map_add, map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    grw [p, q]; obtain rfl := eq_sub_of_add_eq sum; exact le_of_eq (by push_cast; module)⟩
  refine ⟨fun k => span₀ (D.poles i) ((s k).image (ψ _)), D.outline.x i '' C, fun k => ?_, image_subset_iff.2 fun φ _ =>
    ⟨((D.outline.shape.le D.o).2 i).2 ne ⟨φ, rfl⟩, (D.outline.scalar i · φ)⟩, .trans (B := fun k p => Q k (D.total.val _ (D.projectionDatum i p))) ?_ (.of_eventually (.of_forall fun k => ?_)),
      image_subset_iff.2 (image_subset_iff.2 fun φ ⟨u, h, le⟩ => scalar_aside ((D.other_le i ne).1 φ) (D.outline.scalar i · φ) h (D.isConvex_poles_and_embed_mem i φ).2 le)⟩
  · simpa using monomials_span (X := D.slow) (D.outline.x i) (D.poles i) (D.isConvex_poles_and_embed_mem i · |>.1) (D.isConvex_poles_and_embed_mem i · |>.2) ((s k).image (ψ _)) zero_le_one hull <|
      insert_subset ⟨0, D.comes_nil, fun p => by simpa using mul_nonneg (pos.trans lt.le) (up (D.projectionDatum i p))⟩ <| Finset.forall_mem_image.2 fun φ j => ⟨_, comes _ φ i, fun p => by
        have a : D.total.val _ (D.projectionDatum i p) φ ≤ Q k (D.total.val _ (D.projectionDatum i p)) := inside k φ j _
        have b := mul_le_mul_of_nonneg_left (le (D.projectionDatum i p)) (mem k).1.le
        have e := mul_le_mul_of_nonneg_right ((lt_div_iff₀ t0).1 (mem k).2).le (up (D.projectionDatum i p))
        have f := (near k (D.projectionDatum i p)).1
        change _ ≤ y * A _ + |_ - D.poles i (ψ _ φ) p|
        simp only [Pi.smul_apply, smul_eq_mul] at b f; linarith [neg_abs_le (D.total.val _ (D.projectionDatum i p) φ - D.poles i (ψ _ φ) p)]⟩
  · refine (Summit.Model.ExcessTendstoZero.pull (Z := 0) (A := fun _ => x • A) (B := fun k => Q k ∘ D.total.val _) (fun U big => ?_) (D.toSlowerModels i)).base (D.slight D.comes_nil) le_rfl
      D.footed.size_nonneg
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall (mem · |>.1)⟩).eventually (big.eventually_near (Divisors.smul_mem pos cv))] with k h
    simpa only [smul_zero, add_zero, eventually_const] using (h _ (D.total.isConvex (poly k)) fun p => abs_sub_le_iff.2 ⟨(sub_le_comm.1 (near k p).1).trans (mul_le_mul_of_nonneg_left (D.total.le_weak p) (mem k).1.le),
      sub_le_iff_le_add'.2 (near k p).2⟩).2
  refine D.atMost_of (Finset.sum_induction (s := s k) _ D.footed.Comes (fun _ _ => .add) D.comes_nil fun φ _ => comes _ φ i) fun p => ?_
  obtain ⟨φ, j, e⟩ := eq k (D.total.val _ (D.projectionDatum i p))
  refine e.ge.trans ((sub_le_iff_le_add'.1 (le_abs_self (_ - D.poles i (ψ _ φ) p))).trans (add_le_add (vertex_le (D.poles i) (Finset.mem_image_of_mem _ j) p) ?_))
  rw [Finset.sum_apply]; exact Finset.single_le_sum (f := fun φ => |D.total.val _ (D.projectionDatum i p) φ - D.poles i (ψ _ φ) p|) (fun _ _ => abs_nonneg _) j

theorem isSpanned (rich : D.IsInscribed) (cv : IsConvex A) (pos : 0 ≤ x) (lt : x < y) : D.IsSpanned (x • D.others A) (y • D.others A) := by
  simpa only [Finset.smul_sum, Prod.fst_sum, Prod.snd_sum] using Finset.sum_induction (s := {D.o}ᶜ) (fun i => (x • A ∘ D.projectionDatum i, y • A ∘ D.projectionDatum i)) (fun e => D.IsSpanned e.1 e.2)
    (fun _ _ ⟨Q, 𝓜, a, b, e, f⟩ ⟨Q', 𝓜', a', b', e', f'⟩ => ⟨Q + Q', 𝓜 * 𝓜', fun k => (a k).add (a' k), Submonoid.mul_subset b b', e.add e', (image_mul X.self.embed).trans_subset (mul_aside f f')⟩)
    ⟨0, _, fun _ => by simpa using monomials_base D.below 0, range_subset_iff.2 fun φ => ⟨subset_field _ (.inl (.inl (D.below.le ⟨_, D.below.maps.x φ⟩))), ((D.slow.chart _).smul_x · _)⟩,
      (D.atMost_of D.comes_nil (add_zero 0).ge).late _, D.base_scalars⟩ fun i m => isSpanned_one large rich cv pos lt (by simpa using m)

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data
