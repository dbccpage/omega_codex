import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.ModelOutlines
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeFreeness

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Set Filter Topology Diagonal
open Grand.Variety (emb ev od late tens commute_evenEmbedding_oddEmbedding norm_hom)
open FormsAsCovers.Blur.ModuleRanks (Setup sections)
open Robustness.Bridge (span₀)
open FormsAsCovers.Summit.Diagonal.Seeds (twice twice_mk)
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {P P₀ ι I : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {ε η : ℝ} {𝔅 𝔅' : Set X.self.Fn} {N M : Set X.F}

local notation "𝔽" => X.self.Fn

namespace Steps
variable {l : Filter I} {A : I → Native X} {U : Bool → ∀ i, (A i).Sub} (h : Steps l A 𝔅 U)
include h

theorem of_span (sub : 𝔅' ⊆ span X.self.Cᵐᵒᵖ 𝔅) : Steps l A 𝔅' U := ⟨h.full, fun g _ m => Submodule.span_induction (h.out g) (.of_forall (by simp))
  (fun _ _ _ _ a b => (a.and b).mono fun _ k _ m => by simpa using add_mem (Submodule.mem_comap.1 (k.1 m)) (k.2 m))
  (fun c s _ a => a.mono fun i k _ m => by simpa [show c • s = s * emb X.self.C 𝔽 c.unop from rfl, smul_mul'] using k (h.full false i (g • c.unop) m)) (sub m)⟩

end Steps

theorem Left.of_under : True.Under X.k ε N M → Left η 𝔅 M → Left (ε + η) (span X.self.Cᵐᵒᵖ 𝔅 : Set 𝔽) N := by
  rintro ⟨σ, y, u, n, h⟩ ⟨τ, z, v, m, k⟩
  obtain ⟨w, first, second, small⟩ := exists_share X (τ * X.self.embed y) z
  refine ⟨τ * X.self.embed σ, w, v.mul (u.map _), small.trans (add_le_add ((OpField.rank_mul_le_right ..).trans (by simpa)) m), fun a i => ?_⟩
  obtain ⟨b, i, h⟩ := h a i
  suffices ∃ c ∈ span X.self.Cᵐᵒᵖ 𝔅, z ∣ τ * X.self.embed b - c from this.imp fun c => .imp_right fun k => by
    simpa [mul_sub, mul_assoc] using (first.trans (mul_dvd_mul_left τ (map_dvd X.self.embed h))).add (second.trans k)
  clear h
  induction i using Submodule.span_induction with
  | mem a m => exact (k a m).imp fun _ => .imp_left (subset_span ·)
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ x y =>
    obtain ⟨⟨a, i, x⟩, b, j, y⟩ := And.intro x y
    exact ⟨_, add_mem i j, by simpa only [map_add, mul_add, add_sub_add_comm] using x.add y⟩
  | smul k a _ x =>
    obtain ⟨b, i, x⟩ := x
    exact ⟨b * X.self.embed (emb X.k X.F k.unop), Robustness.Bridge.embed_emb (X := X) k.unop ▸ Submodule.smul_mem _ (MulOpposite.op _) i,
      (x.mul_right (X.self.embed (emb X.k X.F k.unop))).trans (dvd_of_eq (by rw [sub_mul, mul_assoc, ← map_mul]; rfl))⟩

theorem left_of_fresh (count : N.Countable) (copy : ∀ g : Laurent.Sym, ∀ b ∈ 𝔅, g • b ∈ 𝔅) {σ y : 𝔽} (unit : IsUnit σ) (small : ‖y‖ ≤ ε)
    (h : ∀ a ∈ N, ∃ b ∈ 𝔅, y ∣ ev (X.self.embed a) * od σ - b) : Left ε 𝔅 N := by
  obtain ⟨g, e⟩ := Variety.exists_move_on TestsBoundedBy.even (count.image X.self.embed)
  refine ⟨g⁻¹ • od σ, g⁻¹ • y, (unit.map od).map (MulSemiringAction.toRingHom _ _ _), by simpa, fun a m => ?_⟩
  obtain ⟨b, i, h⟩ := h a m
  rw [(commute_evenEmbedding_oddEmbedding ..).eq, show ev _ = _ from e _ ⟨a, m, rfl⟩] at h
  exact ⟨_, copy g⁻¹ b i, by simpa [smul_mul', smul_sub] using map_dvd (MulSemiringAction.toRingHom _ _ g⁻¹) h⟩

theorem left_of_system (f : X₀.F →ₒ X.F) {N} : X₀.IsSystem ε 0 N → Left (ε + ε) (twice f '' X₀.self.secs (ε • X₀.first)) (f '' N) := by
  rintro ⟨fin, σ, -, y, large, share, h⟩
  obtain ⟨x, -, rank⟩ := exists_idempotent X₀.self.C (sub_nonneg.2 (rank_le_one σ)) (sub_le_self _ (norm_nonneg _))
  obtain ⟨p, q, unit⟩ := exists_add X₀.self.C (x := σ) (y := emb X₀.self.C _ x) (by simp [rank])
  obtain ⟨w, first, second, small⟩ := exists_share X₀ y (od (emb X₀.self.C _ p * emb X₀.self.C _ x * emb X₀.self.C _ q))
  refine left_of_fresh (fin.image f).countable (fun g => forall_mem_image.2 fun b m => ⟨_, Model.Over.smul_mem_sections_of_mem g m, map_smul ..⟩)
    ((isUnit_iff_rank.2 (unit.trans (by simp [rank]))).map (twice f)) (((twice f).rank_map w).trans_le (small.trans (add_le_add share ((norm_hom ..).trans_le
      ((rank_mul_le_mid ..).trans (by simpa [rank, add_comm] using large)))))) (forall_mem_image.2 fun a m => ?_)
  obtain ⟨b, i, h⟩ := True.mem_sup_ideal.1 (h _ ⟨a, m, rfl⟩)
  refine ⟨_, ⟨b, zero_add (ε • X₀.first) ▸ i, rfl⟩, (map_dvd (twice f) ((first.trans h).add (second.mul_right (ev (X₀.self.embed a))))).trans (dvd_of_eq ?_)⟩
  rw [← (commute_evenEmbedding_oddEmbedding ..).eq, sub_add_eq_add_sub, ← mul_add, ← map_add, map_sub, map_mul, hom_ev, map_odd₂]
  rw [show twice f (X₀.self.embed a) = X.self.embed (f a) from twice_mk f fun _ => a]

section
variable (B : Fibration X)

def baseSections : Set 𝔽 := {s ∈ range (twice (emb B.Ω X.F)) | ∃ D, IsPolytope D ∧ s ∈ X.self.secs fun p => D ((X.val B.stage p).comp B.exp)}

theorem left_base (sub : N ⊆ range (emb B.Ω X.F)) (fin : N.Finite) (pos : 0 < ε) : Left ε (span X.self.Cᵐᵒᵖ (baseSections B) : Set 𝔽) N := by
  let f := emb B.Ω X.F
  have few := fin.preimage f.injective.injOn
  obtain ⟨D, poly, ratio⟩ := B.ratio few _ (half_pos pos)
  obtain ⟨i, ⟨σ, -, u, g, y, small, first⟩, ⟨τ, -, v, z, share, second⟩, pad⟩ := (ratio.and ((B.chart.variety.axioms.tendsto_pad (D + D)).eventually
    ((B.chart.variety.axioms.eventually_move (D + D) (t := (1 : ℚ)) (by simp) (half_pos pos)).and (B.chart.variety.eventually_finite _)))).exists
  have under : True.Under X.k (ε / 2) (f ⁻¹' N) (B.chart.variety.pad (D + D) i) := (True.under_move few.countable TestsBoundedBy.even).1.left (.right
    ⟨od σ, y, u.map od, small, forall_mem_image.2 fun a m => (commute_evenEmbedding_oddEmbedding a σ).eq ▸ True.mem_sup_ideal.1 (first a m)⟩ (True.under_smul_image pad.countable g))
  let lift := (UltraPower.diag late).comp (UltraPower.map late f)
  have degree := (poly.add poly).add (B.chart.polytope.ratCast_smul zero_le_one)
  refine add_halves ε ▸ Left.of_under (image_preimage_eq_of_subset sub ▸ under.map f.toRingHom fun a => ⟨a, (B.tower a).symm⟩) (left_of_fresh (pad.image f).countable
    (fun g _ => And.imp (fun ⟨a, e⟩ => ⟨g • a, e ▸ map_smul ..⟩) (.imp fun _ => .imp_right (Model.Over.smul_mem_sections_of_mem g))) (v.map lift) ((lift.rank_map z).trans_le share)
      (forall_mem_image.2 fun a m => ?_))
  obtain ⟨b, m, h⟩ := second a m
  have maps : (B.chart.map (.same _ B.tower)).Maps (X.chart B.stage) id B.exp := ⟨B.maps.x, by simpa using! B.maps.base⟩
  refine ⟨lift b, ⟨⟨.diag late b, UltraPower.map_diag ..⟩, _, degree, _, Model.Over.mem_of_chart (Y := X.self) (degree.comp B.exp) ?_, rfl⟩, ?_⟩
  · change UltraPower.map late f b ∈ _
    rw [← show UltraPower.map late (.id X.F) (UltraPower.map late f b) = UltraPower.map late f b by
      obtain ⟨b, rfl⟩ := UltraPower.mk_surjective late b; simp only [UltraPower.map_mk]; rfl]
    exact Powers.BaseChange.mem ((X.chart B.stage).change X.self.change) (X.chart B.stage).variety.axioms
      (maps.mem (Powers.BaseChange.mem (B.chart.change (.same _ B.tower)) B.chart.variety.axioms m))
  simpa only [map_sub, map_mul, hom_ev, map_odd₂, show lift (.diag late a) = X.self.embed (f a) from
    congrArg (UltraPower.diag late) (UltraPower.map_diag f a)] using map_dvd lift h

theorem Left.scalars {C : Set X.F} (central : ∀ m ∈ C, ∀ g : Laurent.Sym, g • m = m) (sub : N ⊆ C * M) : Left ε 𝔅 M → Left ε (X.self.embed '' C * 𝔅) N
  | ⟨τ, w, u, n, h⟩ => ⟨τ, w, u, n, fun _ m => by
    obtain ⟨c, i, a, j, rfl⟩ := sub m
    obtain ⟨b, j, h⟩ := h a j
    have (s : 𝔽) : Commute (X.self.embed c) s := (Apart.of_fixed fun g => (map_smul ..).symm.trans (congrArg _ (central c i g))).commute
    exact ⟨_, mul_mem_mul ⟨c, i, rfl⟩ j, (h.mul_right (X.self.embed c)).trans (dvd_of_eq (by rw [← (this _).eq, mul_sub, (this τ).left_comm, ← map_mul]))⟩⟩

theorem monomials_chart {m : ℕ} {E : Type} [AddCommGroup E] [Module ℚ E] (f : E →+ X.E m) (s : Finset E) {a : ℚ} (z : 0 ≤ a) {C : Set E} (hull : Convex ℚ C) (sub : insert 0 ↑s ⊆ C) :
    Monomials ((a : ℝ) • span₀ (fun ψ p => X.val m p (f ψ)) s) (((X.chart m).x <| f ·) '' (a • C)) :=
  monomials_span ((X.chart m).x.compAddMonoidHom f) (.pi fun p => (X.val m p).comp f) 
    (fun ψ => X.isConvex (show IsPolytope fun G : Val _ => G (f ψ) from isPolytope_iff.2 ⟨{f ψ}, by simp, by simp⟩)) (scalar_mem <| f ·) s z hull sub

theorem monomials_base (m : ℕ) : Monomials ((m : ℝ) • B.Z) (range ((X.chart B.stage).x <| B.exp ·)) := by
  have each (s) := (monomials_chart B.exp s m.cast_nonneg convex_univ (subset_univ _)).mono (image_subset_range ..)
  convert Finset.sum_induction (s := .univ) _ (fun D => Monomials D (range ((X.chart B.stage).x <| B.exp ·))) (fun _ _ a b => (a.add b).mono (by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩; exact ⟨a + b, by simp [AddChar.map_add_eq_mul]⟩)) (by simpa [span₀] using each ∅) fun i _ => each {B.box i} using 1
  ext; simp [Fibration.Z, span₀, Finset.mul_sum]

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem Outline.left [Fintype ι] {𝓖 : Setting L n} {B : True.Fibred 𝓖 X ι} (G : Outline B) (pos : 0 < ε) (sub : N ⊆ G.shape.base) (fin : N.Finite) :
    Left ε (X.self.embed '' G.low * (span X.self.Cᵐᵒᵖ (baseSections B.toFibration) : Set 𝔽)) N := by
  choose! c low a mem e using fun a (m : a ∈ N) => mem_mul.1 (sub m)
  exact (left_base B.toFibration (image_subset_iff.2 mem) (fin.image a) pos).scalars (C := G.low) (G.light · · |>.1) fun b m =>
    ⟨_, low b m, _, mem_image_of_mem a m, e b m⟩

theorem Shape.bounds [NeZero (2 * frank n - 2)] {c : Setup L n} (G : Shape ι X c.𝓖) (sub : ∀ ψ ∈ G.E, ψ.val ∈ c.V) {o} {o₀ : c.V} (v : G.E →+ P → ℝ) (cv : ∀ ψ, IsConvex (v ψ))
    (mem : ∀ ψ, X.self.embed (G.x o ψ) ∈ X.self.secs (v ψ)) {s : Finset G.E} (theta : ∀ ψ ∈ s, o₀.1 + ψ.1.val ∈ Blur.True.thetas n) {D : ℚ} (pos : 0 ≤ D) {κ : Type} {𝓗 : Filter κ}
    {H : κ → _} {Q Z 𝓜 𝓜₀} (convex : ∀ k, IsConvex (H k)) (other : Monomials Q 𝓜) (base : ∀ m : ℕ, Monomials ((m : ℝ) • Z) 𝓜₀) (central : 𝓜 ∪ 𝓜₀ ⊆ G.scalars o)
    (low : X.ExcessTendstoZero Z 𝓗 H (fun _ => (D : ℝ) • span₀ v s + Q)) (first : o₀.1 ∈ Blur.True.thetas n := by exact FormsAsCovers.Blur.Choice.mem ..) :
    G.Bounds sub o 𝓗 H D 𝓜 𝓜₀ o₀ := by
  refine ⟨convex, pos, central, _, _, low, base, .add ((monomials_span (G.x o) v cv mem s pos ((Blur.True.convex_thetas.translate_preimage_right o₀.1).linear_preimage
    (c.V.subtype ∘ₗ (into sub).toRatLinearMap)) (insert_subset (by simpa using first) theta)).mono (image_mono ?_)) other⟩
  rintro _ ⟨ψ, m, rfl⟩
  exact c.M.X.tower.scalar_mem (a := Blur.True.real fun _ => D) (c := fun _ => c.M.x _) (.of_forall fun _ => (Blur.True.approx_rat ..).symm ▸
    (c.M.scalars pos).ge ⟨_, ⟨o₀ + into sub ψ, m, by simp only [smul_add, map_rat_smul (into sub)]⟩, rfl⟩)

end FormsAsCovers.Summit.Far.Halves.Kept
