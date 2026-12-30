import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.TowerDescent.MonomialSums
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.Atlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Basic

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

section

open FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology
open QuaternionForms hiding red ulim
open Grand.Volume (Exact vol ofMap single Monos counter)
open Grand.Variety (late familyProduct tens excess ev od below_familyProduct above_familyProduct)
open Grand.Variety.Cover (Tiny)
open Grand.Toric (points)
open Submodule (span)
open scoped Pointwise Grand.Volume

set_option maxHeartbeats 1000000 in
theorem exists_sums (𝓕 : Factor) {Q δ N} (dim : 𝓕.d ≠ 0) (q : IsPolytope Q) (z : 0 ≤ Q) (big : 0 < vol (𝓕.isUnits.numbers 𝓕.stable) Q) (below : 𝓕.monos.Below N (points Q)) (p : 0 < δ) :
    ∃ Ψ : Finset 𝓕.E, ↑Ψ ⊆ points Q ∧ ∀ᶠ m in late, ∃ R : Set _ × Set _, Tiny 𝓕.H δ R.1 ∧ Tiny 𝓕.H δ R.2 ∧ ∃ σ ∈ span (Op 𝓕.k.lin)ᵐᵒᵖ R.1, IsUnit σ ∧ ∃ (g : 𝔖) (y : Op 𝓕.F), ‖y‖ ≤ δ ∧
      ∀ s ∈ N m, ev s * od σ ∈ span (Op 𝓕.k.lin)ᵐᵒᵖ ((g • ·) '' tens ((fun ψ => ofMap (𝓕.u ψ m).rep.1) '' Ψ) R.2) ⊔ Variety.ideal _ y := by
  classical
  have mult {P W} := 𝓕.isUnits.hasMult 𝓕.stable (P := P) (W := W)
  obtain ⟨𝔏, -, reads, base⟩ := Variety.Cover.exists_terms 𝓕.stable fun Λ p => by
    simpa [Volume.vol, dim, p.le, p.ne'] using mult .zero (by simpa using Monos.Fills.one) Λ p
  have prod {δ} {R R' : Set (Op 𝓕.F)} : Tiny 𝓕.H (δ / 3) R → Tiny 𝓕.H (δ / 3) R' → Tiny 𝓕.H δ (tens R R') :=
    fun ⟨_, _, r, s, x, l⟩ ⟨_, _, r', s', x', l'⟩ => ⟨_, _, r.tens r', Variety.tens_mono s s', x.mul x', by linarith [𝓕.H.tilt_mul_le_two x x' zero_le_one]⟩
  have fills {W W' A B} (a : 𝓕.monos.Fills W A) (b : 𝓕.monos.Fills W' B) : 𝓕.monos.Fills (familyProduct W W') (A + B) := ⟨below_familyProduct a.1 b.1, above_familyProduct a.2 b.2⟩
  obtain ⟨X, f, w⟩ := 𝓕.isUnits.exists_fills 𝓕.stable q z
  obtain ⟨k, small, small'⟩ := ((Variety.tendsto_inv_nat.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually
    ((w.eventually_flow 𝓕.stable.scales one_pos (show 0 < δ / 3 by positivity)).and (w.eventually_flow 𝓕.stable.scales one_pos (show 0 < δ / 3 / 3 by positivity)))).exists
  have s0 : (0 : ℚ) < (2 ^ k)⁻¹ := by positivity
  obtain ⟨Z, r, o, f⟩ := f _ s0
  replace small := Variety.Cover.tiny_of_within (H := 𝓕.H) (𝒰 := late) (δ := δ / 3) r o (by simpa using small)
  replace small' := Variety.Cover.tiny_of_within (H := 𝓕.H) (𝒰 := late) (δ := δ / 3 / 3) r o (by simpa using small')
  rw [← Volume.points_smul s0] at f
  have poly := q.ratCast_smul s0.le
  have nonneg := smul_nonneg (Rat.cast_nonneg (K := ℝ).2 s0.le) z
  obtain ⟨Ψ, fin, tiles⟩ := Blur.True.exists_tiles poly nonneg k
  rw [smul_smul, ← Rat.cast_mul, mul_inv_cancel₀ (by positivity), Rat.cast_one, one_smul] at tiles
  replace big : 0 < vol (𝓕.isUnits.numbers 𝓕.stable) ((((2 ^ k)⁻¹ : ℚ) : ℝ) • Q) := by rw [Vol.vol_smul _ q]; positivity
  generalize (((2 ^ k)⁻¹ : ℚ) : ℝ) • Q = P at f poly nonneg tiles big
  lift Ψ to Finset 𝓕.E using fin
  refine ⟨Ψ, fun ψ m => tiles.le ⟨ψ, m, 0, fun G => by simpa using nonneg G, add_zero ψ⟩, ?_⟩
  obtain ⟨W, w, eW⟩ : ∃ W, 𝓕.monos.Fills W Ψ ∧ ∀ m, (W m : Set (Op 𝓕.F)) = (fun ψ => ofMap (𝓕.u ψ m).rep.1) '' Ψ :=
    ⟨_, Set.biUnion_of_singleton (Ψ : Set 𝓕.E) ▸ Monos.Fills.finsetSup (𝓜 := 𝓕.monos) (s := Ψ) fun ψ _ => .of_mono ⟨_, 𝓕.isUnits.agrees_rep ψ, rfl⟩, fun m => by
      ext; simp [Finset.sup_apply, eq_comm]⟩
  have all := fills .one (fills w (fills f f))
  rw [zero_add, ← add_assoc, tiles] at all
  have le := ((below_familyProduct below f.1).sub all.2).le
  rw [← Toric.points_add q poly] at all
  have one : (counter 𝓕.stable).tail Z (vol (𝓕.isUnits.numbers 𝓕.stable) P) = 1 := by simpa [big.ne'] using mult poly f _ big
  generalize vol (𝓕.isUnits.numbers 𝓕.stable) P = v at big one
  have third := div_pos p three_pos
  obtain ⟨m, lm⟩ := exists_nat_one_div_lt third
  obtain ⟨θ, θ0, lθ⟩ := exists_pos_mul_lt third (m + 1 + 1)
  obtain ⟨a, a0, large⟩ := exists_pos_lt_mul (mul_pos big θ0) (vol (𝓕.isUnits.numbers 𝓕.stable) (Q + P))
  have va := mul_pos big a0
  replace large := lt_of_mul_lt_mul_left (c := θ) (((mult (q.add poly) all _ va).trans_le (min_le_left ..)).trans_lt (by linarith)) va.le
  have near := (((reads (familyProduct 1 (familyProduct W (familyProduct Z Z)) ⊔ familyProduct N Z) va).const_mul (a + 1)).sub
    ((reads (familyProduct 1 (familyProduct W (familyProduct Z Z))) va).const_mul a)).eventually_lt_const (u := θ) (by grw [sup_comm, le _ va]; linarith)
  by_contra no
  obtain ⟨j, ⟨no, z, z', y, o'⟩, near, full⟩ := ((base (fun n P => _ ∧ _ ∧ _ ∧ Tiny 𝓕.H (δ / 3) P ∧ 1 ∈ P) fun Y B r o neg => (Ultrafilter.eventually_not.2 no).and <| small.and <| small'.and <|
    (Variety.Cover.tiny_of_within r o (neg _ third)).and (.of_forall fun n => Finset.one_subset.1 (o n))).and
    (near.and ((reads Z big).eventually_const_le ((sub_lt_self 1 third).trans_eq one.symm)))).exists
  have fin := Variety.finite_tens (Z j.n).finite_toSet j.P.finite_toSet
  have mem : 1 ∈ tens (Z j.n : Set (Op 𝓕.F)) j.P := by simpa using Variety.mul_mem_tens (Finset.mem_coe.2 (Finset.one_subset.1 (o j.n))) (Finset.mem_coe.2 o')
  have pos := mul_pos (Nat.cast_pos.2 j.pos) big
  obtain ⟨σ, i, u, g, b, nb, h⟩ := Variety.exists_unit_denominator (K := Op 𝓕.k.lin) (θ := θ) (N j.n).finite_toSet fin
    (Variety.finite_tens (familyProduct W (familyProduct Z Z) j.n).finite_toSet j.P.finite_toSet) pos (by
      rw [← Variety.one_tens, ← Variety.excess_assoc]
      exact (le_sub_iff_add_le.2 (Variety.excess_add_le pos a0 ..)).trans_lt (by simpa [Variety.union_tens, mul_assoc] using near)) m.succ_pos
  rw [Set.union_eq_left.2 (Set.one_subset.2 mem)] at i
  obtain ⟨γ, assoc⟩ := Variety.exists_assoc
  refine no ⟨(_, _), prod z y, prod (prod z' z') y, σ, i, u, g * γ⁻¹, b, by rw [one_div] at lm; push_cast at nb; linarith, fun s k => ?_⟩
  convert h s k using 3
  rw [← eW, Variety.coe_familyProduct, Variety.coe_familyProduct]
  generalize tens (Z j.n : Set (Op 𝓕.F)) (Z j.n) = A
  change _ '' tens _ (tens A j.P) = _
  simp only [Variety.tens_eq, Set.image_image2]
  refine (Set.image2_assoc fun _ _ _ => ?_).symm
  rw [mul_smul, smul_left_cancel_iff, eq_inv_smul_iff]; simp [assoc, mul_assoc]

end

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Set FormsAsCovers.Summit.Counted
open Toric (points)
open Submodule (span subset_span)
open scoped Pointwise Grand.Volume

variable {P P' : Type} {d : ℕ} [Divisors P'] {ε : ℝ}

theorem isSystem_cancel {X : Model P' d} {N : Set X.F} {σ D} (f : N.Finite) (u : 1 - ε ≤ ‖σ‖) (z : 0 ≤ ε) (h : X.IsSystem ε D (tens N {σ})) : X.IsSystem ε 0 {σ} → X.IsSystem (4 * ε) D N := by
  rintro ⟨-, τ, m, y, big, small, k⟩
  obtain ⟨β, sec, c, eq⟩ := True.mem_sup_ideal.1 (k _ ⟨σ, rfl, rfl⟩)
  obtain ⟨γ, e : ev _ = _⟩ := QuaternionForms.exists_move_eq TestsBoundedBy.even σ
  obtain ⟨g, half⟩ := Seeds.exists_halves (F := X.F) 1 γ
  obtain ⟨o, copy⟩ := exists_move_on TestsBoundedBy.even f.countable
  suffices X.IsSystem (4 * ε) D (ev '' N) from (this.copy o⁻¹).subset fun a m => ⟨_, ⟨a, m, rfl⟩, inv_smul_eq_iff.2 (copy a m)⟩
  have := f.to_subtype
  obtain ⟨T, count, lies⟩ := exists_lies (od τ, od β, fun a : N => X.self.embed (ev a))
  obtain ⟨ρ, i, off, w, large, tiny, h⟩ := (h.copy g).2.fresh ((h.copy g).1.image _).countable count
  have ap := off.apart lies disjoint_compl_left
  simp only [apart_prod] at ap
  obtain ⟨v, a, b, l⟩ := exists_gcd w (ρ * od y)
  obtain ⟨π, left, right⟩ := Seeds.exists_standard (f.image (X.self.embed <| ev ·)) (finite_singleton (ρ * od β))
    (forall_mem_image.2 fun s m _ e => e ▸ ((ap.2.2.symm.apply ⟨s, m⟩).symm.mul (by rw [map_ev]; exact (evenEmbedding_apart_oddEmbedding ..).symm)).symm)
  refine ⟨f.image _, Model.Over.IsCleared.weaken (U := ε • X.first + (0 + ε • X.first)) (V := D + ε • X.first + ε • X.first) le_rfl (fun p => ?_) (fun p => ?_) ⟨ρ * od β,
    Model.Over.mul_mem_sections_add i (Model.Over.move_mem_sections_of_mem _ sec), π • v, ?_, ?_, forall_mem_image.2 (forall_mem_image.2 fun s ms => ?_)⟩⟩
  iterate 2 simp; nlinarith [show 0 ≤ X.first p from X.first_nonneg p]
  · have := (norm_sub_norm_le ..).trans (eq ▸ rank_mul_le_left y c)
    rw [(evenEmbedding_apart_oddEmbedding ..).rank_mul, norm_hom, norm_hom, X.self.embed.rank_map] at this
    replace : 1 - 3 * ε ≤ ‖β‖ := by nlinarith [Laurent.rank_le_one σ, Laurent.rank_le_one τ]
    rw [ap.2.1.rank_mul, norm_hom]; nlinarith [Laurent.rank_le_one ρ, Laurent.rank_le_one β]
  · rw [rank_smul]; linarith [rank_mul_le_right ρ (od y), norm_hom od y]
  rw [← right _ rfl, ← left _ ⟨s, ms, rfl⟩, ← smul_mul']
  obtain ⟨t, mt, dvd⟩ := True.mem_sup_ideal.1 (h _ ⟨_, ⟨_, mul_mem_tens ms rfl, rfl⟩, rfl⟩)
  simp only [smul_mul', half, one_smul, ← e] at dvd
  refine Model.Over.IsCleared.copy_mem π (True.mem_sup_ideal.2 ⟨t * od (od τ), Model.Over.mul_mem_sections_add mt (Model.Over.move_mem_sections_of_mem _ (Model.Over.move_mem_sections_of_mem _ m)), ?_⟩)
  convert (((Dvd.intro _ a).trans dvd).mul_right (od (od τ))).sub ((Dvd.intro _ b).mul_right (od c * ev (X.self.embed s))) using 1
  rw [mul_assoc ρ (od y), ← mul_assoc (od y), ← map_mul od, ← eq, ← (commute_evenEmbedding_oddEmbedding ..).eq, (ap.2.2.symm.apply ⟨s, ms⟩).commute.left_comm]
  simp only [map_sub, map_mul, map_ev, map_oddEmbedding]; noncomm_ring

theorem tendsto_empty {α : Type} {l : Filter α} (X : Model P' d) (D) : Tendsto (fun _ => ∅) l (X.systems D) := Model.tendsto_systems.2 fun _ p => .of_forall fun _ =>
  let ⟨_, σ, m, y, a, b, _⟩ := True.Fibred.one_mem X _ (Model.eventually_isSystem 0 p); ⟨finite_empty, σ, m, y, a, b, by simp⟩

theorem tendsto_biUnion {α ι : Type} {l : Filter α} (X : Model P' d) {D} {s : Set ι} {A : ι → α → Set X.F} (f : s.Finite) (h : ∀ i ∈ s, Tendsto (A i) l (X.systems D)) :
    Tendsto (fun a => ⋃ i ∈ s, A i a) l (X.systems D) := by
  induction s, f using Finite.induction_on with
  | empty => simpa using tendsto_empty X D
  | insert _ _ ih => rw [forall_mem_insert] at h; simpa only [biUnion_insert] using Model.systems_union h.1 (ih h.2)

theorem tendsto_consts {α : Type} {l : Filter α} (X : Model P' d) {c : α → X.F} (h : ∀ a, c a ∈ range (emb X.k X.F)) : Tendsto (fun a => {c a}) l (X.systems 0) :=
  Model.systems_span (tendsto_const_pure.mono_right (True.Fibred.one_mem X)) (.of_forall fun m => ⟨finite_singleton _,
    singleton_subset_iff.2 ((h m).elim fun a e => Submodule.mem_span_singleton.2 ⟨.op a, (one_mul _).trans e⟩)⟩)

theorem mem_span_image {k K F G : Type} [OpField k] [OpField K] [OpField F] [OpField G] [Consts k F] [Consts K G] (φ : F →ₒ G) (const : ∀ c, φ (emb k F c) ∈ range (emb K G))
    {T z} (m : z ∈ span kᵐᵒᵖ T) : φ z ∈ span Kᵐᵒᵖ (φ '' T) :=
  Submodule.span_induction (fun _ i => subset_span (mem_image_of_mem _ i)) (by simp) (fun _ _ _ _ x y => map_add φ .. ▸ add_mem x y)
    (fun c z _ x => (const c.unop).elim fun a e => mem_of_eq_of_mem ((map_mul φ z _).trans (congrArg _ e.symm)) (Submodule.smul_mem _ (MulOpposite.op a) x)) m

variable [FormsAsCovers.Graph.Meets d P] (W : Counted P) (j : W.J)

abbrev factorHom : Op (W.𝓕 j).F →ₒ W.F := (emb (Op W.Ω) W.F).comp (W.𝓚.op j)

variable (P')

theorem eventually_tiny {𝒯 : Set (Set (Op (W.𝓕 j).F))} (c : 𝒯.Countable) : ∀ᶠ A in W.models, ∀ Y : A.Places P', ∀ V ∈ Y.model.systems 0, ∃ δ > 0, ∀ T ∈ 𝒯,
    Cover.Tiny (W.𝓕 j).H δ T → factorHom W j '' T ∈ V := (eventually_narrows W (c.image fun T => (0, ·) '' (W.𝓚.op j '' T))).mono fun _ narrows Y _ v =>
  let ⟨δ, p, h⟩ := (narrows 0).sections (Model.sections_le_systems (X := Y.model) (n := 0) (Q := 0) .zero v)
  ⟨δ / 2, half_pos p, fun T m t => mem_of_eq_of_mem ((image_comp (emb (Op W.Ω) W.F) (W.𝓚.op j) T).trans (Source.term_zero _).symm)
    (h _ ⟨T, m, rfl⟩ (by simp) (Source.thinFor_zero ((W.𝓚.tinySet_op p.le t).subset (subset_insert ..))))⟩

theorem eventually_unit {ψ a} (h : W.monos.Mono ψ a) : ∀ᶠ A in W.models, ∀ Y : A.Places P', Tendsto (fun i => {emb (Op W.Ω) W.F (a i)}) late (Y.model.systems (Y.val · ψ)) := by
  filter_upwards [W.eventually_mem ψ, eventually_quot h] with A mem quot Y
  obtain ⟨m, mem⟩ := mem.exists
  have x := ((A.piece m).chart.variety.mk_mem_iff.1 ((A.piece m).chart.variety.unit_mem (φ := ⟨ψ, mem⟩) fun _ => le_rfl)).mono_right
    (Model.sections_le_systems (X := Y.model) (n := m) (Q := fun G : Val (A.piece m).V => G ⟨ψ, mem⟩) (by fun_prop))
  have both := Model.systems_tens (X := Y.model) x ((quot m mem).mono_right (Model.sections_le_systems (X := Y.model) (n := m) (Q := 0) .zero))
  refine (Model.systems_of both (.of_forall fun i _ k => ?_)).mono_right (Model.systems_mono (add_zero _).le)
  obtain ⟨γ, e : od _ = _⟩ := exists_move_eq TestsBoundedBy.odd (emb (Op W.Ω) W.F (a i))
  refine (k.copy γ⁻¹).subset (singleton_subset_iff.2 ⟨_, mul_mem_tens (mem_singleton _) (mem_singleton _), inv_smul_eq_iff.2 (.trans ?_ e)⟩)
  refine (congrArg (ev · * _) ((A.piece m).x ⟨ψ, mem⟩)).trans ?_
  change ev (W.x ψ) * od (W.x (-ψ) * _) = _
  rw [map_mul, show ev (W.x ψ) = _ from W.scalars.scalar .., show od (W.x (-ψ)) = _ from W.scalars.scalar .., ← mul_assoc, ← AddChar.map_add_eq_mul]; simp

set_option maxHeartbeats 800000 in
theorem eventually_below (dim : (W.𝓕 j).d ≠ 0) (const : ∀ c, factorHom W j (emb (Op (W.𝓕 j).k.lin) _ c) ∈ range (emb W.K W.F)) {Q₀} (q₀ : IsPolytope Q₀) :
    ∃ R : Val W.E → ℝ, 0 ≤ R ∧ (∀ {A : W.Atlas} (Y : A.Places P'), IsConvex (R ∘ Y.val)) ∧ ∀ t > (0 : ℚ), ∀ N, (W.𝓕 j).monos.Below N (points ((t : ℝ) • Q₀)) →
      ∀ᶠ A in W.models, ∀ Y : A.Places P', Tendsto (fun m => factorHom W j '' N m) late (Y.model.systems ((t : ℝ) • R ∘ Y.val)) := by
  obtain ⟨Q, q, z, le, big⟩ : ∃ Q, IsPolytope Q ∧ 0 ≤ Q ∧ Q₀ ≤ Q ∧ 0 < Volume.vol (W.𝓕 j).numbers Q := ⟨_, (q₀.sup .zero).sup (W.R j).polytope, le_sup_of_le_left le_sup_right,
    le_sup_of_le_left le_sup_left, (W.R j).big.trans_le (Lower.vol_mono _ (W.R j).polytope ((q₀.sup .zero).sup (W.R j).polytope) le_sup_right)⟩
  refine ⟨Powers.lift j Q, fun _ => z _, fun Y => ?_, fun t pt N below => ?_⟩
  · obtain ⟨s, ne, rfl⟩ := q
    convert Finset.sup'_mem {u | IsConvex u} (fun _ a _ b => Divisors.sup_mem a b) s ne (fun ψ p => Y.val p (Pi.single j ψ)) fun ψ _ => Divisors.unit_mem (Y.unit _) using 0
    exact iff_of_eq (congrArg IsConvex (funext fun _ => by simp [Powers.lift]))
  choose Ψ sub sums using fun k : ℕ => exists_sums (W.𝓕 j) (N := N) dim (q.ratCast_smul pt.le) (smul_nonneg (by positivity) z) (by rw [Powers.Vol.vol_smul _ q]; positivity)
    (below.mono (Toric.points_mono (smul_le_smul_of_nonneg_left le (by positivity)))) (Nat.one_div_pos_of_nat (n := k))
  choose R sums using fun k => (sums k).choice
  filter_upwards [eventually_tiny P' W j ((countable_range fun p : ℕ × ℕ => (R p.1 p.2).1).union (countable_range fun p : ℕ × ℕ => (R p.1 p.2).2)),
    eventually_countable_forall.2 fun k => (Ψ k).eventually_all.2 fun ψ _ => eventually_unit P' W (W.𝓚.mono_op _ (j := j) ⟨_, (W.𝓕 j).isUnits.agrees_rep ψ, rfl⟩)]
    with A tiny quot Y
  refine (Model.tendsto_systems (X := Y.model)).2 fun ε p => ?_
  have pos : 0 < ε / 12 := by positivity
  obtain ⟨δ, pδ, tiny⟩ := tiny Y _ (Model.eventually_isSystem 0 pos)
  obtain ⟨k, small⟩ := exists_nat_one_div_lt (lt_min pδ pos)
  rw [lt_min_iff] at small
  have units : Tendsto (fun i => factorHom W j '' ((fun ψ => Volume.ofMap ((W.𝓕 j).u ψ i).rep.1) '' Ψ k)) late (Y.model.systems ((t : ℝ) • Powers.lift j Q ∘ Y.val)) := by
    simp only [image_image]
    simp only [image_eq_iUnion]
    exact tendsto_biUnion Y.model (Ψ k).finite_toSet fun ψ i => (quot k ψ i Y).mono_right (Model.systems_mono fun p => sub k i ((Y.val p).comp (AddMonoidHom.single (fun j => (W.𝓕 j).E) j)))
  filter_upwards [sums k, (Model.tendsto_systems (X := Y.model)).1 units _ pos] with i ⟨a, b, σ, den, unit, g, y, n, h⟩ units
  have up {T z} (m : z ∈ span (Op (W.𝓕 j).k.lin)ᵐᵒᵖ T) : factorHom W j z ∈ span W.Kᵐᵒᵖ (factorHom W j '' T) := mem_span_image _ const m
  refine (isSystem_cancel (X := Y.model) (σ := factorHom W j σ) ((N i).finite_toSet.image _) (by rw [isUnit_iff_rank.1 (unit.map (factorHom W j))]; linarith) (by positivity)
    (((units.tens (tiny _ (.inr ⟨(k, i), rfl⟩) (b.weaken small.1.le))).copy g).mono le_rfl (add_zero _).le |>.congr (finite_tens ((N i).finite_toSet.image _) (finite_singleton _))
      (((factorHom W j).rank_map y).trans_le (n.trans small.2.le)) (tens_subset.2 (forall_mem_image.2 fun s m _ (e : _ = _) => ?_)))
    ((Model.IsSystem.of_span (tiny _ (.inl ⟨(k, i), rfl⟩) (a.weaken small.1.le)) (finite_singleton _) (singleton_subset_iff.2 (up den))).mono (by linarith))).mono (by linarith)
  obtain ⟨c, k, dvd⟩ := True.mem_sup_ideal.1 (h s m)
  refine True.mem_sup_ideal.2 ⟨factorHom W j c, ?_, by simpa only [e, map_sub, map_mul, map_ev, map_oddEmbedding] using map_dvd (factorHom W j) dvd⟩
  rw [← image_tens, ← image_comm (map_smul (factorHom W j) g)]; exact up k

end FormsAsCovers.Summit.Diagonal.Layers
