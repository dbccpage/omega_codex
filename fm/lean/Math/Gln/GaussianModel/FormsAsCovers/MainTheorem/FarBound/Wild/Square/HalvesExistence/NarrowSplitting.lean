import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.MonomialCombinations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.PolytopeLimits

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Model
open Diagonal.True (Under mem_sup_ideal under_move under_of_span)
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {P α ι : Type} [Divisors P] {d : ℕ} (X : Model P d) (L : Type) [OpField L] [Consts L X.F]

def Splits (𝓕 : Filter (Set X.F)) : Prop :=
  ∀ U ∈ 𝓕, ∀ ε > 0, ∀ᶠ V in X.systems 0, ∃ N ∈ U, ∃ M ⊆ range (emb L X.F), X.IsSystem ε 0 M ∧ Under X.k ε V (tens M N)

variable {X}

def Kind.Within (K : Kind X) : Prop := ∀ ⦃a u⦄, K.Is a u → ∀ ε > 0, ∃ r : X.Fˣ, X.IsSystem ε 0 {r.1} ∧ a * r ∈ range (emb L X.F)

variable {L} {K : Kind X} {𝓕 𝓖 𝓗 : Filter (Set X.F)} {U W : Set (Set X.F)} {ε : ℝ} {D : P → ℝ} {E : ι → P → ℝ} {Q : ∀ n, Val (X.E n) → ℝ}

theorem tens_range {A B : Set X.F} (a : A ⊆ range (emb L X.F)) (b : B ⊆ range (emb L X.F)) : tens A B ⊆ range (emb L X.F) :=
  tens_subset.2 fun _ i _ j => let ⟨x, e⟩ := a i; let ⟨y, f⟩ := b j; ⟨ev x * od y, by simp [e, f]⟩

namespace Splits

variable (h : Splits X L 𝓕) (fin : ∀ᶠ N in 𝓕, Set.Finite N)
include h fin

theorem insert (m : U ∈ 𝓕) (p : 0 < ε) : ∃ δ > 0, ∀ V, X.IsSystem δ 0 V → ∀ (J : Type) [Finite J], ∃ η > 0, ∀ u : J → X.Fˣ, (∀ j, X.IsSystem η 0 {(u j).1}) →
    ∃ N ∈ U, ∃ M ⊆ range (emb L X.F), X.IsSystem ε 0 M ∧ HasCommonDenominator X.k (ε + ε) (fun _ => V) fun j => tens (tens {(u j).1} M) (od '' N) := by
  obtain ⟨θ, z, h⟩ := (hasBasis_systems 0).eventually_iff.1 (h _ (inter_mem m fin) ε p)
  obtain ⟨δ, z, l⟩ := exists_pos_mul_lt (lt_min z p) 2
  rw [lt_min_iff] at l
  refine ⟨δ, z, fun V v J _ => (exists_insert J X z).imp fun η => .imp_right fun k u small => ?_⟩
  obtain ⟨R, r, k⟩ := k u small
  obtain ⟨N, ⟨m, f : N.Finite⟩, M, sub, sys, h⟩ := h ((r.tens v).mono (by linarith) (add_zero 0).le)
  obtain ⟨g, e⟩ := exists_assoc
  replace e (a b c : X.F) : g • (ev (ev a * od b) * od c) = ev a * od (ev b * od c) := by simp only [map_mul, smul_mul', e, mul_assoc]
  exact ⟨N, m, M, sub, sys, (((((HasCommonDenominator.of (one_tens (T := V) ▸ (under_move (k := X.k) v.1.countable odd).1)).trans (k.tens (.refl fun _ => V))).trans
    (.copy (B := fun j => tens {(u j).1} (tens R V)) (fun _ => finite_tens (finite_tens (finite_singleton _) r.1) v.1) g fun _ => forall_tens.2 (forall_tens.2 fun a i b j c k =>
      e a b c ▸ mul_mem_tens i (mul_mem_tens j k)))).trans ((HasCommonDenominator.refl _).tens (.of (h.trans ((under_of_span subset_span).tens (under_move f.countable odd).1))))).trans
    (.copy (fun _ => finite_tens (finite_singleton _) (finite_tens sys.1 (f.image _))) g⁻¹ fun _ => forall_tens.2 fun a i => forall_tens.2 fun b j c k => by
      rw [← e, inv_smul_smul]; exact mul_mem_tens (mul_mem_tens i j) k)).mono (by linarith)⟩

variable [Finite ι] (within : K.Within L) (q : X.Near D Q) (e : ∀ i, E i ∈ K.cone)
include within q e

theorem eventually_mixed (first : ∀ᶠ n in late, ∀ Ψ ⊆ Toric.points (Q n), Ψ.Finite → (X.chart n).x '' Ψ ∈ W) (m : U ∈ 𝓕) {l : Filter α} {z : ι → α → X.F}
    (t : ∀ i, Tendsto (fun p => ({z i p} : Set X.F)) l (X.systems (D + E i))) (pos : 0 < ε) :
    ∀ᶠ p in l, ∃ C ∈ W, ∃ N ∈ U, ∃ d, IsUnit d ∧ ∀ i, ∃ M ⊆ range (emb L X.F), X.IsSystem ε (E i) M ∧ ∃ β ∈ span X.kᵐᵒᵖ (tens M (tens C N)), ‖d * z i p - β‖ ≤ ε := by
  obtain ⟨ε, p, rfl⟩ : ∃ δ > 0, ε = δ + δ + δ := ⟨ε / 3, by positivity, by ring⟩
  obtain ⟨δ, δ0, h⟩ := h.insert fin m p
  obtain ⟨η, η0, union⟩ := exists_union ι X δ0
  choose R r has using e
  choose θ θ0 scalars using fun i => exists_scalars (X := X) (r i).1 p
  filter_upwards [eventually_all.2 fun i => (t i).eventually (eventually_expands (q.add (r i)) (lt_min η0 p))] with t k
  obtain ⟨n, first, k, near⟩ := (first.and ((eventually_all.2 k).and (eventually_all.2 fun i => (r i).3 _ (θ0 i)))).exists
  simp only [mem_singleton_iff, forall_eq] at k
  choose Ψ sub f V v s mem close using k
  have := fun i => (f i).to_subtype
  choose a ma b mb e using fun j : Σ i, Ψ i => Set.mem_add.1 ((Toric.points_add (q.2 n) ((r j.1).2 n)).le (sub _ j.2.2))
  obtain ⟨γ, γ0, h⟩ := h _ (union V fun i => (v i).mono (min_le_left ..)) (Σ i, Ψ i)
  obtain ⟨κ, κ0, union⟩ := exists_union (Σ i, Ψ i) X p
  choose u narrow base using fun j => within ((has j.1 n).is (mb j)) _ (lt_min γ0 κ0)
  obtain ⟨N, m, M, low, sys, d, w, unit, small, h⟩ := h u fun j => (narrow j).mono (min_le_left ..)
  have apart (ψ s) : (X.chart n).x ψ ⫫ (s : X.F) := .of_fixed ((X.chart n).smul_x · ψ)
  refine ⟨_, first _ (range_subset_iff.2 ma) (finite_range a), N, m, d, unit, fun i => ⟨_, tens_range (range_subset_iff.2 fun ψ => base ⟨i, ψ⟩) low,
    ?_, ?_⟩⟩
  · have one := scalars i n (range fun ψ => b ⟨i, ψ⟩) (finite_range _) (forall_mem_range.2 fun ψ p => le_trans (mb ⟨i, ψ⟩ (X.val n p)) (sub_le_iff_le_add'.1 (le_of_abs_le (near i p))))
    replace one := one.mul (union _ fun j => (narrow j).mono (min_le_right ..)) (forall_mem_image.2 fun ψ _ s _ => apart ψ s)
    exact ((one.subset (range_subset_iff.2 fun ψ => mul_mem_mul ⟨_, ⟨ψ, rfl⟩, rfl⟩ (mem_iUnion_of_mem ⟨i, ψ⟩ rfl))).tens sys).mono le_rfl (by simp)
  refine (mem_sup_ideal.1 (span_le (p := (span X.kᵐᵒᵖ _ ⊔ ideal X.k w).comap (lmul X.k d)) |>.2 ?_ (mem i))).imp fun β => .imp_right fun ⟨y, (k : d * _ - _ = _)⟩ => ?_
  · rintro _ ⟨_, ⟨ψ, o, rfl⟩, v, m, rfl⟩
    let j : Σ i, Ψ i := ⟨i, ψ, o⟩
    obtain ⟨β, m, k⟩ := h j v (mem_iUnion_of_mem i m)
    refine mem_sup_ideal.2 ⟨_, Submodule.span_mono (image_subset_iff.2 (forall_tens.2 (forall_tens.2 ?_))) (Diagonal.Seeds.mul_mem_span ((X.chart n).x ψ) m),
      (k.mul_right ((X.chart n).x ψ)).trans (dvd_of_eq (by rw [← (apart ..).commute.eq, mul_sub, (apart ψ d).commute.left_comm]; rfl))⟩
    rintro _ rfl x mx _ ⟨y, my, rfl⟩
    have fix (J ψ) : moveHom J ((X.chart n).x ψ) = (X.chart n).x ψ := let ⟨g, e⟩ := exists_move_eq J ((X.chart n).x ψ); e.trans ((X.chart n).smul_x g ψ)
    refine mem_of_eq_of_mem (s := tens _ _) ?_ (mul_mem_tens (mul_mem_tens ⟨j.2, rfl⟩ mx) (mul_mem_tens ⟨_, ⟨j, rfl⟩, rfl⟩ my))
    show (X.chart n).x j.2 * _ = _
    simp only [← e j, AddChar.map_add_eq_mul, map_mul, ev, od, fix, mul_assoc, ← (apart (a j) (moveHom _ _)).commute.left_comm]
    exact (apart ..).commute.left_comm _
  grw [norm_sub_le_norm_sub_add_norm_sub _ (d * s i), k, ← mul_sub, rank_mul_le_right d, rank_mul_le_left w, close, small, min_le_right, add_assoc]

theorem exists_mixed [𝓗.IsCountablyGenerated] (first : ∀ W ∈ 𝓖, ∀ᶠ n in late, ∀ Ψ ⊆ Toric.points (Q n), Ψ.Finite → (X.chart n).x '' Ψ ∈ W)
    (mul : Tendsto (fun p => tens p.1 p.2) (𝓖 ×ˢ 𝓕) 𝓗) {s : ι → X.self.Fn} (m : ∀ i, s i ∈ Diagonal.secs X (D + E i)) :
    ∃ (N : _) (l : X.self.Fnˣ), Tendsto N iteratedPairUltrafilter 𝓗 ∧ ∀ i, l * s i ∈ mixed X (range (emb L X.F)) N (E i) := by
  obtain ⟨z, rfl⟩ := mk₂_surjective.comp_left s
  obtain ⟨O, basis⟩ := 𝓗.exists_antitone_basis
  let good (k : ℕ) (p) (x : Set X.F × X.Fˣ × (ι → Set X.F × X.F)) := x.1 ∈ O k ∧ ∀ i, ((x.2.2 i).1 ⊆ range (emb L X.F) ∧ (x.2.2 i).2 ∈ span X.kᵐᵒᵖ (tens (x.2.2 i).1 x.1)) ∧
    X.IsSystem (1 / (k + 1)) (E i) (x.2.2 i).1 ∧ ‖x.2.1 * z i p - (x.2.2 i).2‖ ≤ 1 / (k + 1)
  have : Unbounded ((iteratedPairUltrafilter : Ultrafilter (ℕ × ℕ)) : Filter (ℕ × ℕ)) := ⟨Prod.fst, fun _ m => eventually_pair_iff_eventually_eventually.2 (Eventually.mono (Nat.hyperfilter_le_atTop m) fun _ m => .of_forall fun _ => m)⟩
  obtain ⟨x, top⟩ := @Free.exists_tendsto _ ℕ (fun p => {a : ℕ × _ // ∀ k < a.1, good k p a.2}) (fun _ => ⟨(0, Classical.ofNonempty), by simp⟩) iteratedPairUltrafilter this atTop _
      (fun _ a => a.1.1) fun _ o => by
    obtain ⟨j, o⟩ := Filter.nonempty_of_mem o
    obtain ⟨W, w, U, u, sub⟩ := mem_prod_iff.1 (mul (basis.mem j))
    filter_upwards [h.eventually_mixed fin within q e (first W w) u (fun i => (Diagonal.mk_mem_secs_iff_tendsto (Divisors.add_mem q.1 (K.convex (e i)))).1 (m i))
      (Nat.one_div_pos_of_nat (n := j))] with p ⟨C, c, N, n, d, inv, h⟩
    choose M low sys β m near using h
    exact ⟨⟨(j, tens C N, inv.unit, fun i => (M i, β i)), fun k l => ⟨basis.2 l.le (sub (mk_mem_prod c n)), fun i =>
      ⟨⟨low i, m i⟩, (sys i).mono (Nat.one_div_le_one_div l.le), (near i).trans (Nat.one_div_le_one_div l.le)⟩⟩⟩, o⟩
  have k (j) : ∀ᶠ p in iteratedPairUltrafilter, good j p (x p).1.2 := (top.eventually_gt_atTop j).mono (x · |>.2 j)
  refine ⟨_, ((Pi.isUnit_iff.2 (x · |>.1.2.2.1.isUnit)).map mk₂).unit, basis.1.tendsto_right_iff.2 fun j _ => (k j).mono fun _ => And.left, fun i =>
    ⟨_, ⟨_, tendsto_systems.2 fun ε p => let ⟨j, l⟩ := exists_nat_one_div_lt p; (k j).mono fun _ h => (h.2 i).2.1.mono l.le, (k 0).mono fun _ h => (h.2 i).1⟩, ?_⟩⟩
  rw [eq_comm, ← sub_eq_zero, IsUnit.unit_spec, ← norm_le_zero_iff]
  simp only [Function.comp_apply, ← map_mul, ← map_sub]
  exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun j => le_of_tendsto (tendsto_mk₂ _) ((k j).mono fun _ h => (h.2 i).2.2)

end Splits

end FormsAsCovers.Summit.Far.Halves
