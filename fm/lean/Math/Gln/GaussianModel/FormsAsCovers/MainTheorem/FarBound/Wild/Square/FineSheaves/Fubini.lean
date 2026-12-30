import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.FarInvertibleCombinations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InvertibleCombinations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ProductFreeLattice

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Loom

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Diagonal Diagonal.Seeds Model
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Submodule (span subset_span span_le)
open Robustness.Bridge (placed)
open scoped ENNReal

variable {P K Ψ R N A : Type} [Divisors P] {d : ℕ} {X : Model P d} (S : Loom X) [OpField K] [OpField Ψ] [Consts K Ψ] [Ring R] [AddCommGroup N] [AddCommGroup A]

local notation "𝚽" => UltraPower X.F tripleUltrafilter
local notation "𝕂" => UltraPower X.k tripleUltrafilter

abbrev used : Set Site := even '' (even '' (even '' univ))

theorem exists_odd_span [Serves K Ψ] [Module Kᵐᵒᵖ N] {σ : K → Module.End Kᵐᵒᵖ N} {W : Submodule Kᵐᵒᵖ N} (full : ∀ c, W ≤ W.comap (σ c)) (fin : Rk W ⊥ ≠ ∞)
    (dense : Rk W (span _ {ξ | ∀ c, σ c ξ = op (ev c) • ξ}) = 0) {ε} (pos : ε ≠ 0) :
    ∃ u : Set N, u.Finite ∧ (∀ ξ ∈ u, ∀ c, σ c ξ = op (ev c) • ξ) ∧ Rk W (span _ u) ≤ ε ∧ Rk (span _ u) W = 0 := by
  classical
  obtain ⟨_, sub, ⟨w, rfl⟩, near⟩ := Rk.exists_fg_near (X := W ⊓ span _ {ξ | ∀ c, σ c ξ = op (ev c) • ξ}) (ne_top_of_le_ne_top fin (Rk.mono_left inf_le_left)) pos
  obtain ⟨t, mem, all⟩ := Submodule.subset_span_finite_of_subset_span (span_le.1 (sub.trans inf_le_right))
  let g := Free.comb (C := K) fun x : t => x.1
  have act (c v) : σ c (g v) = g (ev c * v ·) := by simp only [g, Free.comb_apply, map_sum, map_smul, mem (Subtype.prop _) c, MulOpposite.op_mul, mul_smul]
  obtain ⟨Q, e⟩ := Weak.exists_odd_img ((Rk.closed_closure W).comap g) fun γ v m => by
    obtain ⟨θ, unit, swap⟩ := Weak.exists_swap K γ (countable_range (emb K Ψ <| v ·))
    refine (Submodule.smul_mem_iff_of_isUnit _ (unit.map ev).op).1 (mem_of_eq_of_mem (s := (Rk.closure W : Set N))
      ((congrArg g (funext fun i => (emb K Ψ).injective (by simpa using (swap _ ⟨i, rfl⟩).symm))).trans (act θ v).symm) ?_)
    exact Rk.le_closure_iff.2 (bot_unique ((Rk.anti_right (Submodule.map_le_iff_le_comap.2 (full θ))).trans ((Rk.map_le ..).trans (Rk.le_closure_iff.1 le_rfl).le))) ⟨_, m, rfl⟩
  have same : span Kᵐᵒᵖ (g '' range fun j i => od (Q i j)) = ((Rk.closure W).comap g).map g := by
    rw [← Submodule.map_span, ← e]
    exact congrArg _ (le_antisymm (span_le.2 (range_subset_iff.2 (Mx.col_mem (Q.map od)))) (Mx.img_le.2 fun j => subset_span ⟨j, rfl⟩))
  refine ⟨g '' range fun j i => od (Q i j), toFinite _, forall_mem_image.2 (forall_mem_range.2 fun j c => (act ..).trans (.trans (congrArg g (funext fun _ => commute_evenEmbedding_oddEmbedding ..))
    (g.map_smul (op (ev c)) _))), ?_, same ▸ Rk.le_closure_iff.1 (Submodule.map_comap_le ..)⟩
  grw [Rk.triangle W (W ⊓ span _ {ξ | ∀ c, σ c ξ = op (ev c) • ξ}), Gauge.inf_right, Rk.eq_zero (le_refl W), inf_idem, dense, zero_add, zero_add, ← near, sup_bot_eq, same]
  refine Rk.anti_right ?_
  rw [Submodule.map_comap_eq, Free.range_comb, Subtype.range_coe_subtype]
  exact le_inf (span_le.2 all) ((sub.trans inf_le_left).trans (Rk.le_closure _))

theorem exists_odd_lat {D r} (lt : r < Rk (span 𝚽ᵐᵒᵖ (S.lat D)) ⊥) : ∃ (J : Type) (_ : Fintype J) (a : J → X.self.Fn) (u : J → S.gens), (∀ l, a l ∈ X.self.secs D) ∧
    r ≤ Rk (span 𝚽ᵐᵒᵖ (range fun l => S.x (od (a l)) • (u l).1)) ⊥ := by
  contrapose! lt
  rw [Submodule.span_eq_iSup_of_singleton_spans]
  refine gauge_biSup_le Rk fun L sub f => ?_
  have := f.fintype
  choose a mem u gen e using fun l : L => sub l.2
  obtain ⟨g, move⟩ := exists_move_on odd (countable_range a)
  obtain ⟨τ, left, right, fix⟩ := S.turn g⁻¹
  refine le_trans (Rk.mono_left (iSup₂_le fun l m => Submodule.span_mono (singleton_subset_iff.2 ?_))) ((Rk_image_le (MulSemiringAction.toRingHom 𝔖 𝚽 (spare (spare g⁻¹))) τ right _
    (Y := ⊥) (Y' := ⊥) (by simp)).trans (lt L this a (fun l => ⟨_, gen l⟩) mem).le)
  exact ⟨_, ⟨⟨l, m⟩, rfl⟩, by rw [left, fix _ (gen _), ← map_smul S.x, show od _ = _ from move _ ⟨_, rfl⟩, inv_smul_smul]; exact e _⟩

variable (K) in
def Gains (j : 𝚽 →ₒ Ψ) : Prop := ∀ ⦃ι J : Type⦄ [Fintype ι] [Fintype J] ⦃D⦄ ⦃s : ι → X.self.Fn⦄ ⦃c : ι → K⦄ (a : J → X.self.Fn) (u : J → S.gens), IsConvex D →
  (∀ i, s i ∈ X.self.secs D) → IsUnit (∑ i, j (raise (s i)) * emb K Ψ (c i)) → S.Spans j (fun i l => S.x (ev (s i)) • S.x (od (a l)) • (u l).1)
    (fun i => emb K Ψ (ev (ev (ev (c i))))) (Rk (span 𝚽ᵐᵒᵖ (range fun l => S.x (od (a l)) • (u l).1)) ⊥)

variable {S}

theorem IsPure.gains [NeZero d] (h : S.IsPure) {Y : X.Over} {j : 𝚽 →ₒ Y.flat.Fn} (terms : ∀ z, j (.mk tripleUltrafilter z) = mk₃ (Y.embed <| Y.change.hom <| z ·)) : S.Gains Y.flat.C j :=
  fun _ _ _ _ _ _ _ _ u cv mem unit _ => (h.out ⟨terms, ⟨_, cv, mem⟩, unit⟩ disjoint_halves fun l => ⟨_, _, (u l).2, rfl⟩).Rk_le

theorem IsProduct.gauge_used [Module R N] [Module R A] {y : 𝚽 → Module.End R N} {mul : S.U →+ N →ₗ[R] A} {act} (h : S.IsProduct y mul act) (G : Gauge R) {B : Submodule R N} {D}
    (full : ∀ c, Lies (placed univ)ᶜ c → ∀ ξ ∈ B, y (emb 𝕂 𝚽 c) ξ ∈ B) (fin : G (S.off mul used B D) ⊥ ≠ ∞) :
    G (S.off mul used B D) (⨆ a ∈ X.self.secs D, ⨆ u ∈ S.gens, B.map (mul (S.x (od a) • u))) = 0 := by
  set O := ⨆ a ∈ X.self.secs D, ⨆ u ∈ S.gens, B.map (mul (S.x (od a) • u))
  have le : O ≤ S.off mul used B D := iSup₂_le fun a m => iSup₂_le fun u i => Submodule.map_le_iff_le_comap.2 fun ξ j =>
    subset_span ⟨od a, Over.move_mem_sections_of_mem _ m, (lies_range_odd_oddEmbedding a).mono (by simp [range_subset_iff]), u, i, ξ, j, rfl⟩
  rw [← nonpos_iff_eq_zero, ← ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top fin (G.mono_left le)), add_zero]
  refine le_of_eq_of_le (by simpa [le] using (G.sup_left O (S.off mul used B D) ⊥).symm : _ = G (S.off mul used B D) ⊥) ?_
  refine (G.mono_left (span_le.2 ?_)).trans (gauge_biSup_le G (X := fun s : X.self.Fn => ⨆ u ∈ S.gens, B.map (mul (S.x s • u)))
    (L := {s | s ∈ X.self.secs D ∧ Lies usedᶜ s}) fun L sub f => ?_)
  · rintro _ ⟨s, m, l, u, i, ξ, j, rfl⟩
    exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem ⟨m, l⟩ (Submodule.mem_iSup_of_mem u (Submodule.mem_iSup_of_mem i ⟨ξ, j, rfl⟩)))
  have := f.to_subtype
  obtain ⟨J, rest⟩ := (Robustness.Bridge.hasRoom_even (even '' (even '' univ))).exists_range
  choose V off cV lies using fun s : L => (sub s.2).2.exists_countable
  choose k eq using fun t => rest.ge (show odd (J t) ∈ usedᶜ by simp)
  obtain ⟨g, ext⟩ := Site.exists_extend ((countable_iUnion cV).preimage J.injective) (f := k) fun a _ b _ e => J.injective (odd.injective (by rw [← eq, e, eq]))
  obtain ⟨_, ⟨θ, rfl⟩, swap⟩ := exists_exchange X.self.C (J := J) ⟨(even.trans even).trans even, by simp [rest]⟩ (g.viaEmbedding_apply J) (g.viaEmbedding_apply_of_notMem J)
    (fun s : L => s.1) 0
  obtain ⟨c, e⟩ := S.isPlain.5 (moveHom J θ.1)
  have free : Lies usedᶜ c := (emb 𝕂 𝚽).lies_iff.1 (e ▸ (S.pairing.ι.lies_iff.2 ((emb X.self.C X.self.Fn).lies_iff.2 (rest ▸ image_univ (f := J) ▸ lies_move J (Nominal.lies θ.1)))) :)
  refine le_trans (G.mono (iSup₂_le fun s m => iSup₂_le fun u i => ?_) (Submodule.map_bot _).le) (G.map_le (act (emb X.self.C _ (moveHom J θ⁻¹.1))) ..)
  rintro _ ⟨ξ, j, rfl⟩
  refine ⟨_, Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem (sub m).1 (Submodule.mem_iSup_of_mem u (Submodule.mem_iSup_of_mem i ⟨_, full (ev (ev c))
    ((Robustness.Values.lies_move (Robustness.Values.lies_move free)).mono (by simp [placed, subset_def])) ξ j, rfl⟩))), .trans ?_ (congrArg (fun s => mul (S.x s • u) ξ)
      (show emb X.self.C _ (moveHom J θ⁻¹.1) * (od s * emb X.self.C _ (moveHom J θ.1)) = s by
        rw [show od s = g.viaEmbedding J • s from move_eq odd (lies ⟨s, m⟩) fun t i => by
          obtain ⟨t, rfl⟩ := rest.ge (off _ i)
          rw [g.viaEmbedding_apply, ← eq, ext _ (mem_iUnion.2 ⟨_, i⟩)], ← (swap ⟨s, m⟩).1, ← mul_assoc, ← map_mul, ← map_mul, θ.inv_mul, map_one, map_one, one_mul]))⟩
  rw [map_mul S.x, mul_smul, h.left (emb X.self.C _ _), h.const _ _ i, ← show _ = raise _ from e]
  simp only [map_ev]; rfl

variable {𝕋 : Near.EvenSiteBaseChange X.self} [Module 𝕋.base.Cᵐᵒᵖ N] [Module 𝕋.base.Cᵐᵒᵖ A]

set_option maxHeartbeats 1600000 in
theorem IsProduct.fills {j : 𝚽 →ₒ 𝕋.base.Fn} {ρ : 𝕋.base.Fn →+* Module.End 𝕋.base.Cᵐᵒᵖ N} {mul : S.U →+ N →ₗ[𝕋.base.Cᵐᵒᵖ] A} {act} (h : S.IsProduct (ρ <| j ·) mul act)
    (gains : S.Gains 𝕋.base.C j) (same : ∀ s, j (raise s) = 𝕋.change.hom s) (const : ∀ c, j (emb 𝕂 𝚽 c) ∈ range (emb 𝕋.base.C 𝕋.base.Fn)) {𝒲 δ ω W Y Y₀}
    (values : Values 𝕋.base.C Rk ρ 𝒲 δ ω W Y Y₀) (dense : Rk W (span _ {ξ | ∀ c : 𝕋.base.C, ρ (emb _ _ (ev (ev (od (ev c))))) ξ = op (ev c) • ξ}) = 0)
    {𝒞 D ε c} (bases : S.HasBases 𝒞 D ε c) (zero : 0 ∈ 𝒞) (E : 𝒞) (has : ∀ φ ∈ wide X (c + E.1), j φ ∈ 𝒲) {B : Submodule 𝕋.base.Cᵐᵒᵖ N}
    (near : ∀ φ ∈ wide X c, ∀ ξ ∈ B, ρ (j (moveHom aside φ)) ξ ∈ Y₀) (full : ∀ c, Lies (placed univ)ᶜ c → ∀ ξ ∈ B, ρ (j (emb 𝕂 𝚽 c)) ξ ∈ B) {v D₀ D₁ : P → ℝ} (cv : IsConvex v)
    (low : v + D₀ ≤ D + E.1) (high : D₁ ≤ D) (fin : Rk (S.off mul used B D₁) ⊥ ≠ ∞) {r x η} (rank : r < Rk (span 𝚽ᵐᵒᵖ (S.lat D₀)) ⊥) (top : ω ≠ ∞) (pos : η ≠ 0) {U U₁ U₀}
    (maps : ∀ s ∈ X.self.all.sec v, U ≤ Submodule.comap (act (od (ev (X.self.fn s)))) U₁)
    (le : Rk U₁ U₀ + (η + (Rk (S.off mul used W D₀) U + η) + Rk U₀ (S.off mul used B D₁) + .ofReal ε * Rk Y ⊥) ≤ r * ω + x) :
    Fine.Fills (𝕋 := 𝕋) (fun s => act (od (ev (X.self.fn s)))) v U U₁ U₀ x := by
  obtain ⟨J, _, a, u, mem, large⟩ := S.exists_odd_lat rank
  have site (c : 𝕋.base.C) : moveHom aside (emb _ 𝕋.base.Fn (ev (ev (ev c)))) = emb _ _ (ev (ev (od (ev c)))) := by simp only [map_ev, map_oddEmbedding, aside_ev]
  obtain ⟨t, few, o, most, inside⟩ := exists_odd_span (Ψ := 𝕋.base.Fn) (fun c => site c ▸ (values.full _).1) values.finite.1 dense (ε := η / Fintype.card J) (by simpa)
  let m l := mul (S.x (od (od (a l))) • (u l).1)
  obtain ⟨w, finite, sub, T, cT, shrink⟩ := Fine.exists_shrink (𝕋 := 𝕋) (fun s => act (od (ev (X.self.fn s)))) (finite_iUnion (few.image <| m ·)) v U pos
  refine ⟨w, finite, sub, T, cT, fun ι _ s k far => ?_⟩
  have sec i : X.self.fn (s i) ∈ X.self.secs v := ⟨_, far.mem i, rfl⟩
  have key := values.le_gauge const bases zero E near (fun ψ => let ⟨_, e, _⟩ := h.exact; ⟨_, e ψ⟩) (a := fun i => emb _ _ (ev (ev (ev (k i)))))
    (fun i φ m => by simpa only [map_one, one_mul] using values.both 1 _ _ (has φ m)) (s := fun i l => ev (X.self.fn (s i)) * od (a l))
    (fun i l => Over.IsCleared.sections_le_of_le low (Over.mul_mem_sections_add (Over.move_mem_sections_of_mem _ (sec i)) (Over.move_mem_sections_of_mem _ (mem l)))) (u := u) (r := r) fun _ b x e =>
    large.trans (gains a u cv sec (by simpa only [same] using far.unit) b x (by simpa only [map_mul, mul_smul] using e))
  have sum := Rk.sup_left (Fine.spanned (𝕋 := 𝕋) (fun s => act (od (ev (X.self.fn s)))) w s k) U₁ U₀
  rw [sup_of_le_right (a := Fine.spanned (𝕋 := 𝕋) (fun s => act (od (ev (X.self.fn s)))) w s k) (b := U₁)
    (span_le.2 (forall_mem_image.2 fun _ m => U₁.sum_mem fun i _ => U₁.smul_mem _ (maps _ (far.mem i) (sub m))))] at sum
  refine (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top rank.ne_top top)).1 (le_trans ?_ le)
  replace key := key.trans (add_le_add_left ((Rk.triangle ..).trans (add_le_add (b := η) ?_ ((Rk.triangle ..).trans (add_le_add ((shrink far).trans
    (add_le_add_left (?_ : _ ≤ Rk (S.off mul used W D₀) U) _)) ((Rk.triangle _ U₀ _).trans (add_le_add le_rfl ((Rk.triangle _ (S.off mul used B D₁) _).trans (add_le_add le_rfl
      ((Rk.anti_right (biSup_mono fun _ m => Over.IsCleared.sections_le_of_le high m)).trans (h.gauge_used Rk full fin).le))))))))) _)
  · exact (add_le_add_left key _).trans_eq (by rw [sum]; ring)
  · refine (Rk.iSup_le_sum ..).trans ((Finset.sum_le_sum fun l _ => (Rk.anti_right ?_).trans ((Rk.map_le ..).trans most)).trans (by simpa using ENNReal.mul_div_le))
    refine (Submodule.map_span_le ..).2 fun ξ i => subset_span ⟨_, mem_iUnion.2 ⟨l, ξ, i, rfl⟩, ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, site, o ξ i, LinearMap.map_smul, map_mul od, map_mul S.x, mul_smul, h.left, m]
  grw [Rk.triangle _ (S.off mul used W D₀), Submodule.span_iUnion, Rk.iSup_eq_zero.2 fun l => ?_, zero_add]
  rw [← Submodule.map_span]
  refine bot_unique ((Rk.anti_right ?_).trans ((Rk.map_le ..).trans inside.le))
  rintro _ ⟨ξ, i, rfl⟩
  exact subset_span ⟨od (od (a l)), Over.move_mem_sections_of_mem _ (Over.move_mem_sections_of_mem _ (mem l)), (lies_range_odd_oddEmbedding _).mono (by simp [range_subset_iff]), _, (u l).2, ξ, i, rfl⟩

end FormsAsCovers.Summit.Far.Halves.Loom
