import Gln.GaussianModel.AllRanks.Base.RationalSystem
import Gln.GaussianModel.AllRanks.Base.GeneralKernels

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {φ : Flow v} {𝓗 : Set (View φ)} {E : Ω.Sub Unit}

structure Request (𝓗 : Set (View φ)) (E : Ω.Sub Unit) where
  {view : View φ}
  {s w t μ ε : ℝ}
  {ι : Type}
  [finite : Finite ι]
  {𝓑 : Set (view.field.Sub ι)}
  mem : view ∈ 𝓗
  tame : view.Tame E s
  width : 0 < w
  thick : UniformlyNearlyConstantOnCells view.var 𝓑
  one_le : 1 ≤ t
  price : 0 < μ
  error : 0 < ε

attribute [instance] Request.finite

def Request.SatisfiesRequirement (r : Request 𝓗 E) (T : Frame Ω G P) : Prop := ∀ T', r.view.Takes r.width T T' → ∀ B ∈ r.𝓑, ∀ s, On T'.sitesᶜ B →
  TargetLe r.view.var B (r.t * r.w) → r.view.height.Le (r.view.height.tilt r.μ B) s →
    tiltHt r.μ (r.view.height.emb (r.view.var.Γ T' B)) ≤ 10000 * (1 + r.s / v.ht E) * r.t * (s + r.w * Nat.card r.ι) + r.ε

theorem move_move {K : Lin} [Tensor K] {Q : Type} [MulAction G Q] [Points G Q] (T : Frame K G Q) (g g') : (T.move g).move g' = T.move (g' * g) :=
  Frame.ext (funext fun _ => (perm_mul ..).symm) rfl rfl (Set.image_image ..)

theorem move_one {K : Lin} [Tensor K] {Q : Type} [MulAction G Q] [Points G Q] (T : Frame K G Q) : T.move 1 = T :=
  Frame.ext (funext fun _ => perm_one _) rfl rfl (Set.image_id _)

variable [IsRich Ω] (full : C.IsFull) (dense : ∀ X : Ω.Sub Unit, v.field X → ∀ ε > 0, ∃ Y, v.Subbundle₃ Y ∧ dist Y X ≤ ε ∧ ∀ h ∈ 𝓗, ∃ s, h.Tame Y s)
  (b : v.Subbundle₃ E)
include full dense b

theorem exists_whole_satisfying_all (pos : 0 < v.ht E) (𝓡 : Finset (Request 𝓗 E)) : ∃ T, Whole v 1 T ∧ ∀ r ∈ 𝓡, ∀ g, r.SatisfiesRequirement (T.move g) := by
  classical
  have s0 (r : Request 𝓗 E) : 0 ≤ r.s := one_mul r.s ▸ (r.tame.size one_pos).size_nonneg
  have κ0 (r : Request 𝓗 E) : 0 ≤ r.w + 2 * (2 * r.w * r.s / v.ht E) := by have := r.width; have := s0 r; positivity
  choose k le rich using fun r : Request 𝓗 E => r.view.exists_neutral
  choose η η0 serve using fun r => exists_accuracy (rich r) (le r) r.thick r.width r.price (κ0 r) r.one_le r.error
  obtain ⟨α, α0, serve⟩ := (thin_mass_pos.and (𝓡.eventually_all.2 fun r _ => eventually_smul (serve r) r.width)).exists
  obtain ⟨δ, δ0, small⟩ := (𝓡.eventually_all.2 fun r _ => eventually_le_nhds (mul_pos (η0 r) α0)).exists_gt
  choose A field m m0 two sharp ample views using fun i : Finset (Ω.Sub Unit) × ℕ => exists_system (fun r : 𝓡 => r.1.view) (fun r => r.1.width) (fun r => r.1.price)
    (fun X x ε p => (dense X x ε p).imp fun _ h => ⟨h.1, h.2.1, fun r => h.2.2 _ r.1.mem⟩) b pos (fun r => r.1.tame) (ε := (1 / (i.2 + 1)) ^ 2) (by positivity) i.1
  obtain ⟨T₀, h₀⟩ : ∃ T, Whole v 1 T := let ⟨T, m, w, u, _⟩ := v.exists_frame_unit full one_pos one_pos (by simp) Set.countable_empty
    ⟨T, m, w, rk_eq_card.1 (by simp [T.rk_K, w, u])⟩
  obtain ⟨S, cS, inf, sub⟩ : ∃ S : Set Site, S.Countable ∧ S.Infinite ∧ T₀.sites ⊆ S :=
    let ⟨S, _, c, i⟩ := (Set.infinite_univ (α := Site)).exists_subset_countable_infinite; ⟨_, c.union T₀.countable, i.mono (by simp), by simp⟩
  have into (i) : ∃ g, On S (perm g (A i)) :=
    let ⟨_, c, o⟩ := exists_on (A i); let ⟨g, _, h⟩ := Copying.exists_into (Ω := Ω) Set.countable_empty c inf (by simp); ⟨g, by simpa using (h o).1⟩
  choose g into using into
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_snd (f := (atTop : Filter (Finset (Ω.Sub Unit)))))
  let N : Net v _ := ⟨atTop ×ˢ atTop, S, _, m, _, cS, into, fun _ => by dsimp; positivity, m0, t, fun i B b p x => by simpa using sharp i p x,
    fun {B} b => (tendsto_fst.eventually (eventually_ge_atTop {B})).mono fun i l Λ p => by simpa using ample i B (by simpa using l) b.1 Λ p⟩
  have : N.l.NeBot := inferInstanceAs (atTop ×ˢ atTop).NeBot
  obtain ⟨U, hU, dU⟩ : ∃ U, Whole v 1 U ∧ Disjoint S U.sites := let ⟨g, d⟩ := Site.exists_disjoint T₀.countable cS; ⟨_, h₀.move g, d⟩
  obtain ⟨i, ⟨T, hT, d, R, cR, near, share⟩, late⟩ := ((eventually_frame (N := N) ⟨h₀.mem, h₀.width, h₀.top, sub⟩ full (v.subbundle_kernel hU.mem α) U.countable (U.on_K _) dU.symm
    (div_pos δ0 three_pos)).and (𝓡.eventually_all.2 fun r _ => (t.pow 2).eventually_le_const (u := η r) (by simpa using η0 r))).exists
  have f : Follows v 1 (m i) δ α (A i) (T.move (g i)⁻¹) := ⟨hT.move _, m0 i, two i, _, hU.move (g i)⁻¹, (Set.disjoint_image_iff (Equiv.injective _)).2 d,
    perm_inv_perm (g i) (A i) ▸ On.compl (On.image (into i) _) ((Set.disjoint_image_iff (Equiv.injective _)).2 dU.symm), _, v.const.perm_mem (g i)⁻¹ cR,
    by rw [Frame.move_K, v.Γ_move, Emb.excess_hom_eq]; linarith,
    by rw [← (perm (g i)).excess_hom_eq]; simp only [Frame.move_K, Hom.map_sup, perm_perm_inv]; exact share.trans (by linarith)⟩
  refine ⟨_, f.whole, fun r mem τ T' k B x s o target size => ?_⟩
  have w0 := r.width
  replace k := k.moved (f.whole.move τ).mem τ⁻¹
  rw [move_move, inv_mul_cancel, move_one] at k
  obtain ⟨σ, f⟩ := k.follows (ε := η r * ((r.w • α).mass / r.w)) f (field i) (by simpa [w0.le, w0.ne'] using small r mem)
  have h := serve r mem r.w ⟨w0, le_rfl⟩ f ((views i ⟨r, mem⟩).1.mono (late r mem)) ((views i ⟨r, mem⟩).2.mono (κ0 r) (late r mem)) (σ * τ⁻¹)⁻¹ B x s
  rw [move_move T', move_move, inv_mul_cancel, move_one] at h
  have t0 := zero_le_one.trans r.one_le
  have z := size.nonneg fun _ => tiltHt_nonneg r.price.le _
  have := s0 r
  have e : 0 ≤ r.t * (9488 * s + 9744 * r.w * Nat.card r.ι + r.s / v.ht E * (10000 * s + 8976 * r.w * Nat.card r.ι)) := by positivity
  linear_combination h o target size + e

theorem exists_base (n : ¬v.const E) : ∃ l ≤ fresh v, l.NeBot ∧ ∀ h ∈ 𝓗, ∀ s, h.Tame E s → h.IsBase (10000 * (1 + s / v.ht E)) l id := by
  classical
  have pos := (v.ht_nonneg b).lt_of_ne' fun e => n (v.const_iff.2 ⟨b, e⟩)
  have key (i : Finset (Request 𝓗 E) × Finset {S : Set Site // S.Countable}) : ∃ T, Whole v 1 T ∧ (∀ r ∈ i.1, r.SatisfiesRequirement T) ∧ ∀ S ∈ i.2, Disjoint S.1 T.sites :=
    let ⟨T, h, met⟩ := exists_whole_satisfying_all full dense b pos i.1
    let ⟨g, d⟩ := Site.exists_disjoint T.countable (i.2.countable_toSet.biUnion fun S _ => S.2)
    ⟨_, h.move g, fun r m => met r m g, Set.disjoint_iUnion₂_left.1 d⟩
  choose T whole met dis using key
  refine ⟨.map T (atTop ×ˢ atTop), le_inf (tendsto_principal.2 (.of_forall fun i => ⟨(whole i).mem, (whole i).width, (whole i).top⟩))
    (le_iInf fun S => tendsto_principal.2 ((tendsto_fst.comp tendsto_prod_swap |>.eventually (eventually_ge_atTop {S})).mono fun i l => (dis i S (by simpa using l)).symm)),
    inferInstance, fun h mem s tame w p T' k => ⟨p, ?_, (eventually_map.1 k).mono fun i k => ?_, fun u t1 μ0 ε0 => ?_⟩⟩
  · linarith [div_nonneg (one_mul s ▸ (tame.size one_pos).size_nonneg) pos.le]
  · have x := mul_one w ▸ k.whole (whole i)
    exact ⟨x.mem, x.width, x.top⟩
  · rw [eventually_map] at k ⊢
    filter_upwards [k, tendsto_fst.eventually (eventually_ge_atTop {Request.mk mem tame p u t1 μ0 ε0})] with i k l
    exact met i _ (Finset.singleton_subset_iff.1 l) _ k

end Grand.Base
