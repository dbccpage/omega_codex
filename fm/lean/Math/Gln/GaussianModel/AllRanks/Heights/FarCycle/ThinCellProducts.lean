import Gln.GaussianModel.AllRanks.Heights.FarCycle.ThinCells
import Gln.GaussianModel.AllRanks.Heights.FarCycle.HullBounds

noncomputable section

namespace Grand.FarCycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms.Planes Filter Topology Far Real Lower Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝕂 : Type} [Field 𝕂] [NumberField 𝕂] {𝔢 : 𝕂 →+* GaussianFoundations.Motives.Qbar} {ι : Type} {l ψ w β Λ : ℝ} {N : ℕ}

theorem rank_prod {Ω : Lin} [Tensor Ω] (X : ι → Sys Ω) (s : Finset ι) : (∏ i ∈ s, X i).rank = ∏ i ∈ s, (X i).rank := by
  induction s using Finset.cons_induction <;> simp [*]

theorem size_prod {Ω : Lin} [Tensor Ω] (X : ι → Sys Ω) (s : Finset ι) : (∏ i ∈ s, X i).size = ∏ i ∈ s, (X i).size := by
  induction s using Finset.cons_induction <;> simp [*]

section
variable {Ω : Lin} [Tensor Ω] {U : ι → Set Site} (d : Pairwise fun i j => Disjoint (U i) (U j)) {K : ι → Ω.Sub Unit}
include d

theorem on_sup (o : ∀ i, On (U i) (K i)) {s : Finset ι} {i} (n : i ∉ s) : On (U i)ᶜ (s.sup K) :=
  (On _).finsetSup fun j m => On.compl (o j) (d (ne_of_mem_of_not_mem m n).symm)

theorem sys_sup (o : ∀ i, On (U i) (K i)) (s : Finset ι) : sys ⊤ (s.sup K) = ∏ i ∈ s, sys ⊤ (K i) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s n ih => rw [prod_cons, ← ih, sys_mul (On _).top (o i) (On _).top (on_sup d o n), top_inf_eq, sup_cons]

theorem excess_top_sup_eq_prod (o : ∀ i, On (U i) (K i)) (s : Finset ι) : exc ⊤ (s.sup K) = ∏ i ∈ s, exc ⊤ (K i) := by
  simpa only [rank_prod, Sys.rank_sys] using congrArg Sys.rank (sys_sup d o s)

theorem exists_grid [NeZero N] {K : ι → Fin N → Ω.Sub Unit} (o : ∀ i u, On (U i) (K i u)) (z : ∀ i, univ.inf (K i) = ⊥) (X : Ω.Sub Unit) (s : Finset ι) :
    ∃ c : ι → Fin N, rk X ≤ N ^ #s * exc X (s.sup fun i => K i (c i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    obtain ⟨c, h⟩ := ih
    obtain ⟨u, max⟩ := Finite.exists_max fun u => exc X (K i u ⊔ s.sup fun i => K i (c i))
    have le := Line.le_finsetInf_sup (S := univ) (fun u _ => o i u) (on_sup d (fun i => o i (c i)) n) fun _ => Finset.inf_le
    rw [z, bot_sup_eq] at le
    refine ⟨Function.update c i u, ?_⟩
    rw [sup_cons, Function.update_self, sup_congr rfl fun j m => congrArg (K j) (Function.update_of_ne (ne_of_mem_of_not_mem m n) ..), card_cons, pow_succ, mul_assoc]
    have sum (t : Finset (Fin N)) (A : Fin N → Ω.Sub Unit) : exc X (t.inf A) ≤ ∑ u ∈ t, exc X (A u) := by
      induction t using Finset.cons_induction with
      | empty => exact (excess_eq_zero₂.2 le_top).le
      | cons u t _ ih => grw [inf_cons, sum_cons, ← ih, ← excess_inf_inf, inf_idem]
    refine h.trans (mul_le_mul_of_nonneg_left ((excess_mono₃ le_rfl le).trans ((sum ..).trans ?_)) (by positivity))
    simpa using sum_le_card_nsmul univ _ _ fun v _ => max v

end

theorem inf_kern (l : ℝ) (N : ℕ) [NeZero N] : (univ.inf fun u : Fin N => kern W l u (N : ℝ)⁻¹) = ⊥ := by
  have e := ((levels W).frame l).rk_model_eq (S := univ) (s := fun u : Fin N => u) (by simp) 1 fun _ => (N : ℝ)⁻¹
  rw [Acts.model_eq_finsetInf _ (by simp) fun _ _ _ _ n => by simpa [Fin.val_inj]] at e
  simpa [Acts.polys_eq_top, kern, NeZero.ne N] using e

theorem excess_sup_eq [Fintype ι] {Ω : Lin} [Ranked Ω] (X : Ω.Sub Unit) (K : ι → Ω.Sub Unit) :
    exc X (univ.sup K) = rk X + ∑ i, rk (K i) - rk (univ.sup K) - rk (directSumSub₂ K ⊓ X.comap (∑ i, .pull fun _ => i)) := by
  have e : univ.sup K = (directSumSub₂ K).map (∑ i, .pull fun _ => i) := by
    classical
    refine le_antisymm (Finset.sup_le fun i _ x m => Lin.Sub.mem_map.2 ⟨Pi.single i (x ()), ?_, by ext; simp⟩) (map_le_iff.2 fun x m => ?_)
    · exact mem_directSumSub₂.2 fun j => by obtain rfl | n := eq_or_ne j i; exacts [by simpa using m, by simpa [n] using! zero_mem (K j)]
    · simpa using sum_mem fun i h => le_sup (f := K) h (mem_directSumSub₂.1 m i)
  generalize (∑ i, .pull fun _ => i : Mat ι Unit) = f at e
  have a := rk_exact f (directSumSub₂ K ⊓ X.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (show ker f ≤ X.comap f from comap_mono f bot_le), inf_comm _ X] at a
  rw [e, excess_eq_rank_sub_rank_inf₂, ← rk_directSumSub]; linarith [rk_exact f (directSumSub₂ K)]

namespace Base
variable [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Base W 𝔢 ι) (j : ι) {a : ι → ℝ}

variable {C} in
theorem Rep.le {X X' : ℕ → L.Sub Unit} {Y Y'} (h : C.Rep X Y) (h' : C.Rep X' Y') (l : ∀ k, X k ≤ X' k) : Y ≤ Y' := by
  simpa using (h (Classical.arbitrary _)).le (h' _) l

def pad (a w : ι → ℝ) (N : ℕ) : Sys C.Φ := ∏ i, C.cell i (w i) (a i / N)

theorem over_pad {w : ι → ℝ} (p : ∀ i, 0 < a i) (q : ∀ i, 0 < w i) (n : 0 < N) : (C.pad a w N).Over C.k ⊤ :=
  .prod fun i _ => C.over_cell i (q i) (div_pos (p i) (mod_cast n))

theorem hull_pad_le {w : ι → ℝ} (p : ∀ i, 0 < a i) (le : a ≤ w) (n : 0 < N) (l : 0 ≤ Λ) : (C.pad a w N).hull C.k Λ ≤ (∏ i, w i) * ∏ i, N / a i := by
  refine (Sys.hull_le_size l).trans_eq ?_
  rw [pad, FarCycle.size_prod, rank_prod, ← prod_div_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [C.rank_cell i (div_pos (p i) (mod_cast n)) ((div_le_self (p i).le (mod_cast n)).trans (le i))]
  simp [cell, div_eq_mul_inv]

theorem hull_pad (p : ∀ i, 0 < a i) (n : 0 < N) (l : 0 ≤ Λ) : (C.pad a a N).hull C.k Λ = min ((∏ i, a i) * ∏ i, N / a i) Λ := by
  refine (le_min (C.hull_pad_le p le_rfl n l) (Sys.hull_le (C.over_pad p p n).source l)).antisymm ?_
  have := NeZero.of_pos n
  obtain ⟨g, ⟨-, -, d⟩, -⟩ := exists_copies ι Set.countable_empty (levels W).finite.countable Set.countable_empty (by simp)
  have o i := On.image (C.on_kernel (coord i) (p i) (N : ℝ)⁻¹) (g i)
  have o' i z := On.image (on_kern W (a i) z (N : ℝ)⁻¹) (g i)
  have n1 : (N : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one N
  have rank := excess_top_sup_eq_prod d o univ
  simp [excess_of_ge₂, C.rk_kernel _ (p _), n1] at rank
  rw [show C.pad a a N = _ from .trans (prod_congr rfl fun i _ => by
    rw [cell, div_div_cancel_left' (p i).ne', ← sys_perm (g i), (perm (g i)).map_top]) (sys_sup d o univ).symm, Sys.hull_sys,
    excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, rank, le_div_iff₀ (by positivity), ← prod_mul_distrib]
  simp only [mul_div_cancel₀ _ (p _).ne', prod_const, card_univ]
  have : Nonempty {K : C.Φ.Sub Unit // C.k K} := ⟨⊤, C.k.top⟩
  refine le_ciInf ?_
  rintro ⟨_, X, -, rfl⟩
  obtain ⟨c, h⟩ := exists_grid d (fun i (u : Fin N) => o' i u) (fun i => by simpa using congrArg (perm (g i) ·) (inf_kern (W := W) (a i) N)) X univ
  have i : ι := Classical.arbitrary _
  have count := isCount_rk_directSum_inf W g (fun i => (i, ⟨a i, p i⟩, (N : ℝ)⁻¹)) (X.comap (∑ i, .pull fun _ => i))
  have least := (tendsto_nhds_unique ((((Limit.To.pi fun j => ((C.rep_kernel_coord j (p j) (N : ℝ)⁻¹).perm (g j)) i).comap _).inf ((C.to_const X i).comap _)).tendsto_rk)
    (C.tendsto_count i count)).trans_le (count.iInf_le (c ·))
  have rank' := excess_top_sup_eq_prod d (fun i => o' i (c i)) univ
  simp [excess_of_ge₂, rk_kern, n1] at rank'
  have le : exc X (univ.sup fun i => perm (g i) (kern W (a i) (c i) (N : ℝ)⁻¹)) ≤ exc (C.const X) (univ.sup fun i => perm (g i) (C.kernel (coord i) (a i) (N : ℝ)⁻¹)) := by
    rw [excess_sup_eq, excess_sup_eq, ← (C.emb i).rk_eq (_ ⊓ _), sub_right_injective (rank.trans rank'.symm)]
    exact sub_le_sub (by simp [rk_kern, C.rk_kernel _ (p _)]) (by simpa [directSumSub₂, -Emb.rk_eq, -Spec.rk_eq] using! least)
  grw [le, card_univ, ← div_le_iff₀' (by positivity)] at h
  change _ ≤ exc ⊤ (C.const X) + Λ * exc (C.const X) _
  have u : min ((N : ℝ) ^ Fintype.card ι) Λ * ((N : ℝ) ^ Fintype.card ι)⁻¹ ≤ 1 := div_le_one_of_le₀ (min_le_left ..) (by positivity)
  have v := mul_le_mul_of_nonneg_right (min_le_right ((N : ℝ) ^ Fintype.card ι) Λ) (div_nonneg (rk_nonneg X) (show (0 : ℝ) ≤ N ^ Fintype.card ι by positivity))
  have x : rk X ≤ 1 := by simpa using rk_le_card X
  grw [← h, ← v, excess_of_ge₂ le_top]; simp [div_eq_mul_inv]; nlinarith

theorem covers_cell (b : 0 < β) (thick : 2 * β ≤ ψ) (le : ψ ≤ l) (wide : β ≤ w) :
    Sys.Covers C.k (2 * β / ψ) (C.cell j (w + (l + 1)) β) (C.cell j l ψ * C.cell j w β) := by
  obtain ⟨ψ0, l0, w0⟩ : 0 < ψ ∧ 0 < l ∧ 0 < w := by grind
  have lt : l + w < w + (l + 1) := by linarith
  generalize w + (l + 1) = v at lt
  have v0 : 0 < v := by linarith
  obtain ⟨g, d⟩ := Site.exists_disjoint (levels W).finite.countable (levels W).finite.countable
  let F' := ((levels W).frame v).move g
  have apart l : Disjoint ((levels W).frame l).ordinary.sites F'.ordinary.sites := by simpa [F', (levels W).sites_frame] using d
  have moved (z : ℚ) : F'.kernel Unit 1 z (β / v) = perm g (kern W v z (β / v)) := Acts.map_kernel _ (perm g).toHom
  have k := (C.rep_kernel_coord j v0 (β / v)).perm g
  have p := Rep.const (C := C) (F'.polys Unit (w / v))
  have op := C.const.on (On.compl (F'.on_polys (κ := Unit) (v := w / v)) (S := (levels W).sites) (by simpa [F', (levels W).sites_frame] using d))
  have ok := On.compl (On.image (C.on_kernel (coord j) v0 (β / v)) g) d
  have w1 : w / v ≤ 1 := div_le_one_of_le₀ (by linarith) v0.le
  have rp : rk (C.const (F'.polys Unit (w / v))) = w / v := by rw [Emb.rk_eq, F'.rk_polys (by positivity) (by simpa)]
  have cp : C.k (C.const (F'.polys Unit (w / v))) := by simp
  have ck (h : Cost C.k) := h.perm_eq g (C.kernel (coord j) v (β / v))
  generalize C.const (F'.polys Unit (w / v)) = P at *; generalize perm g (C.kernel (coord j) v (β / v)) = K at *
  have ratio := Line.ratio_N (Q := (levels W).width v) (by rwa [(levels W).scale_width v0]) ((levels W).width w).ratio_scale
  rw [(levels W).scale_width w0, (levels W).scale_width v0] at ratio
  obtain ⟨u, bij, -, eq⟩ := Ordinary.Frame.exists_rescale _ _ (apart w) ratio w1
  replace eq : (C.const.onMap u).preimage (P ⊓ K) = C.kernel (coord j) w (β / w) ⊓ P := by
    refine (Rep.natural₂ relPreimage (by simp) (RepresentsMap.const u) (p.inf k)).unique (((C.rep_kernel_coord j w0 _).inf p).congr fun _ => .of_forall fun k => ?_)
    have := eq 1 {()} (fun _ => (C.pt k j : ℚ)) (fun _ => β / w) le_rfl (by simp)
    rw [Acts.model_eq_inf (w := _ * 1), ← Acts.kernel_eq_model _ (by simp), ← Acts.kernel_eq_model _ (by simp), mul_one, div_mul_div_cancel₀' w0.ne'] at this
    rw [← moved, ← Lin.Map.preimage]; erw [← this, Lin.Map.preimage_image, (Lin.Map.injective_iff _).1 bij.1, sup_bot_eq]; rfl
  have o l (p : 0 < l) ε := C.on_kernel (coord j) p ε
  have rank : exc P K = β / v := by
    have i := C.const.onMap_bijective bij
    have := Lin.Map.rk_image_eq _ ((C.const.onMap u).preimage (P ⊓ K)) i.1
    rw [Lin.Map.image_preimage, (Lin.Map.surjective_iff _).1 i.2, top_inf_eq, eq, (On.indep_compl (o w w0 _) op).rk_inf, C.rk_kernel _ w0 (by positivity),
      max_eq_left (sub_nonneg.2 (div_le_one_of_le₀ wide w0.le))] at this
    rw [excess_eq_rank_sub_rank_inf₂, this, rp]; field
  have sub : (sys P K).Over C.k ⊤ := Sys.over_sys.2 ⟨cp, trivial, by rw [rank]; positivity⟩
  refine add_zero (2 * β / ψ) ▸ Sys.Covers.trans (cost_covers_of_lipschitz_bound C.rich (C.over_cell j v0 b) ((C.over_cell j l0 ψ0).mul sub) fun h Λ pos lip => ?_)
    (Sys.Covers.mul_left (cost_covers_of_lipschitz_bound C.rich sub (C.over_cell j w0 b) fun h _ _ _ => ?_) (C.over_cell j l0 ψ0))
  swap
  · have := h.relPreimage_le (C.const.onMap u).graph (P ⊓ K)
    rw [← Lin.Map.preimage, eq, ← pow_unit P, h.inf_pow C.rich cp (On.indep_compl (o w w0 _) op), pow_unit, rp, ← Hom.map_graph, h.const (A := C.const _) ⟨_, trivial, rfl⟩,
      zero_add] at this
    grw [cell, h.sys_sys, h.sys_sys, top_inf_eq, rank, ← this, C.excess_kernel _ w0 (by positivity) (div_le_one_of_le₀ wide w0.le)]
    exact le_of_eq (by field)
  obtain ⟨S, m⟩ := exists_shear_box ⟨apart l⟩ (by rwa [(levels W).scale_width l0]) (sub_nonneg.2 thick) b.le w0.le
    (by rwa [(levels W).scale_width l0, (levels W).scale_width v0]) 1
  replace m k := m (0 : ℚ) (C.pt k j : ℚ)
  simp only [(levels W).scale_width l0, (levels W).scale_width v0, Frame.ordinary_toActs, moved, one_mul, ← Rat.cast_add, zero_add, show ψ - 2 * β + β + β = ψ by ring] at m
  have e := p.inf (((Rep.const (kern W l 0 ((ψ - 2 * β + β) / l))).sup k).relPreimage S.graph)
  have lo := (p.inf ((C.rep_kernel_coord j l0 _).sup k)).le e fun k => (inf_comm ..).trans_le (m k).1
  have hi := e.le (p.inf ((C.rep_kernel_coord j l0 _).sup k)) fun k => le_inf inf_le_left (m k).2
  have corank {t} (z : 0 ≤ t) (le : t ≤ l) : exc P (C.kernel (coord j) l (t / l) ⊔ K) = t / l * (β / v) := by
    rw [← top_inf_eq P, excess_inf_sup_of_on_compl₂ (On _).top (o l l0 _) op ok, rank, C.excess_kernel _ l0 (by positivity) (div_le_one_of_le₀ le l0.le)]
  have near := (dist_of_le lo).trans_le (sub_le_sub_right (rk_mono hi) _)
  rw [← sub_sub_sub_cancel_left (rk (P ⊓ _)) (rk (P ⊓ _)) (rk P), ← excess_eq_rank_sub_rank_inf₂, ← excess_eq_rank_sub_rank_inf₂, corank ψ0.le le, corank (by linarith) (by linarith)] at near
  have cost := h.sup_pow_le C.rich (Q := C.const (kern W l 0 ((ψ - 2 * β + β) / l))) (by simp) (On.indep_compl (C.const.on (on_kern ..)) ok).symm
  have nn := h.nonneg K
  grw [pow_unit, sup_comm, Emb.rk_eq, rk_kern _ _ _ (div_nonneg (by linarith) l0.le), ← le_max_left (1 - _) (0 : ℝ), sub_sub_cancel] at cost
  rw [cell, cell, sys_mul (On _).top (o l l0 _) op ok, top_inf_eq, h.sys_sys, h.sys_sys, corank ψ0.le le, top_inf_eq, ← ck,
    C.excess_kernel _ v0 (by positivity) (div_le_one_of_le₀ (by linarith) v0.le), div_le_iff₀ (by positivity)]
  refine ((lip _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left near pos) _)).trans ?_
  grw [h.inf_le, h.relPreimage_le, cost, h.const cp, h.const (A := C.const _) ⟨_, trivial, rfl⟩, show ψ - 2 * β + β ≤ ψ by linarith]
  exact le_of_eq (by field)

end Base
end Grand.FarCycle
