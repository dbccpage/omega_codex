import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.LargerConstants.GenericInvertibility
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.LargerConstants.Defs

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Large

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Diagonal Model
open Diagonal.True hiding Under exists_ker
open Diagonal.Seeds (exists_ann exists_principal)
open MulOpposite (op)
open Submodule (span subset_span span_le)

local notation "I" => ℕ × ℕ × ℕ

variable {K R Ψ Ω ι J : Type} [OpField K] [OpField R] [OpField Ψ] [Countable Ω] [Fintype ι] [Fintype J] {𝒰 : Ultrafilter Ω}

section
variable (c : K →+* R) (o : I → R)

theorem weight_nonneg (ω v) : 0 ≤ weight c ω v := Real.iInf_nonneg fun _ => by positivity

def light : AddSubgroup (I → R) := .ofSub {w | Tendsto (fun q => weight c ‖o q‖ (od (o q) * w q)) tripleUltrafilter (𝓝 0)}
  ⟨0, squeeze_zero (fun _ => weight_nonneg ..) (fun _ => weight_le_rank.trans (by simp)) tendsto_const_nhds⟩ fun _ a _ b =>
    squeeze_zero (fun _ => weight_nonneg ..) (fun _ => by simpa [← sub_eq_add_neg, mul_sub] using weight_sub) (add_zero (0 : ℝ) ▸ Tendsto.add a b)

variable {c o} {w h : ℕ × ℕ × ℕ → R}

theorem light_mul (m : w ∈ light c o) (a : I → K) : (fun q => w q * c (a q)) ∈ light c o :=
  squeeze_zero (fun _ => weight_nonneg ..) (fun _ => by simpa only [← mul_assoc] using weight_right _) m

theorem light_null (w : I → R) {a : I → K} (lim : Tendsto (‖a ·‖) tripleUltrafilter (𝓝 0)) : (fun q => w q * c (a q)) ∈ light c o :=
  squeeze_zero (fun _ => weight_nonneg ..) (fun _ => by simpa only [← mul_assoc] using weight_const _) lim

theorem light_cancel (lim : Tendsto (‖h ·‖) tripleUltrafilter (𝓝 1)) (m : (fun q => ev (h q) * w q) ∈ light c o) : w ∈ light c o :=
  squeeze_zero (fun _ => weight_nonneg ..) (fun q => by
    obtain ⟨g, ann⟩ := Seeds.exists_ker (h q)
    obtain ⟨a, b, one⟩ := ann.one
    grw [show od (o q) * w q = ev a * (od (o q) * (ev (h q) * w q)) + ev (g * b) * od (o q) * w q by
      rw [← (commute_evenEmbedding_oddEmbedding (h q) _).left_comm, ← mul_assoc (ev a), mul_assoc (ev (g * b)), ← add_mul, ← map_mul, ← map_add, one, map_one, one_mul], weight_add, weight_left]
    refine add_le_add le_rfl (weight_le_rank.trans (div_le_of_le_mul₀ (abs_nonneg _) (sub_nonneg.2 (rank_le_one (h q))) ?_))
    grw [rank_mul_le_left, (evenEmbedding_apart_oddEmbedding ..).rank_mul, norm_hom, norm_hom, abs_norm, rank_mul_le_left g, ← ann.norm, add_sub_cancel_left])
    (by simpa using Tendsto.add m (lim.const_sub 1))

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (S : B.Square) {κ : ℕ × ℕ × ℕ → ℕ}

local notation "𝚽" => UltraPower X.F tripleUltrafilter

variable (K Ψ 𝒰) in
structure Extension where
  point : S.G →ₒ UltraPower X.F 𝒰
  fix (a) : point (S.y a) = .diag 𝒰 a
  hom : X.F →ₒ K
  lim : (I → K) →+* Ψ
  onto : Function.Surjective lim
  norm (a : I → K) : Tendsto (‖a ·‖) tripleUltrafilter (𝓝 ‖lim a‖)
  j : 𝚽 →+* Ψ
  eq (a) : j (.mk tripleUltrafilter a) = lim (hom <| a ·)

namespace Extension

variable {S} (E : Extension K Ψ 𝒰 S) {z : ℕ × ℕ × ℕ → S.G} {a : ℕ × ℕ × ℕ → K}

def up : S.G →ₒ UltraPower K 𝒰 := (UltraPower.map 𝒰 E.hom).comp E.point

theorem up_y (a) : E.up (S.y a) = .diag 𝒰 (E.hom a) := by simp [up, E.fix]

variable (κ) in
abbrev null : AddSubgroup (I → UltraPower K 𝒰) := light (UltraPower.diag 𝒰).toRingHom fun q => E.up (S.y (emb X.k X.F (corner X.k (κ q))))

variable (pos : ∀ q, 0 < κ q)
include pos

theorem mem_null (h : S.vec κ z = 0) : (E.up <| z ·) ∈ E.null κ := squeeze_zero (fun _ => weight_nonneg ..) (fun q => le_of_forall_gt fun r lt => by
  have p : (0 : ℝ) < κ q := mod_cast pos q
  obtain ⟨y, s, s0, rank, lt⟩ := exists_of_excess_lt ((lt_div_iff₀' p).2 lt)
  rw [lt_div_iff₀' p] at lt
  rw [Submodule.span_empty, bot_sup_eq] at rank
  obtain ⟨a, small, w, e⟩ := exists_of_Rk_lt (r := r - κ q * ‖y‖) (rank.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 (by linarith)))
  refine (weight_le (E.hom a)).trans_lt ?_
  simp only [OpHom.coe_toRingHom, ← up_y, ← map_oddEmbedding E.up, ← map_oddEmbedding S.y, ← map_mul E.up, ← map_sub E.up, OpHom.rank_map, abs_norm, corner_spec.2]
  grw [show _ - _ * S.y a = _ from e, rank_mul_le_left, abs_of_pos (inv_pos.2 p), div_inv_eq_mul]; linarith) (S.vec_eq_zero.1 h)

theorem exists_shadow (m : (fun q => E.up (z q) * .diag 𝒰 (a q)) ∈ E.null κ) : ∃ b : 𝚽, ‖E.lim a‖ ≤ ‖b‖ ∧ op b • S.vec κ z = 0 := by
  have tiny := Tendsto.add m (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_pad₃.mono_right Nat.hyperfilter_le_atTop))
  rw [add_zero] at tiny
  have this (q : I) : ∃ b : X.F, ‖a q‖ - ‖b‖ ≤ _ ∧ κ q * excess X.F (κ q) {S.y (cut X.k X.F (κ q)) * (z q * S.y b)} ∅ ≤ _ :=
    let o := E.up (S.y (emb X.k X.F (corner X.k (κ q))))
    let r := weight (UltraPower.diag 𝒰).toRingHom ‖o‖ (od o * (E.up (z q) * .diag 𝒰 (a q))) + 1 / (q.2.2 + 1)
    show ∃ b : X.F, ‖a q‖ - ‖b‖ ≤ r ∧ κ q * excess X.F (κ q) {S.y (cut X.k X.F (κ q)) * (z q * S.y b)} ∅ ≤ r by
      obtain ⟨x, lt⟩ := exists_lt_of_ciInf_lt (show _ < r from lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
      obtain ⟨b, e, le⟩ := exists_shadow_lim E.hom (countable_singleton (E.point (S.y (cut X.k X.F (κ q)) * z q))) (a q - a q * x)
      refine ⟨b, by linarith [(le_add_of_nonneg_right (by positivity)).trans_lt lt, norm_sub_norm_le (a q) (a q * x), rank_mul_le_right (a q) x],
        le_trans ?_ ((le_add_of_nonneg_left (norm_nonneg x)).trans lt.le)⟩
      replace le := le _ rfl
      rw [← E.fix, ← map_mul, E.point.rank_map, mul_assoc] at le
      grw [excess_le_norm (singleton_subset_iff.2 (Submodule.mem_sup_right dvd_rfl)), le, abs_norm]
      simp only [o, OpHom.rank_map, corner_spec.2, div_inv_eq_mul, mul_comm (κ q : ℝ)]
      simp [up, cut, mul_sub, mul_assoc]
  choose b dim small using this
  refine ⟨.mk _ b, sub_nonpos.1 (le_of_tendsto_of_tendsto' ((E.norm a).sub (UltraPower.tendsto_rank ..)) tiny dim), ?_⟩
  rw [S.op_vec]
  exact S.vec_eq_zero.2 (squeeze_zero (fun _ => S.size_tilt .. ▸ size_nonneg _) small tiny)

theorem exists_dvd (m : (fun q => E.up (z q) * .diag 𝒰 (a q)) ∈ E.null κ) : ∃ b : 𝚽, E.j b ∣ E.lim a ∧ op b • S.vec κ z = 0 := by
  obtain ⟨p, -, e⟩ := Mx.saturated_iff_img.1 (Ambient.saturated_bot.comap (Free.comb (C := 𝚽) fun _ : Unit => S.vec κ z))
  have iff (b : 𝚽) : op b • S.vec κ z = 0 ↔ p () () ∣ b := by
    simpa [Mx.img, funext_iff, Matrix.mulVec, dotProduct, (Equiv.funUnique Unit 𝚽).exists_congr_left, dvd_def, eq_comm (a := b), Unique.forall_iff] using SetLike.ext_iff.1 e fun _ => b
  obtain ⟨b, eq⟩ := UltraPower.mk_surjective _ (p () ())
  obtain ⟨α, β, ⟨x, left⟩, y, right⟩ := E.onto.exists₂.1 (exists_gcd (E.j (p () ())) (E.lim a))
  obtain ⟨c, le, zero⟩ := E.exists_shadow pos (z := z) (a := (E.hom <| b ·) * α + a * β) (mem_of_eq_of_mem (funext fun q => by simp [up_y, mul_add, mul_assoc])
    (add_mem (light_mul (E.mem_null pos ((S.op_vec b z).symm.trans ((iff _).2 eq.symm.dvd))) α) (light_mul m β)))
  rw [map_add, map_mul, map_mul, ← E.eq, eq] at le
  generalize E.j (p () ()) * E.lim α + E.lim a * E.lim β = g at *
  obtain ⟨⟨q, ann⟩, c, rfl⟩ := And.intro (exists_ann (E.j (p () ()))) ((iff c).1 zero)
  have := rank_frobenius q g x
  rw [mul_assoc, ← left, ann.zero, norm_zero, norm_hom] at this
  exact ⟨_, ann.iff.1 (by rw [right, ← mul_assoc, norm_le_zero_iff.1 (by linarith [rank_mul_le_left (p () ()) c] : ‖q * g‖ ≤ 0), zero_mul]), (iff _).2 dvd_rfl⟩

theorem mem_span {z : J → I → S.G} {a : J → I → K} (m : (fun q => ∑ l, E.up (z l q) * .diag 𝒰 (a l q)) ∈ E.null κ) :
    (E.lim <| a ·) ∈ span Ψᵐᵒᵖ (E.j.compLeft J '' (Free.comb (C := 𝚽) (S.vec κ <| z ·)).ker) := by
  classical
  cases isEmpty_or_nonempty J
  · exact mem_of_eq_of_mem (Subsingleton.elim ..) (zero_mem _)
  obtain ⟨⟨e, mul, one, -⟩, T, count, lies⟩ := And.intro (exists_matrix_units X.F J) (exists_lies_all (countable_range a.uncurry))
  obtain ⟨g, off⟩ := Seeds.exists_avoid count
  obtain ⟨e, mul, one, comm⟩ : ∃ e : J → J → X.F, (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ ∑ i, e i i = 1 ∧ ∀ k l q, Commute (a l q) (E.hom (e k k)) :=
    ⟨(moveHom g <| e · ·), fun _ _ _ _ => by simp only [← map_mul, mul, apply_ite (moveHom g), map_zero], by rw [← map_sum, one, map_one], fun _ l q =>
      commute_of_lies (lies _ ⟨(l, q), rfl⟩) (E.hom.lies_iff.2 ((lies_move g (Nominal.lies _)).mono ((image_subset_range ..).trans off)))⟩
  have entry (k l q) : E.hom (e k l) * ∑ i, E.hom (e i k) * a i q = a l q * E.hom (e k k) := by
    simp [Finset.mul_sum, ← mul_assoc, ← map_mul, mul, apply_ite, (comm ..).eq]
  have this (k) := E.exists_dvd pos (z := fun q => ∑ l, z l q * S.y (e k l)) (a := fun q => ∑ i, E.hom (e i k) * a i q) (mem_of_eq_of_mem (funext fun q => by
    simp only [map_sum E.up, map_mul E.up, up_y, Finset.sum_mul, mul_assoc, ← map_mul (UltraPower.diag 𝒰), entry, OpHom.coe_toRingHom]) (light_mul m fun _ => E.hom (e k k)))
  choose b dvd zero using this
  choose χ eq using dvd
  refine mem_of_eq_of_mem (funext fun l => ?_) (Submodule.sum_mem _ (t := .univ) fun k _ => Submodule.smul_mem _ (op (χ k))
    (subset_span ⟨fun l => .mk tripleUltrafilter (fun _ => e k l) * b k, ?_, rfl⟩))
  · simp only [Finset.sum_apply, Pi.smul_apply, op_smul_eq_mul, RingHom.compLeft_apply, Function.comp, map_mul, mul_assoc, ← eq, E.eq]
    simp only [← map_mul E.lim, ← map_sum E.lim]
    exact congrArg _ (funext fun q => by simp only [Finset.sum_apply, Pi.mul_apply, entry, ← Finset.mul_sum, ← map_sum, one, map_one, mul_one])
  · simpa only [SetLike.mem_coe, LinearMap.mem_ker, Free.comb_apply, MulOpposite.op_mul, mul_smul, ← Finset.smul_sum, S.op_vec, ← map_sum, Finset.sum_fn] using zero k

theorem reflects {z : J → I → S.G} {g : ι → I → S.G} {t : ι → I → K} (comm : ∀ i l q, Commute (.diag 𝒰 (ev (t i q))) (E.up (z l q)))
    (unit : Tendsto (fun q => ‖∑ i, E.up (g i q) * .diag 𝒰 (t i q)‖) tripleUltrafilter (𝓝 1)) :
    Reflects E.j (fun i l => S.vec κ fun q => ev (g i q) * z l q) (fun i => E.lim (ev <| t i ·)) (S.vec κ <| z ·) := fun n u x eq ψ m => by
  obtain ⟨a, rfl⟩ := E.onto.comp_left ψ
  choose w left using fun k => S.vec_surjective (u k)
  choose ξ right using fun i k l => UltraPower.mk_surjective _ (x i k l)
  have first (i l) := light_mul (E.mem_null pos (z := (fun q => ev (g i q) * z l q) - ∑ k, fun q => w k q * S.y (ξ i k l q))
    (by simp only [map_sub, map_sum, ← S.op_vec, eq, left, right, sub_self])) fun q => ev (t i q) * a l q
  have second (k) : _ ∈ E.null κ := light_null (E.up <| w k ·) (a := ∑ l, (∑ i, (E.hom <| ξ i k l ·) * (ev <| t i ·)) * a l) (by
    convert E.norm _; exact (norm_eq_zero.2 (by simpa [← E.eq, right] using congrFun (LinearMap.mem_ker.1 m) k)).symm)
  refine E.mem_span pos (light_cancel unit (mem_of_eq_of_mem (funext fun q => ?_)
    (add_mem (sum_mem (t := .univ) fun l _ => sum_mem (t := .univ) fun i _ => first i l) (sum_mem (t := .univ) fun k _ => second k))))
  simp only [map_ev] at comm
  have swap (i l) := (comm i l q).left_comm
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, OpHom.coe_toRingHom, map_sub, map_sum, map_mul, map_ev, up_y, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, swap]
  rw [Finset.sum_comm (s := .univ (α := Fin n)), Finset.sum_congr rfl fun _ _ => Finset.sum_comm (s := .univ (α := Fin n)), sub_add_cancel]

end Extension

end FormsAsCovers.Summit.Far.Halves.Large
