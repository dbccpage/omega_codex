import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibreTorusProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.ConstantExtension

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Large

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set Diagonal.True
open Diagonal.Seeds (exists_ann)

variable {k F K F' R I ι : Type} [OpField k] [OpField F] [OpField K] [OpField F'] [OpField R] [Consts k F] [Consts K F'] [Countable I] [Fintype ι] {U : Ultrafilter I}
  {ε δ ω Λ : ℝ}

theorem exists_gcd (a b : F) : ∃ α β, a * α + b * β ∣ a ∧ a * α + b * β ∣ b := by
  obtain ⟨u, e⟩ := OpField.regular a
  obtain ⟨v, f⟩ := OpField.regular ((1 - a * u) * b)
  refine ⟨u - u * b * v * (1 - a * u), v * (1 - a * u), ⟨a, ?_⟩, b, ?_⟩
  · exact .trans (by simp [e]) (by noncomm_ring : a * u * a + (1 - a * u) * b * v * (a - a * u * a) = _)
  · exact .trans (by rw [f]; noncomm_ring) (by noncomm_ring : a * u * b + (1 - a * u) * b * v * ((1 - a * u) * b) = _)

theorem exists_lattice (a b : k) : ∃ c e : k, ‖a‖ + ‖b‖ ≤ ‖c‖ + ‖e‖ ∧ ∀ s : F, ‖s * emb k F c‖ + ‖s * emb k F e‖ ≤ ‖s * emb k F a‖ + ‖s * emb k F b‖ ∧
    ‖s * emb k F b‖ + ‖e‖ ≤ ‖s * emb k F a‖ + ‖b‖ := by
  obtain ⟨⟨α, β, ⟨x, left⟩, y, right⟩, q, ann⟩ := And.intro (exists_gcd a b) (exists_ann a)
  obtain ⟨t, ker⟩ := Diagonal.Seeds.exists_ker (q * b)
  obtain ⟨u, meet⟩ := ann.iff.1 ((mul_assoc ..).symm.trans ker.zero)
  generalize join : a * α + b * β = c at left right
  refine ⟨c, b * t, ?_, fun s => ?_⟩
  · have h := rank_frobenius q c x
    have l := rank_mul_le_left (q * c) y
    have m := rank_frobenius b 1 t
    rw [mul_assoc, ← left, ann.zero, norm_zero] at h
    rw [mul_assoc, ← right] at l
    rw [mul_one, one_mul, norm_one] at m
    linarith [ker.norm]
  obtain ⟨p, top⟩ := exists_ann (s * emb k F a)
  have same : s * emb k F (b * t) = s * emb k F a * emb k F u := by rw [meet, map_mul, mul_assoc]
  have h := rank_frobenius p 1 (s * emb k F c)
  have l := rank_frobenius p (s * emb k F b) (emb k F t)
  have m := rank_frobenius s (emb k F b) (emb k F t)
  rw [mul_one, one_mul, norm_one, show p * (s * emb k F c) = p * (s * emb k F a) * emb k F α + p * (s * emb k F b) * emb k F β by simp [← join, mul_add, mul_assoc],
    top.zero, zero_mul, zero_add] at h
  rw [mul_assoc p, mul_assoc s, ← map_mul, top.iff.2 ⟨_, same⟩, norm_zero] at l
  rw [mul_assoc s, ← map_mul, OpHom.rank_map, OpHom.rank_map] at m
  constructor <;> linarith [top.norm, rank_mul_le_left (p * (s * emb k F b)) (emb k F β), same ▸ rank_mul_le_left (s * emb k F a) (emb k F u)]

omit [Countable I] in
theorem exists_terms {z : I → F} {S : Set I} (h : ∀ b : k, ∃ i ∈ S, ω * (‖b‖ - 2 * δ) ≤ ‖z i * emb k F b‖) (pos : 0 < ω) (p : 0 < δ) (large : 0 ≤ Λ) (n : ℕ)
    (le : n * ω ≤ Λ * δ) : ∃ t : Fin n → I, (∀ j, t j ∈ S) ∧ ∀ b : k, n * ω * (1 - 4 * δ) ≤ ∑ j, ‖z (t j) * emb k F b‖ + (Λ + 1) * (1 - ‖b‖) := by
  induction n with
  | zero => exact ⟨Fin.elim0, (·.elim0), fun b => by simpa using mul_nonneg (by linarith : 0 ≤ Λ + 1) (sub_nonneg.2 (rank_le_one b))⟩
  | succ n ih =>
    push_cast at le ⊢
    obtain ⟨t, mem, ih⟩ := ih (by linarith)
    let cost (b : k) := ∑ j, ‖z (t j) * emb k F b‖ + Λ * (1 - ‖b‖)
    obtain ⟨b, best⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ b, cost b) (mul_pos pos p))
    replace best (e) : cost b ≤ cost e + ω * δ := best.le.trans (add_le_add (ciInf_le ⟨0, forall_mem_range.2 fun b =>
      add_nonneg (by positivity) (mul_nonneg large (sub_nonneg.2 (rank_le_one b)))⟩ e) le_rfl)
    obtain ⟨i, m, big⟩ := h b
    refine ⟨Fin.cons i t, Fin.cases m mem, fun a => ?_⟩
    obtain ⟨c, e, dim, sub⟩ := exists_lattice (F := F) a b
    have sum := Finset.sum_le_sum (s := .univ) fun j _ => (sub (z (t j))).1
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, cost] at sum best ⊢
    rcases le_total (1 - ‖b‖) δ with l | l
    · linarith [ih c, best e, (sub (z i)).2, mul_le_mul_of_nonneg_left dim large, mul_le_mul_of_nonneg_left l pos.le]
    · linarith [best a, rank_le_one a, norm_nonneg (z i * emb k F a), mul_le_mul_of_nonneg_left l large, mul_pos pos p,
        show 0 ≤ ∑ j, ‖z (t j) * emb k F b‖ by positivity, show 0 ≤ n * ω * δ by positivity]

variable (c : Change k F K F')

theorem le_lim {z : UltraPower F U} (pos : 0 < ω) (p : 0 < δ) (one : δ ≤ 1) (h : ∀ b : k, ω * (‖b‖ - δ) ≤ ‖z * .diag U (emb k F b)‖) {a : K} (big : 1 - δ ^ 2 ≤ ‖a‖) :
    ω * (1 - 10 * δ) ≤ ‖UltraPower.map U c.hom z * .diag U (emb K F' a)‖ := by
  obtain ⟨⟨z, rfl⟩, n, large⟩ := And.intro (UltraPower.mk_surjective U z) (exists_lt_nsmul pos 1)
  rw [nsmul_eq_mul] at large
  have lim {F : Type} [OpField F] (z : I → F) (a : F) : Tendsto (fun i => ‖z i * a‖) U (𝓝 ‖UltraPower.mk U z * .diag U a‖) := by
    rw [← UltraPower.mk_const, ← map_mul]; exact UltraPower.tendsto_rank U _
  obtain ⟨t, mem, low⟩ := exists_terms (z := z) (Λ := n * ω / δ) (fun b : k => (((lim (c.hom <| z ·) (emb K F' a)).eventually_le_const
    (lt_add_of_pos_right _ (mul_pos pos p))).and ((lim z (emb k F b)).eventually_const_le (u := ω * (‖b‖ - 2 * δ)) (by linarith [h b, mul_pos pos p]))).exists)
    (S := {i | ‖c.hom (z i) * emb K F' a‖ ≤ ‖UltraPower.mk U (c.hom <| z ·) * .diag U (emb K F' a)‖ + ω * δ}) pos p (by positivity) n (div_mul_cancel₀ _ p.ne').ge
  obtain ⟨b, dim, small⟩ := c.shadow a (finite_range (z <| t ·)).toFinset _ (lt_min (mul_pos pos p) (pow_pos p 2))
  have sum := Finset.sum_le_sum (s := .univ) fun j _ => (small (z (t j)) (by simp)).trans (add_le_add (mem j).out (min_le_left ..))
  have rest : (n * ω / δ + 1) * (1 - ‖b‖) ≤ 4 * (n * ω * δ) := by
    grw [show 1 - ‖b‖ ≤ 2 * δ ^ 2 by linarith [min_le_right (ω * δ) (δ ^ 2)]]; field_simp; linarith
  rw [Fin.sum_const, nsmul_eq_mul] at sum
  rw [UltraPower.map_mk]
  exact le_of_mul_le_mul_left (by linarith [low b]) (pos_of_mul_pos_left (one_pos.trans large) pos.le)

variable {p : k} {z : F} {s : ι → F} {ξ : ι → k}

theorem error_sum (j : k →+* K) (a : F →ₒ R) (b : K →ₒ R) (const : ∀ x, a (emb k F x) = b (j x)) (h : ∀ i, error (emb k F).toRingHom ω (od z) (ev (s i)) (ξ i) ≤ ε)
    (t : ι → K) : error b.toRingHom ω (a (od z)) (ev (∑ i, a (s i) * b (t i))) (∑ i, j (ξ i) * ev (t i)) ≤ Fintype.card ι * ε := by
  rw [← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simpa using error_const (c := b.toRingHom) (ω := ω) (z := a (od z)) (Φ := 0) (by simp)
  | cons i S _ ih =>
    have first := (error_map (c := (emb k F).toRingHom) (c' := b.toRingHom) j a.toRingHom const ..).trans (h i)
    have second := error_const (c := b.toRingHom) (ω := ω) (z := a (od z)) (Φ := ev (t i)) (by simpa using commute_evenEmbedding_oddEmbedding (b (t i)) (a z))
    simp only [OpHom.coe_toRingHom, map_ev] at first second
    grw [Finset.sum_cons, Finset.sum_cons, map_add, map_mul, error_add, error_mul, first, second, ih, Finset.card_cons]
    push_cast; linarith

theorem le_norm (φ : F →ₒ UltraPower F U) (fix : ∀ a, φ (emb k F a) = .diag U (emb k F a)) (f : IsFrame ε p z)
    (h : ∀ i, error (emb k F).toRingHom ‖p‖ (od z) (ev (s i)) (ξ i) ≤ ε) (pos : 0 < ε) (δ0 : 0 < δ) (one : δ ≤ 1) (small : (2 * Fintype.card ι + 3) * ε ≤ δ ^ 2)
    {t : ι → K} (big : 1 - ε ≤ ‖∑ i, c.hom (s i) * emb K F' (t i)‖) : 1 - 11 * δ ≤ ‖∑ i, UltraPower.map U c.hom (φ (s i)) * .diag U (emb K F' (t i))‖ := by
  obtain ⟨T, count, lies⟩ := exists_lies (p, z)
  obtain ⟨g, e⟩ := Site.exists_extend count TestsBoundedBy.odd.injective.injOn
  replace f : IsFrame ε (od p) (od z) := by convert f.copy g using 1; exacts [move_eq _ (lies_prod.1 lies).1 e, move_eq _ (lies_prod.1 lies).2 e]
  rw [← norm_hom od p] at h
  have beside {R : Type} [OpField R] (a : F →ₒ R) (x : R) : Beside ‖od p‖ (a (od z)) (ev x) := f.beside a.toRingHom (by simpa using (evenEmbedding_apart_oddEmbedding x (a (emb k F p))).symm)
  have first := (beside c.hom _).abs_le (c := (emb K F').toRingHom) (ε := ε) f.pos (fun a => le_of_forall_pos_le_add fun η z0 => by
    obtain ⟨θ, θ0, tiny⟩ := exists_pos_mul_lt z0 (‖od p‖ + 1)
    obtain ⟨b, dim, le⟩ := c.shadow a {od z} θ θ0
    rw [OpHom.coe_toRingHom]
    linarith [f.rich b, le _ (Finset.mem_singleton_self _), mul_le_mul_of_nonneg_left dim f.pos.le]) _
    |>.trans (add_le_add le_rfl (error_sum c.j.toRingHom c.hom (emb K F') c.const h t))
  let a := (UltraPower.map U c.hom).comp φ
  let b := (UltraPower.diag U).comp (emb K F')
  obtain ⟨x, second⟩ := exists_lt_of_ciInf_lt ((error_sum c.j.toRingHom a b (by simp [a, b, fix, c.const]) h t).trans_lt (lt_add_of_pos_right _ pos))
  change _ ≤ ‖∑ i, a (s i) * b (t i)‖
  generalize ∑ i, a (s i) * b (t i) = u, ∑ i, c.j.toRingHom (ξ i) * ev (t i) = v at *
  have tiny : Fintype.card ι * ε + ε ≤ δ := by nlinarith [show 0 ≤ Fintype.card ι * ε by positivity]
  rw [abs_norm, show ∀ w : UltraPower F' U, w - a (od z) * b.toRingHom v - (w - a (od z) * b.toRingHom v) * b.toRingHom x = w * (1 - b x) - a (od z) * b (v - v * x) from
    fun w => by simp only [OpHom.coe_toRingHom, map_sub, map_mul]; noncomm_ring] at second
  have low : _ ≤ ‖a (od z) * b (v - v * x)‖ := le_lim c f.pos δ0 one (fun y => by
      grw [← fix, show ‖φ.toRingHom (od z) * φ (emb k F y)‖ = _ from (congrArg _ (map_mul φ ..)).symm.trans (φ.rank_map _), ← f.rich, ← tiny, ← le_add_of_nonneg_left (a := ε) (by positivity)]) <| by
    rw [norm_hom] at first
    linarith [le_of_abs_le first, norm_sub_norm_le v (v * x), rank_mul_le_right v x, (le_add_of_nonneg_right (by positivity)).trans_lt second]
  replace second := (div_le_iff₀' f.pos).1 (((le_add_of_nonneg_left (norm_nonneg x)).trans second.le).trans tiny)
  have high := (rank_mul_le_left _ (1 - b x)).trans (beside a u).le
  rw [norm_hom ev] at high
  exact le_of_mul_le_mul_left (by linarith [norm_le_insert (ev u * a (od z) * (1 - b x)) (a (od z) * b (v - v * x))]) f.pos

end FormsAsCovers.Summit.Far.Halves.Large
