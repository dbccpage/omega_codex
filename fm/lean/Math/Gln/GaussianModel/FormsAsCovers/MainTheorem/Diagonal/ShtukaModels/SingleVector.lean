import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.GenericProduct
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.Frames

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set
open Submodule (span subset_span span_le)
open FormsAsCovers.Blur.True (Close)
open FormsAsCovers.Blur.ModuleRanks.Models (close_tens close_single exists_sum)

variable {k F R α : Type} [OpField k] [OpField F] [OpField R] [Consts k F] {ε δ η μ r : ℝ} {n : ℕ} {A B : Set F}

theorem excess_le_close (h : Close k δ r A B) (p : 0 < μ) : excess k μ A B ≤ r / μ + δ :=
  let ⟨z, _, n, l⟩ := h; (excess_le (div_nonneg z p.le) (by rwa [mul_div_cancel₀ _ p.ne'])).trans (add_le_add le_rfl n)

theorem close_map {K : Type} [OpField K] [Consts K R] (ψ : k →+* K) (φ : F →+* R) (e : ∀ a, φ (emb k F a) = emb K R (ψ a)) : Close k δ r A ∅ → Close K δ r (φ '' A) ∅
  | ⟨z, y, n, l⟩ => ⟨z, φ y, by simpa, (Rk_image_le ψ φ.toAddMonoidHom (by simp [e]) A (by simpa using fun _ => map_dvd φ)).trans l⟩

theorem left_mem_tens {v h : F} {C} (m : v ∈ span kᵐᵒᵖ (tens A C)) (l : ∀ a ∈ A, h * a ∈ B) : ev h * v ∈ span kᵐᵒᵖ (tens B C) :=
  (span_le (p := (span kᵐᵒᵖ (tens B C)).comap (lmul k (ev h)))).2 (tens_subset.2 fun a i c j => by simpa [mul_assoc] using subset_span (mul_mem_tens (l a i) j)) m

theorem exists_spread [Serves k F] [MulAction 𝔖 α] {w : α} {p : k} (idem : p * p = p) (rank : n * ‖p‖ = 1) (off : p ⫫ w) {g : F} (h : emb k F p ∣ g) :
    ∃ u c : Fin n → k, u ⫫ w ∧ ‖∑ i, emb k F (u i) * g * emb k F (c i)‖ = n * ‖g‖ := by
  obtain ⟨P, -⟩ := Mx.exists_packing (ι := Fin n) idem (by simpa using rank.le)
  obtain ⟨γ, fix, off⟩ := off.exists_copy P.inj
  obtain ⟨c, e⟩ := exists_rank_mul_const k g (emb k F p)
  obtain ⟨g, rfl⟩ := h
  rw [min_eq_left (rank_mul_le_left ..)] at e
  refine ⟨_, (c * γ • P.proj ·), off, ?_⟩
  have one (i) : γ • P.proj i * γ • P.inj i = p := by rw [← smul_mul', P.proj_inj, fix]
  have zero {i j} (h : i ≠ j) : γ • P.proj i * γ • P.inj j = 0 := by rw [← smul_mul', P.proj_inj_of_ne h, smul_zero]
  set f : k → k → F := fun a b => emb k F a * (emb k F p * g) * emb k F (c * b) with eq
  have left (x a b) : emb k F x * f a b = f (x * a) b := by simp [eq, mul_assoc]
  have right (x a b) : f a b * emb k F x = f a (b * x) := by simp [eq, mul_assoc]
  suffices ∀ s : Finset (Fin n), ‖∑ i ∈ s, f (γ • P.inj i) (γ • P.proj i)‖ = s.card * ‖emb k F p * g‖ from (this _).trans (by simp)
  refine Finset.induction (by simp) fun i s new ih => ?_
  rw [Finset.sum_insert new, rank_add_of_blocks (e := emb k F (γ • P.inj i * γ • P.proj i)) (f := emb k F (γ • P.inj i * γ • P.proj i)), ih,
    Finset.card_insert_of_notMem new, Nat.cast_succ, add_one_mul, add_comm]
  · refine congrArg _ ((rank_mul_le_mid ..).antisymm ((rank_mul_le_mid (emb k F (γ • P.proj i)) _ (emb k F (γ • P.inj i))).trans' (le_of_eq ?_)))
    rw [left, right, one, ← e]; simp only [eq, ← mul_assoc, ← map_mul, idem]; rw [map_mul, mul_assoc]
  · rw [left, ← smul_mul', ← smul_mul', mul_assoc, P.proj_inj, P.inj_mul]
  · exact (Finset.mul_sum ..).trans (Finset.sum_eq_zero fun j m => by rw [left, mul_assoc, zero (by grind)]; simp [eq])
  · rw [right, ← smul_mul', ← smul_mul', ← mul_assoc, P.proj_inj, P.mul_proj]
  · exact (Finset.sum_mul ..).trans (Finset.sum_eq_zero fun j m => by rw [right, ← mul_assoc, zero (by grind)]; simp [eq])

theorem rank_corner (p : 0 < n) : n * ‖corner k n‖ = 1 := by rw [(corner_spec (K := k) (n := n)).2]; field_simp

theorem close_corner (h : Close k δ r A B) {p : k} (idem : p * p = p) : Close k (δ * ‖p‖) (‖p‖ * r) (tens A {emb k F p}) (tens B {emb k F p}) := by
  simpa using close_tens (δ' := 0) (a := 1) (b := emb k F p) (V := {emb k F p}) h ⟨norm_nonneg _, 0, by simp, Rk_span_le_norm (a := p) (by simp [← map_mul, idem])⟩
    (by simp) (by simp)

theorem close_cut (h : Close k δ r A B) (n : ℕ) : Close k (δ / n) (r / n) (tens A {emb k F (corner k n)}) (tens B {emb k F (corner k n)}) := by
  simpa [corner_spec.2, div_eq_mul_inv, mul_comm] using close_corner h (corner_spec (n := n)).1

theorem exists_vector (f : A.Finite) (p : 0 < n) (h : Close k δ n A ∅) : ∃ z ∈ span kᵐᵒᵖ (tens A {emb k F (corner k n)}),
    Close k (δ / n) 0 (tens A {emb k F (corner k n)}) {z} ∧ ∀ μ > 0, ∀ a : k, (excess k μ A ∅ - δ) / n - (1 - ‖a‖) / μ ≤ ‖z * emb k F a‖ := by
  obtain ⟨z, m, c⟩ := Blur.ModuleRanks.Models.exists_generator (empty_tens (F := F) ▸ close_cut h n) (finite_tens f (finite_singleton _)) (div_self_le_one _)
  refine ⟨z, m rfl, c, fun μ q a => ?_⟩
  obtain ⟨w, -, e⟩ := exists_coker a
  have one := excess_le_close (c.trans (δ' := ‖z * emb k F a‖) (C := ∅)
    ⟨norm_nonneg _, _, le_rfl, Rk_span_le_norm (a := 1 - a * w) (Submodule.mem_sup_right (by simp [mul_sub, ← mul_assoc]))⟩) q
  have two := (div_le_iff₀' (Nat.cast_pos.2 p)).2 (excess_le_cut (K := k) (Λ := μ) p f finite_empty)
  rw [image_empty, image_empty, show lmul k (cut k F n) '' (ev '' A) = tens A {emb k F (corner k n)} by
    rw [tens_eq, image2_singleton_right, image_image]; exact image_congr fun _ _ => (commute_evenEmbedding_oddEmbedding ..).symm] at two
  rw [e, zero_add] at one; rw [sub_div]; linarith

theorem isAmenable_of_systems (h : ∀ S : Finset F, ∀ ε > 0, ∃ (A : Set F) (n : ℕ), A.Finite ∧ 0 < n ∧ Close k ε n A ∅ ∧ 1 - ε ≤ excess k n A ∅ ∧
    Close k ε (n * ε) (tens S A) (od '' A)) : IsAmenable k F := isAmenable_of_halves fun S ε q => by
  obtain ⟨A, n, f, p, few, many, near⟩ := h S (ε / 5) (by positivity)
  obtain ⟨z, m, c, rich⟩ := exists_vector f p few
  have e := (corner_spec (K := k) (n := n)).2
  have p : (0 : ℝ) < n := mod_cast p
  refine ⟨od (corner k n), z, ⟨by rw [norm_hom, e]; positivity, by simpa using Blur.ModuleRanks.Models.dvd_of_span m, fun a => (rich n p a).trans' ?_⟩, fun s i => ?_⟩
  · rw [norm_hom, e, ← sub_div, inv_mul_eq_div]; gcongr ?_ / _; linarith
  obtain ⟨g, assoc⟩ := exists_assoc
  have mid : Close k (ε / 5 / n) (n * (ε / 5) / n) {ev s * od z} (od '' tens A {emb k F (corner k n)}) := by
    refine ((close_cut near n).copy g).imp_right (.imp fun y => .imp_right (le_trans (Rk.mono (span_le.2 ?_) (le_of_eq ?_))))
    · refine singleton_subset_iff.2 (mul_oddEmbedding_mem_of_mem_span (tens_subset.2 ?_) m)
      exact fun a j b l => subset_span ⟨_, mul_mem_tens (mul_mem_tens i j) l, by simp only [map_mul, smul_mul', assoc, mul_assoc]⟩
    · simp only [tens_eq, image2_singleton_right, image_image, map_mul, smul_mul', assoc]
  have last : Close k (ε / 5 / n) 0 (od '' tens A {emb k F (corner k n)}) (range fun _ : Unit => od z) := by
    obtain ⟨g, e⟩ := exists_move_on TestsBoundedBy.odd ((finite_tens f (finite_singleton (emb k F (corner k n)))).insert z).countable
    rw [forall_mem_insert] at e
    simpa only [range_const, image_singleton, ← e.1, ← image_congr e.2] using! c.copy g
  obtain ⟨a, Φ, small, l⟩ := exists_sum (r' := 2 * (ε / 5)) (mid.trans last) (by rw [mul_div_cancel_left₀ _ p.ne']; linarith)
  obtain ⟨w, reg⟩ := OpField.regular a
  refine ⟨Φ (), (weight_le (w * a)).trans ?_⟩
  rw [Fintype.sum_unique] at l
  replace l := (rank_mul_le_left _ (emb k F (1 - w * a))).trans l
  rw [sub_right_comm, sub_mul, mul_assoc (_ * _), ← map_mul, mul_one_sub, ← mul_assoc a, reg, sub_self, map_zero, mul_zero, sub_zero, map_sub, map_one, mul_one_sub] at l
  grw [OpHom.coe_toRingHom, l, rank_quasi_mul reg, small, abs_norm, norm_hom, e]
  field_simp; norm_num

variable (e c : F →+* R)

def Fills (ω μ : ℝ) (z : F) : Prop := ∀ a, ω - (1 - ‖a‖) / μ ≤ ‖e z * c a‖

variable (k) in
def IsThick (δ C μ : ℝ) (A : Set F) : Prop := ∃ (n : ℕ) (p : k), p * p = p ∧ n * ‖p‖ = 1 ∧ n ≤ C * μ ∧
  ∃ z ∈ span kᵐᵒᵖ (tens A {emb k F p}), Fills e c (‖p‖ * (1 - δ)) μ z

variable {e c} {ω C C' δ' μ' : ℝ} {z : F}

theorem IsThick.mono (l : δ ≤ δ') : IsThick k e c δ C μ A → IsThick k e c δ' C μ A
  | ⟨n, p, i, r, b, z, m, h⟩ => ⟨n, p, i, r, b, z, m, fun a => by grw [← l]; exact h a⟩

variable {I : Type} [Countable I] (U : Ultrafilter I)

def termMap (φ : F →+* R) : UltraPower F U →+* UltraPower R U := (UltraPower.mk (F := F) U).liftOfSurjective (UltraPower.mk_surjective U)
  ⟨(UltraPower.mk U).comp (φ.compLeft I), fun a (h : UltraPower.mk U a = 0) => (UltraPower.mk_eq_zero U).2
    (((isometry_hom φ).continuous.tendsto' 0 0 φ.map_zero).comp ((UltraPower.mk_eq_zero U).1 h))⟩

@[simp] theorem termMap_mk (φ : F →+* R) (a) : termMap U φ (.mk U a) = .mk U (φ <| a ·) := RingHom.liftOfRightInverse_comp_apply ..

@[simp] theorem termMap_diag (φ : F →+* R) (a) : termMap U φ (.diag U a) = .diag U (φ a) := termMap_mk ..

variable {U} (same : ∀ x, e (emb k F x) = c (emb k F x))
include same

theorem IsThick.many (pos : 0 < μ) : IsThick k e c δ C μ A → 1 - δ ≤ excess k μ A ∅ := fun ⟨n, p, i, rank, _, z, m, h⟩ => le_excess fun y r z0 l => by
  have p0 : 0 < ‖p‖ := pos_of_mul_pos_right (rank ▸ one_pos) n.cast_nonneg
  obtain ⟨-, w, small, l⟩ := close_corner ⟨by positivity, y, le_rfl, l⟩ i
  rw [empty_tens, Submodule.span_empty, bot_sup_eq] at l
  refine le_of_forall_pos_le_add fun ε q => le_of_mul_le_mul_left (a := ‖p‖) (b := 1 - δ) (c := r + ‖y‖ + ε) ?_ p0
  obtain ⟨a, o, u, eq⟩ := exists_of_Rk_lt (r := ‖p‖ * (μ * (r + ε))) (((Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 m)).trans l).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by gcongr; linarith)))
  have := sub_le_iff_le_add.1 (h (emb k F (1 - a)))
  grw [← same, ← map_mul, norm_hom e, OpHom.rank_map, map_sub, map_one, mul_one_sub z, show z - z * emb k F a = _ from eq, rank_mul_le_left, small,
    show 1 - ‖1 - a‖ ≤ ‖a‖ by linarith [norm_sub_norm_le 1 a, norm_one (α := k)], o] at this
  exact this.le.trans_eq (by field_simp; ring)

variable [Serves k F]

theorem Fills.copy (h : Fills e c ω μ z) (g : 𝔖) : Fills e c ω μ (g • z) := fun a => by
  obtain ⟨θ, u, -, s⟩ := Serves.out (K := k) g ∅ (fun _ => z) countable_empty nofun
  replace u := u.map (emb k F)
  obtain ⟨a, rfl⟩ := u.dvd (a := a)
  rw [map_mul, ← same, ← mul_assoc, ← map_mul, ← show emb k F θ * z = g • z * emb k F θ from s 0, map_mul, mul_assoc, rank_unit_mul u, rank_unit_mul (u.map e)]
  exact h a

theorem Fills.corner (h : Fills e c ω μ z) {p : k} (idem : p * p = p) (rank : n * ‖p‖ = 1) (off : p ⫫ z) {a} (d : emb k F p ∣ a) :
    ω - (1 - n * ‖a‖) / μ ≤ n * ‖e z * c a‖ := by
  obtain ⟨u, v, off, eq⟩ := exists_spread idem rank off d
  grw [← eq, h _, map_sum, Finset.mul_sum, norm_sum_le]
  refine (Finset.sum_le_card_nsmul _ _ ‖e z * c a‖ fun i _ => ?_).trans (by simp)
  rw [map_mul, map_mul, ← same, ← mul_assoc, ← (((emb k F).apart (off.apply i)).commute.map e).left_comm]; exact rank_mul_le_mid ..

theorem isThick_of_mul {n' : ℕ} {p p' : k} {z'} (i : p * p = p) (i' : p' * p' = p') (r : n * ‖p‖ = 1) (r' : n' * ‖p'‖ = 1) (b : n ≤ C * μ) (b' : n' ≤ C' * μ')
    (m : z ∈ span kᵐᵒᵖ (tens A {emb k F p})) (m' : z' ∈ span kᵐᵒᵖ (tens B {emb k F p'})) (h : Fills e c (‖p‖ * ‖p'‖ * (1 - δ)) (μ * μ') (ev z * od z')) :
    IsThick k e c δ (C * C') (μ * μ') (tens A B) := by
  obtain ⟨g, mid⟩ := exists_middle F
  have norm : ‖ev p * od p'‖ = ‖p‖ * ‖p'‖ := by simp [(evenEmbedding_apart_oddEmbedding p p').rank_mul]
  refine ⟨n * n', ev p * od p', IsIdempotentElem.mul_of_commute (commute_evenEmbedding_oddEmbedding ..) (IsIdempotentElem.map i _) (IsIdempotentElem.map i' _),
    by rw [norm, Nat.cast_mul, mul_mul_mul_comm, r, r', mul_one], by rw [Nat.cast_mul, mul_mul_mul_comm]; exact mul_le_mul b b' (by simp) (n.cast_nonneg.trans b),
    g • (ev z * od z'), Submodule.span_mono ?_ (copy_mem_span g (tens_subset_span (singleton_subset_iff.2 m) (singleton_subset_iff.2 m') (mul_mem_tens rfl rfl))),
    norm ▸ h.copy same g⟩
  rintro _ ⟨_, ⟨_, ⟨x, u, rfl⟩, _, ⟨y, v, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨⟨s, a, _, rfl, rfl⟩, t, b, _, rfl, rfl⟩ := And.intro (mem_tens.1 u) (mem_tens.1 v)
  exact mem_of_eq_of_mem (mid ..) (mul_mem_tens (mul_mem_tens a b) (by simp))

theorem IsThick.tens (h : IsThick k e c δ C μ A) {Θ : F →+* UltraPower F U} {J : Site ↪ Site}
    (h' : IsThick k Θ ((UltraPower.diag U).toRingHom.comp (moveHom J)) δ' C' μ' B) (pos : 0 < μ) (pos' : 0 < μ') (nonneg : 0 ≤ δ')
    (const : ∀ x, Θ (emb k F x) = .diag U (move J (emb k F x))) (fix : ∀ s ∈ A, Θ (ev (ev s)) = .diag U (move J (ev (ev s))))
    (agree : ∀ s ∈ B, termMap U e (Θ (od (ev s))) = termMap U c (Θ (od (ev s)))) :
    IsThick k ((termMap U e).comp Θ) ((UltraPower.diag U).toRingHom.comp (c.comp (moveHom J))) (δ + C * δ') (C * C') (μ * μ') (tens A B) := by
  obtain ⟨⟨n, p, i, r, b, z, m, h⟩, n', p', i', r', b', z', m', h'⟩ := And.intro h h'
  have closed {S : Subring F} {f : F →+* F} {A z p} (m : z ∈ span kᵐᵒᵖ (Variety.tens A {emb k F p})) (a : ∀ s ∈ A, f (ev s) ∈ S) (b : ∀ x, f (emb k F x) ∈ S) : f z ∈ S :=
    Submodule.span_induction (tens_subset.2 fun s m t (e : _ = _) => show f _ ∈ S by simpa [e] using mul_mem (a s m) (b (od p))) (by simp)
      (fun _ _ _ _ x y => map_add f .. ▸ add_mem x y) (fun _ _ _ x => by simpa using mul_mem x (b _)) m
  replace fix : Θ (ev z) = .diag U (move J (ev z)) :=
    closed (S := Θ.eqLocus ((UltraPower.diag U).toRingHom.comp (moveHom J))) m fix fun x => by simpa using const (ev x)
  replace agree : termMap U e (Θ (od z')) = termMap U c (Θ (od z')) := closed (S := ((termMap U e).comp Θ).eqLocus ((termMap U c).comp Θ)) m' agree fun x =>
    show termMap U e (Θ (move _ _)) = termMap U c (Θ (move _ _)) by simp only [← hom_move, const, termMap_diag, same]
  refine isThick_of_mul (fun x => by simp [const, ← hom_move, same]) i i' r r' b b' m m' fun a => ?_
  obtain ⟨w, eq⟩ : UltraPower.diag U (emb k F (move J (od (od p')))) ∣ Θ (od z') * .diag U (move J a) :=
    .mul_right (by rw [hom_move, ← const]; exact map_dvd Θ (by simpa using map_dvd od (Blur.ModuleRanks.Models.dvd_of_span m'))) _
  obtain ⟨w, rfl⟩ := UltraPower.mk_surjective U w
  obtain ⟨w, d, eq⟩ : ∃ w, (∀ i, emb k F (move J (od (od p'))) ∣ w i) ∧ Θ (od z') * .diag U (move J a) = .mk U w :=
    ⟨_, fun i => dvd_mul_right _ (w i), eq.trans (map_mul (UltraPower.mk U) ..).symm⟩
  have one : _ ≤ ‖UltraPower.mk U w‖ := eq ▸ (h'.copy (k := k) const _ : Fills _ _ _ _ (od z')) a
  have two := le_of_tendsto_of_tendsto' (((((UltraPower.tendsto_rank U w).const_mul _).const_sub _).div_const _).const_sub _)
    ((UltraPower.tendsto_rank U fun i => e (move J (ev z)) * c (w i)).const_mul _) fun j =>
      ((h.copy same _).copy same _ : Fills _ _ _ _ (move J (ev z))).corner same (n := n') (((IsIdempotentElem.map i' od).map od).map (moveHom J))
        (by simpa only [norm_hom] using r') (by obtain ⟨S, x, y⟩ := evenEmbedding_apart_oddEmbedding z (od p'); exact (lies_move J y).apart (lies_move J x) ((disjoint_image_iff J.injective).2 disjoint_compl_left)) (d j)
  rw [show ((termMap U e).comp Θ) (ev z * od z') * _ = .diag U (e (move J (ev z))) * termMap U c (.mk U w) by rw [← eq]; simp [fix, agree, mul_assoc],
    termMap_mk, ← UltraPower.mk_const, ← map_mul]
  have n0 : (0 : ℝ) < n' := pos_of_mul_pos_left (r' ▸ one_pos) (norm_nonneg _)
  refine le_of_mul_le_mul_left (le_trans ?_ two) n0
  have : δ' / μ ≤ ‖p‖ * (C * δ') := (div_le_iff₀ pos).2 (by nlinarith [mul_le_mul_of_nonneg_left b (mul_nonneg (norm_nonneg p) nonneg), congrArg (· * δ') r])
  grw [← one]
  linear_combination this + (‖p‖ * (1 - (δ + C * δ')) - (1 - δ') / μ) * r'

end FormsAsCovers.Summit.Diagonal.True
