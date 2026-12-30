import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.TrimmedRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SmallImage

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le mem_sup mem_sup_left mem_sup_right)
open scoped Pointwise ENNReal

local notation "I" => ℕ × ℕ × ℕ

namespace Seeds

variable {K F M : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup M] [Module Kᵐᵒᵖ M] {A V t : Set F} {s ε : ℝ} {κ n : ℕ}

theorem exists_diagonal_choice_eventually {α : Type} [Nonempty α] {p : ℕ → I → α → Prop} (h : ∀ n, ∀ᶠ q in tripleUltrafilter, ∃ x, ∀ k ≤ n, p k q x) : ∃ x : I → α, ∀ k, ∀ᶠ q in tripleUltrafilter, p k q (x q) := by
  obtain ⟨x, top⟩ := @Free.exists_tendsto I ℕ (fun q => {a : ℕ × α // ∀ k < a.1, p k q a.2}) (fun _ => ⟨(0, Classical.ofNonempty), by simp⟩) tripleUltrafilter _ atTop _ (fun _ a => a.1.1)
    fun _ m => let ⟨n, m⟩ := Filter.nonempty_of_mem m; (h n).mono fun _ ⟨x, h⟩ => ⟨⟨(n, x), fun k l => h k l.le⟩, m⟩
  exact ⟨(x · |>.1.2), fun k => (top.eventually_gt_atTop k).mono (x · |>.2 k)⟩

theorem exists_sources {X Y : Submodule Kᵐᵒᵖ M} (g : X.FG) (sat : Saturated Y) (p : 0 < n) (l : Rk X Y ≤ n) : ∃ (z : Fin n → M) (e : Fin n → K), (∀ j, z j ∈ X) ∧
    .ofReal (∑ j, ‖e j‖) ≤ Rk X Y ∧ X ≤ span Kᵐᵒᵖ (range fun j => op (e j) • z j) ⊔ Y := by
  obtain ⟨z, m, null⟩ := exists_generators g p l
  let _ : Consts K K := ⟨.id K⟩
  have : Serves K K := ⟨OpField.swaps⟩
  obtain ⟨e, sum, low⟩ := exists_complement (K := K) (F := K) (Y.mkQ <| z ·) .univ
  have quot (z : Fin n → M) : Rk (span Kᵐᵒᵖ ((Y.mkQ <| z ·) '' (Finset.univ : Finset (Fin n)))) ⊥ = Rk (span Kᵐᵒᵖ (range z)) Y := by
    rw [← image_image Y.mkQ, ← Submodule.map_span, Rk.map_bot]; simp
  rw [quot] at sum
  refine ⟨z, e, m, sum ▸ Rk.mono_left (span_le.2 (range_subset_iff.2 m)), sat.sup_of_field (Submodule.fg_span (finite_range _)) (Rk.zero_trans null ?_)⟩
  rw [Rk.sup_left, Rk.eq_zero (X := Y) (le_sup_of_le_right le_sup_right), add_zero]
  exact Rk_eq_zero_of_le (span_le.2 (range_subset_iff.2 fun j => Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩))) (by simp [sum])
    (sum.trans_le (low.trans_eq (quot fun j => op (e j) • z j)))

theorem exists_packed (f : t.Finite) (pos : 0 < κ) (size : HasFewFunctions K 0 (s * κ) t) (h : Under K ε V (tens A t)) (p : 0 < n) (l : s ≤ n) :
    ∃ (u : Fin n → F) (e : Fin n → K) (y : F) (γ : 𝔖), ∑ j, ‖e j‖ ≤ s ∧ ‖y‖ ≤ ε ∧ ∀ v ∈ span Kᵐᵒᵖ (ev '' V), ∃ c : Fin n → F,
      (∀ j, c j ∈ span Kᵐᵒᵖ ((γ • ·) '' (ev '' (ev '' A)))) ∧ ev y ∣ cut K F κ * (v - ∑ j, u j * (emb K F (e j) * c j)) := by
  obtain ⟨z, w, null, rank⟩ := size
  obtain rfl := norm_le_zero_iff.1 null
  have s0 := nonneg_of_mul_nonneg_left z (Nat.cast_pos.2 pos)
  replace rank : Rk (span Kᵐᵒᵖ (ev '' t)) (fat K κ ∅ 0) ≤ .ofReal s := by
    grw [Rk_fat_le_inv_mul, Submodule.span_empty, bot_sup_eq, rank, ← ENNReal.ofReal_mul (by positivity), mul_comm, mul_inv_cancel_right₀ (by positivity)]
  obtain ⟨z, e, -, sum, le⟩ := exists_sources (Submodule.fg_span (f.image ev))
    (by simpa only [fat, image_empty, Submodule.span_empty, bot_sup_eq] using (Free.saturated_ideal _).comap _) p (rank.trans (by simpa))
  obtain ⟨l, y, γ, small, h⟩ := h
  obtain ⟨θ, k⟩ := exists_halves (F := F) γ 1
  let u (j) := Free.rest (z j)
  let N (u : Fin n → F) (A : Set F) (y : F) := (⨆ j, (span Kᵐᵒᵖ A).map (lmul K (u j))) ⊔ (ideal K y).comap (lmul K (cut K F κ))
  have iff {u A y v} : v ∈ N u A y ↔ ∃ c : Fin n → F, (∀ j, c j ∈ span Kᵐᵒᵖ A) ∧ y ∣ cut K F κ * (v - ∑ j, u j * c j) := by
    refine ⟨fun m => ?_, fun ⟨c, m, d⟩ => mem_sup.2 ⟨_, Submodule.sum_mem_iSup fun j => ⟨_, m j, rfl⟩, _, d, add_sub_cancel ..⟩⟩
    obtain ⟨a, i, b, d, rfl⟩ := mem_sup.1 m
    obtain ⟨c, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) _ a).1 (by simpa only [Finset.mem_univ, iSup_pos] using i)
    choose x m e using fun j => (c j).2
    exact ⟨x, m, by simpa [← e] using d⟩
  have main : span Kᵐᵒᵖ (ev '' tens A t) ≤ N (fun j => u j * emb K F (Free.rest (e j))) (ev '' (ev '' A)) 0 := span_le.2 <| image_subset_iff.2 <| tens_subset.2 fun a i b j => by
    obtain ⟨_, m, w, d, eq⟩ := mem_sup.1 (le (subset_span ⟨b, j, rfl⟩))
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
    refine iff.2 ⟨_, fun j => Submodule.smul_mem _ (op (Free.rest (c j).unop)) (subset_span ⟨_, ⟨a, i, rfl⟩, rfl⟩), zero_dvd_iff.2 ?_⟩
    replace d : cut K F κ * w = 0 := by simpa using Free.mem_fat_iff_cut_mul_dvd.1 d
    have := congr(Free.rest ($d) * ev (ev a))
    rw [eq_sub_of_add_eq' eq, map_mul, (Free.rest_spec _ 0).2.1, mul_assoc, map_sub, sub_mul, ← (Free.rest_spec a (ev b)).2.2.eq, (Free.rest_spec b 0).1] at this
    simpa [Finset.sum_mul, ← Free.rest_emb, (Free.rest_spec a _).2.2.eq, mul_assoc, u] using this
  refine ⟨fun j => ev l * θ • u j, fun j => θ • Free.rest (e j), y, θ, by simpa [ENNReal.ofReal_le_ofReal_iff s0] using sum.trans rank, small, fun v m => ?_⟩
  simp only [← mul_assoc _ (emb K F _)]
  refine iff.1 (span_le.2 (image_subset_iff.2 fun v m => ?_) m)
  obtain ⟨b, i, d⟩ := h v m
  obtain ⟨c, m, eq⟩ := iff.1 (main (ev_mem_span i))
  refine iff.2 ⟨_, fun j => copy_mem_span θ (m j), ((map_dvd ev d).mul_right (cut K F κ)).trans (dvd_of_eq ?_)⟩
  rw [zero_dvd_iff, mul_sub, sub_eq_zero] at eq
  rw [(commute_evenEmbedding_oddEmbedding ..).eq, map_sub, mul_sub, mul_sub, sub_right_inj]
  simpa only [smul_mul', (k b).1, (k _).2, one_smul, Finset.smul_sum, Finset.mul_sum, ev_left_comm, map_mul, map_smul, mul_assoc] using congr(ev l * θ • $eq)

theorem tendsto_single {E α : Type} [AddCommGroup E] [Module ℚ E] {X : Pads K E} {D} {l : Filter α} {N : α → Set X.F} {p : α → X.F} (h : Tendsto N l (X.sections D))
    (m : ∀ a, p a ∈ span Kᵐᵒᵖ (N a)) : Tendsto (fun a => ({p a} : Set X.F)) l (X.sections D) := X.tendsto_sections.2 ⟨by simp, fun t z ε p =>
  ((X.tendsto_sections.1 h).2 t z ε p).mono fun a h => h.mono fun _ => (excess_le_of_span (tens_subset_span (singleton_subset_iff.2 (m a)) subset_span) subset_span).trans⟩

def outer (q : I) : ℕ × ℕ := (q.1, q.2.1)

theorem eventually_outer {p : I → Prop} : (∀ᶠ q in tripleUltrafilter, p q) ↔ ∀ᶠ i : ℕ × ℕ in iteratedPairUltrafilter, ∀ᶠ m in late, p (i.1, i.2, m) := .rfl

theorem tendsto_outer : Tendsto outer tripleUltrafilter iteratedPairUltrafilter := fun _ m => eventually_outer.2 (Eventually.mono m fun _ h => .of_forall fun _ => h)

variable (F) in
theorem exists_raise : ∃ φ : UltraPower (UltraPower F late) late →ₒ UltraPower F tripleUltrafilter, ∀ z, φ (mk₂ z) = .mk tripleUltrafilter (z <| outer ·) := by
  let ψ := (UltraPower.mk tripleUltrafilter).comp (RingHom.pi fun q => Pi.evalRingHom (fun _ => F) (outer q))
  have norm (z) : ‖ψ z‖ = ‖mk₂ z‖ := tendsto_nhds_unique (UltraPower.tendsto_rank ..) ((tendsto_mk₂ z).comp tendsto_outer)
  let φ := mk₂.liftOfSurjective mk₂_surjective ⟨ψ, fun z e => norm_eq_zero.1 ((norm z).trans (norm_eq_zero.2 (RingHom.mem_ker.1 e)))⟩
  have e (z) : φ (mk₂ z) = .mk tripleUltrafilter (z <| outer ·) := RingHom.liftOfRightInverse_comp_apply ..
  exact ⟨⟨φ, fun g => mk₂_surjective.forall.2 fun z => by change φ _ = g • φ _; rw [smul_mk₂, e, e, UltraPower.smul_mk], norm_hom φ⟩, e⟩

def raise : UltraPower (UltraPower F late) late →ₒ UltraPower F tripleUltrafilter := (exists_raise F).choose

theorem raise_mk (z : ℕ × ℕ → F) : raise (mk₂ z) = .mk tripleUltrafilter (z <| outer ·) := (exists_raise F).choose_spec z

def twice (φ : K →ₒ F) : UltraPower (UltraPower K late) late →ₒ UltraPower (UltraPower F late) late := UltraPower.map late (UltraPower.map late φ)

omit [Consts K F] in
theorem twice_mk (φ : K →ₒ F) (z) : twice φ (mk₂ z) = mk₂ (φ <| z ·) := by simp [twice, mk₂_apply]

end Seeds

namespace Fibration

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (B : Fibration X) {b : ℕ} {s r δ Λ : ℝ}

def wide (b : ℕ) : Set (UltraPower X.F tripleUltrafilter) :=
  {φ | ∃ p : I → B.Ω, Tendsto (fun q => ({p q} : Set B.Ω)) tripleUltrafilter (B.chart.variety.sections ((b : ℝ) • B.cube)) ∧ .mk tripleUltrafilter (emb B.Ω X.F <| p ·) = φ}

variable {B} (S : B.Square)

theorem const_mul_wide {φ} (c) : φ ∈ B.wide b → emb (UltraPower X.k tripleUltrafilter) _ c * φ ∈ B.wide b := by
  rintro ⟨p, h, rfl⟩
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective tripleUltrafilter c
  refine ⟨fun q => emb X.k B.Ω (c q) * p q, tendsto_single (X := B.chart.variety.toPads) (N := fun q => {p q} ∪ (emb X.k B.Ω (c q) * ·) '' {p q})
    (fun _ m => (h.eventually (Seeds.eventually_const _ m)).mono fun q h => h (c q)) fun _ => subset_span (.inr ⟨_, rfl, rfl⟩), ?_⟩
  rw [emb_mk, ← map_mul]; simp [B.tower, Pi.mul_def]

theorem smul_wide {φ} (γ : 𝔖) : φ ∈ B.wide b → γ • φ ∈ B.wide b := fun ⟨p, h, e⟩ =>
  ⟨(γ • p ·), fun _ m => (h.eventually (Free.eventually_copy m)).mono fun _ h => by simpa using h γ, by simp [← e, UltraPower.smul_mk, map_smul]⟩

namespace Square

theorem x_emb (c : X.k) : S.x (emb X.k X.F c) = S.y (emb X.k X.F c) := let ⟨a, e⟩ := B.ground_le ⟨c, rfl⟩; e ▸ S.agree a

theorem x_base (c : B.Ω) : S.x (emb B.Ω X.F c) = S.y (emb B.Ω X.F c) := let ⟨a, e⟩ := B.le ⟨c, rfl⟩; e ▸ S.agree a

theorem hasFewFunctions_image {N : Set X.F} (h : HasFewFunctions B.L δ r N) : HasFewFunctions X.F δ r (S.x '' N) := h.map (emb B.L X.F).toRingHom S.x.toRingHom S.agree

theorem mem_span {N : Set X.F} {z} (m : z ∈ span B.Lᵐᵒᵖ N) : S.x z ∈ span X.Fᵐᵒᵖ (S.x '' N) :=
  map_mem_span (emb B.L X.F).toRingHom S.x.toRingHom.toAddMonoidHom (by simp [S.agree]) m

variable {κ : I → ℕ} {V : I → Set X.F}

theorem dimLe (pos : ∀ q, 0 < κ q) (h : ∀ η > 0, ∀ᶠ q in tripleUltrafilter, HasFewFunctions B.L η (s * κ q) (V q)) : DimLe X.F tripleUltrafilter κ (S.x '' V ·) (fun _ => ∅) s :=
  .of_near (let ⟨q, h⟩ := (h 1 one_pos).exists; nonneg_of_mul_nonneg_left h.1 (mod_cast pos q)) fun η p => (h η p).mono fun q h =>
    by simpa using ((S.hasFewFunctions_image h).weaken le_rfl (show _ ≤ κ q * (s + η) by nlinarith [(κ q).cast_nonneg (α := ℝ)])).2

theorem le_Rk (pos : ∀ q, 0 < κ q) (f : ∀ q, (V q).Finite) (h : DimLe X.F tripleUltrafilter κ (S.x '' V ·) (fun _ => ∅) s) (p : 0 < δ)
    (no : ∀ᶠ q in tripleUltrafilter, ¬HasFewFunctions B.L δ (r * κ q) (V q)) : .ofReal r ≤ Rk (Ambient.of X.F tripleUltrafilter κ (S.x '' V ·)) ⊥ := by
  by_contra! lt
  obtain ⟨t, t0, l, u⟩ := ENNReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨u, r0⟩ := ENNReal.ofReal_lt_ofReal_iff'.1 u
  obtain ⟨q, no, k⟩ := (no.and (Ambient.dimLe_of_Rk pos (fun q => (f q).image _) (fun _ => finite_empty) h t0 (by rw [Ambient.of_empty]; exact l.le) _ (div_pos r0 p) _
    (half_pos (sub_pos.2 u)))).exists
  have := pos q
  exact no ((HasFewFunctions.of_excess (Λ := κ q * (r / δ)) (by positivity) ((S.le (f q) (by positivity)).trans_lt (lt_of_mul_lt_mul_left
    (k.trans_lt (by rw [div_mul_cancel₀ _ p.ne']; linarith)) (by positivity)))).weaken le_rfl (le_of_eq (by field_simp)))

variable (X) in
theorem exists_tilt (κ : ℕ) : ∃ a : X.F, IsUnit a ∧ corner X.F κ * a = a * emb X.k X.F (corner X.k κ) :=
  exists_conjugate corner_spec.1 (by rw [← map_mul, corner_spec.1]) (by simp [corner_spec.2])

def tilt (κ : ℕ) : X.F := (exists_tilt X κ).choose

variable (κ) in
def vec : (I → S.G) →+ Ambient X.F S.G tripleUltrafilter κ := (Ambient.mk ..).comp (.mulLeft fun q => od (S.y (tilt (κ q))))

theorem vec_apply (z) : S.vec κ z = Ambient.mk X.F tripleUltrafilter κ fun q => od (S.y (tilt (κ q))) * z q := rfl

theorem mk_smul_vec (f z : I → S.G) : UltraPower.mk tripleUltrafilter f • S.vec κ z = S.vec κ fun q => ev (f q) * z q := by simp only [vec_apply, Ambient.mk_smul, ev_left_comm]

theorem op_vec (φ : I → X.F) (z) : op (UltraPower.mk tripleUltrafilter φ) • S.vec κ z = S.vec κ fun q => z q * S.y (φ q) := by simp only [vec_apply, Ambient.op_smul, mul_assoc]

theorem od_mul_mem_span_ev (a : X.F) {N : Set S.G} {z} (m : z ∈ span X.Fᵐᵒᵖ (ev '' N)) : od (S.y a) * z ∈ span X.Fᵐᵒᵖ (ev '' N) :=
  map_oddEmbedding S.y a ▸ const_mul_mem ((lies_range_odd_oddEmbedding a).mono disjoint_halves.subset_compl_left) (forall_mem_image.2 fun _ _ => lies_ev _) m

theorem exists_vec : ∃ a : I → X.F, ∀ z, (S.vec κ fun q => od (S.y (a q)) * z q) = Ambient.mk X.F tripleUltrafilter κ z := by
  choose a e using fun q => (exists_tilt X (κ q)).choose_spec.1.exists_right_inv
  exact ⟨a, fun z => by simp only [vec_apply, ← mul_assoc, ← map_mul, tilt, e, map_one, one_mul]⟩

theorem vec_surjective : Function.Surjective (S.vec κ) := let ⟨_, e⟩ := S.exists_vec (κ := κ); (Ambient.mk_surjective _ _ _).forall.2 fun z => ⟨_, e z⟩

theorem mem_of {N : I → Set S.G} {v} : v ∈ Ambient.of X.F tripleUltrafilter κ N ↔ ∃ z : I → S.G, (∀ q, z q ∈ span X.Fᵐᵒᵖ (ev '' N q)) ∧ S.vec κ z = v :=
  ⟨fun ⟨z, m, k⟩ => let ⟨a, e⟩ := S.exists_vec (κ := κ); ⟨_, fun q => S.od_mul_mem_span_ev (a q) (m q), (e z).trans k⟩, fun ⟨_, m, k⟩ => ⟨_, fun q => S.od_mul_mem_span_ev _ (m q), k⟩⟩

theorem size_tilt (κ z) : size X.F κ (od (S.y (tilt κ)) * z) = κ * excess X.F κ {S.y (cut X.k X.F κ) * z} ∅ := by
  obtain ⟨a, e : _ * tilt κ = _⟩ := (exists_tilt X κ).choose_spec.1.exists_left_inv
  rw [size, ← mul_assoc, ← map_mul, ← map_mul, show corner X.F κ * tilt κ = tilt κ * _ from (exists_tilt X κ).choose_spec.2, map_oddEmbedding]
  refine congrArg _ (le_antisymm (le_of_eq_of_le ?_ (excess_lmul (od (S.y (tilt κ))) ..)) (le_of_eq_of_le ?_ (excess_lmul (od (S.y a)) ..))) <;>
    simp only [image_singleton, image_empty, ← mul_assoc, ← map_mul, e, one_mul]

theorem vec_eq_zero {z} : S.vec κ z = 0 ↔ Tendsto (fun q => κ q * excess X.F (κ q) {S.y (cut X.k X.F (κ q)) * z q} ∅) tripleUltrafilter (𝓝 0) := by
  simp only [vec_apply, Ambient.mk_eq_zero, size_tilt]

theorem vec_eq {z w y : I → S.G} (small : Tendsto (‖y ·‖) tripleUltrafilter (𝓝 0)) (h : ∀ᶠ q in tripleUltrafilter, ev (y q) ∣ S.y (cut X.k X.F (κ q)) * (z q - w q)) : S.vec κ z = S.vec κ w := by
  rw [← sub_eq_zero, ← map_sub]
  refine S.vec_eq_zero.2 (squeeze_zero' (.of_forall fun _ => S.size_tilt .. ▸ size_nonneg _) (h.mono fun q ⟨x, e⟩ =>
    le_of_eq_of_le ?_ (size_ev_le_norm (K := X.F) (n := κ q) _ (od (S.y (tilt (κ q))) * x))) small)
  rw [ev_left_comm, size_tilt, ← e, ← mul_assoc, ← map_mul, cut, ← map_mul, ← map_mul, corner_spec.1]; rfl

structure _root_.FormsAsCovers.Summit.Diagonal.Fibration.Packing (B : Fibration X) (n : ℕ) where
  u : Fin n → X.F
  e : Fin n → X.k
  y : X.F
  N : Set B.Ω

variable {n : ℕ}

def Solves (x : B.Packing n) (κ : ℕ) (z : S.G) (c : Fin n → X.F) : Prop := ev (S.x x.y) ∣ S.y (cut X.k X.F κ) * (z - ∑ j, S.x (x.u j) * S.y (emb X.k X.F (x.e j) * c j))

theorem exists_packing {D W} (m : W ∈ B.chart.variety.sections D) (p : 0 < n) (l : s ≤ n) : ∃ U ∈ B.chart.variety.sections D, ∀ ⦃η V⦄ ⦃κ : ℕ⦄, 0 < κ →
    B.Bounded U η (s * κ) V → ∃ x : B.Packing n, ∑ j, ‖x.e j‖ ≤ s ∧ ‖x.y‖ ≤ η ∧ x.N ∈ W ∧
      ∀ v ∈ span X.kᵐᵒᵖ (ev '' V), ∃ c : Fin n → span X.kᵐᵒᵖ x.N, S.Solves x κ (S.x v) (emb B.Ω X.F <| c ·) := by
  have lim : Tendsto (fun N : Set B.Ω => ev '' N) (B.chart.variety.sections D) (B.chart.variety.sections D) := fun _ m =>
    ((B.chart.variety.eventually_finite _).and (Free.eventually_copy m)).mono fun _ h => let ⟨γ, e⟩ := exists_move_on even h.1.countable; mem_of_eq_of_mem (image_congr e) (h.2 γ)
  refine ⟨_, (lim.comp lim).eventually (Free.eventually_copy m), fun η V κ pos ⟨N, m, t, ft, size, under⟩ => ?_⟩
  obtain ⟨u, e, y, γ, sum, small, h⟩ := exists_packed ft pos size under p l
  refine ⟨⟨u, e, y, _⟩, sum, small, m γ, fun v i => ?_⟩
  obtain ⟨c, m, d⟩ := h v i
  obtain ⟨φ, eq⟩ : ∃ φ : B.Ω →ₗ[X.kᵐᵒᵖ] X.F, ⇑φ = emb B.Ω X.F := ⟨⟨⟨emb B.Ω X.F, map_add _⟩, by simp [B.tower]⟩, rfl⟩
  have this (j) : c j ∈ (span X.kᵐᵒᵖ ((γ • ·) '' (ev '' (ev '' N)))).map φ := by rw [Submodule.map_span, eq]; simpa only [image_image, map_smul, map_ev] using m j
  choose p m k using this
  refine ⟨fun j => ⟨p j, m j⟩, ?_⟩
  simpa [Solves, ← k, eq, S.x_emb, S.x_base] using map_dvd S.x d

theorem exists_solves {x : B.Packing n} {κ N z} (h : ∀ z ∈ N, ∃ c, S.Solves x κ z c) (m : z ∈ span X.Fᵐᵒᵖ N) : ∃ c, S.Solves x κ z c := by
  refine Submodule.span_induction h ⟨0, by simp [Solves]⟩ (fun _ _ _ _ ⟨c, i⟩ ⟨e, j⟩ => ⟨c + e, ?_⟩) (fun t _ _ ⟨c, i⟩ => ⟨(c · * t.unop), ?_⟩) m
  · simpa only [Solves, Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib, add_sub_add_comm] using dvd_add i j
  · simpa only [Solves, smul_eq, mul_assoc, sub_mul, Finset.sum_mul, map_mul] using Dvd.dvd.mul_right i (S.y t.unop)

theorem vec_of_solves {x : I → B.Packing n} {z : I → S.G} {c : I → Fin n → X.F} (small : Tendsto (fun q => ‖(x q).y‖) tripleUltrafilter (𝓝 0))
    (h : ∀ᶠ q in tripleUltrafilter, S.Solves (x q) (κ q) (z q) (c q)) :
    S.vec κ z = ∑ j, op (emb (UltraPower X.k tripleUltrafilter) (UltraPower X.F tripleUltrafilter) (.mk tripleUltrafilter (x · |>.e j)) * .mk tripleUltrafilter (c · j)) • S.vec κ fun q => S.x ((x q).u j) := by
  rw [S.vec_eq (by simpa only [OpHom.rank_map]) h]
  simp only [emb_mk, ← map_mul (UltraPower.mk tripleUltrafilter), op_vec, ← map_sum, Finset.sum_fn, Pi.mul_apply]

theorem exists_free (pos : ∀ q, 0 < κ q) (h : ∀ η > 0, ∀ W ∈ B.chart.variety.sections ((b : ℝ) • B.cube), ∀ᶠ q in tripleUltrafilter, B.Bounded W η (s * κ q) (V q)) :
    ∃ (n : ℕ) (u : Fin n → Ambient X.F S.G tripleUltrafilter κ) (e : Fin n → UltraPower X.k tripleUltrafilter), ∑ j, ‖e j‖ ≤ s ∧
      Ambient.of X.F tripleUltrafilter κ (S.x '' V ·) ≤ span _ (range fun j => op (emb _ (UltraPower X.F tripleUltrafilter) (e j)) • u j) ∧
      ∀ w : I → X.F, (∀ q, w q ∈ span X.kᵐᵒᵖ (ev '' V q)) → ∃ c : Fin n → UltraPower X.F tripleUltrafilter, (∀ j, c j ∈ B.wide b) ∧
        S.vec κ (S.x <| w ·) = ∑ j, op (emb _ (UltraPower X.F tripleUltrafilter) (e j) * c j) • u j := by
  have (C : Pads X.k B.V) (D) : (C.sections D).IsCountablyGenerated := inferInstance
  obtain ⟨W, basis⟩ := @exists_antitone_basis _ _ (this B.chart.variety.toPads ((b : ℝ) • B.cube))
  obtain ⟨n, n0, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop s)).exists
  have : Nonempty (B.Packing n) := ⟨0, 0, 0, ∅⟩
  obtain ⟨x, k⟩ := exists_diagonal_choice_eventually (p := fun k q (x : B.Packing n) => ∑ j, ‖x.e j‖ ≤ s ∧ ‖x.y‖ ≤ 1 / (k + 1) ∧ x.N ∈ W k ∧
      ∀ v ∈ span X.kᵐᵒᵖ (ev '' V q), ∃ c : Fin n → span X.kᵐᵒᵖ x.N, S.Solves x (κ q) (S.x v) (emb B.Ω X.F <| c ·)) fun j =>
    let ⟨U, m, k⟩ := S.exists_packing (basis.mem j) n0 large
    (h _ (Nat.one_div_pos_of_nat (n := j)) U m).mono fun q b => (k (pos q) b).imp fun _ h _ l => ⟨h.1, h.2.1.trans (Nat.one_div_le_one_div l), basis.2 l h.2.2.1, h.2.2.2⟩
  have small : Tendsto (fun q => ‖(x q).y‖) tripleUltrafilter (𝓝 0) := Metric.tendsto_nhds.2 fun ε p =>
    let ⟨j, l⟩ := exists_nat_one_div_lt p; (k j).mono fun _ h => by simpa using h.2.1.trans_lt l
  refine ⟨n, fun j => S.vec κ fun q => S.x ((x q).u j), fun j => .mk tripleUltrafilter (x · |>.e j),
    le_of_tendsto (tendsto_finsetSum _ fun _ _ => UltraPower.tendsto_rank ..) ((k 0).mono fun _ h => h.1), fun v i => ?_, fun w m => ?_⟩
  · obtain ⟨z, m, rfl⟩ := S.mem_of.1 i
    obtain ⟨c, e⟩ := ((k 0).mono fun q h => S.exists_solves (x := x q) (κ := κ q) (forall_mem_image.2 (forall_mem_image.2 fun v i =>
      let ⟨_, d⟩ := h.2.2.2 _ (subset_span ⟨v, i, rfl⟩); ⟨_, map_ev S.x v ▸ d⟩)) (m q)).choice
    rw [S.vec_of_solves small e]
    exact Submodule.sum_mem _ fun j _ => by rw [MulOpposite.op_mul, mul_smul]; exact Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
  obtain ⟨c, e⟩ := Filter.skolem.1 ((k 0).mono fun q h => h.2.2.2 _ (m q))
  exact ⟨_, fun j => ⟨(c · j), tendsto_single (basis.1.tendsto_right_iff.2 fun j _ => (k j).mono fun _ h => h.2.2.1) (c · j |>.2), rfl⟩, S.vec_of_solves small e⟩

end Square

end Fibration

end FormsAsCovers.Summit.Diagonal
