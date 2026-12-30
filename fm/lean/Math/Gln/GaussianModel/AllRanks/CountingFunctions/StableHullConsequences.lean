import Gln.GaussianModel.AllRanks.CountingFunctions.StableHulls

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω}

theorem sup_inf_of_on {S : Set Site} {C K P : Ω.Sub Unit} (c : On S C) (o : On S K) (p : On Sᶜ P) : (C ⊔ K) ⊓ P = C ⊓ P ⊔ K ⊓ P := by
  have e {C : Ω.Sub Unit} (c : On S C) : rk (C ⊓ P) = rk C * rk P := by simpa using excess_inf_eq_mul_rk₂ c (On S).bot p
  have h := rk_sup_add_inf (C ⊓ P) (K ⊓ P)
  rw [← inf_inf_distrib_right, e c, e o, e ((On S).inf c o)] at h
  exact (eq_of_le_of_rk_le (sup_le (by gcongr; simp) (by gcongr; simp)) (le_of_eq (by linear_combination e ((On S).sup c o) + rk P * rk_sup_add_inf C K - h))).symm

@[simp] theorem sysMap_id (X : Sys Ω) : sysMap (.id Ω) X = X := X.sys_source

variable [Complete Ω]

section
variable {X Y P W S N : Sys Ω} {ε ρ Λ Λ' : ℝ}

theorem exists_sup_minimiser (y : Y.IsSub k X) (x : X.Over k ⊤) (p : 0 < Λ') : ∃ K : Sys Ω, K.IsSub k X ∧ X.size - K.size ≤ X.raw k Λ' - Y.raw k Λ' ∧
    ∀ (M : Sys Ω) Λ, M.Over k ⊤ → 0 ≤ Λ → K.rank * (M * K).hull k Λ ≤ Y.rank * (M * Y).hull k Λ + Λ * (X.raw k Λ' / Λ') := by
  obtain ⟨C, N, A, c, le, rfl, rfl⟩ := y
  obtain ⟨K, i⟩ : ∃ K, IsMinimiser k Λ' N A K := ⟨_, isMinimiser (Sys.over_sys.1 x).1 p.le A⟩
  refine ⟨_, Sys.isSub_sys (k.sup c i.mem) (sup_le le i.le) A, ?_, fun M Λ m l => ?_⟩
  · simp only [Sys.size_sys, Sys.raw_sys_eq_unnormalisedHull]
    linarith [i.eq, rawHull_le (N := C) (A := A) p.le i.mem, excess_of_ge₂ i.le, show exc C K = rk (C ⊔ K) - rk K from rfl]
  · simp only [Sys.rank_sys, Sys.raw_sys_eq_unnormalisedHull, mul_comm M]
    grw [← (le_div_iff₀' p).2 i.mul_share_le, Sys.excess_mul_hull_mul (k.sup c i.mem) m l, Sys.excess_mul_hull_mul c m l, div_add' _ _ _ m.pos.ne']
    refine div_le_div_of_nonneg_right ?_ m.pos.le
    obtain ⟨P, B, S, oc, ok, a, -, op, b, rfl⟩ := M.exists_apart₄ C K A A
    rw [sys_mul ((On S).sup oc ok) a op b, sys_mul oc a op b, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, sup_inf_of_on oc ok op, mul_assoc, ← excess_inf_sup_of_on_compl₂ ok a op b]
    grw [unnormalisedHull_sup_le l, unnormalisedHull_le_mul (k.inf i.mem (Sys.over_sys.1 m).1) l]

theorem Controls.le_of_mul (h : Controls k ε ρ (P * W) S) (r : k.Rich) (p : P.Over k ⊤) (w : W.Over k ⊤) (s : S.Over k ⊤) (n : N.Over k ⊤) (e0 : 0 ≤ ε)
    (r0 : 0 ≤ ρ) (y : Y.IsSub k (P * N)) (l : 0 ≤ Λ) (l' : 0 < Λ') :
    (S * N).hull k Λ ≤ Y.rank / (P * N).rank * (S * (W * Y)).hull k Λ + (8 * ε + (P * (W * N)).hull k Λ' / Λ') * Λ +
      (1 + ε) * ρ * ((P * (W * N)).hull k Λ' - (P * N).hull k Λ' + ((P * N).size - Y.size) / (P * N).rank) := by
  have x := p.mul n
  obtain ⟨K, sub, c, le⟩ := exists_sup_minimiser (y.mul_left w.source) (w.mul x) l'
  have a := @h N K Λ n
  rw [mul_assoc, mul_left_comm P] at a
  rw [mul_left_comm P]
  generalize P * N = X at *
  have := x.pos
  have := w.pos
  have b := le S Λ s l
  have e := Sys.unnormalizedHull_le_mul r y.source w.source l'.le
  have f := y.unnormalizedHull_le_add l'.le
  rw [mul_comm Y] at e
  simp only [(w.mul x).raw_eq_rank_mul_hull, x.raw_eq_rank_mul_hull, Sys.rank_mul] at a b c f
  have h₁ : K.rank / (W.rank * X.rank) * (S * K).hull k Λ ≤ Y.rank / X.rank * (S * (W * Y)).hull k Λ + (W * X).hull k Λ' / Λ' * Λ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; exact b.trans_eq (by field_simp)
  have h₂ : ((W * X).size - K.size) / (W.rank * X.rank) ≤ (W * X).hull k Λ' - X.hull k Λ' + (X.size - Y.size) / X.rank := by
    field_simp; linear_combination c + e + W.rank * f
  linear_combination a sub l + h₁ + (1 + ε) * ρ * h₂

end

theorem le_of_small {a : ℝ} {f : ℝ → ℝ} (h : ∀ ε > 0, ε ≤ 1 / 2 → a ≤ f ε) (c : Continuous f) : a ≤ f 0 :=
  ge_of_tendsto ((c.tendsto 0).mono_left nhdsWithin_le_nhds) (Eventually.mono (Ioc_mem_nhdsGT one_half_pos) fun ε m => h ε m.1 m.2)

namespace Stable
variable {I : Type} {φ : Scaling k} {H H' : Sizes k} {𝒰 : Ultrafilter I} {d : ℕ} (𝓢 : Stable φ H 𝒰 d)
  {N P T Y Z W : I → Sys Ω} {κ : I → ℝ} {Λ ε σ c v v' : ℝ}

structure Efficient (T : I → Sys Ω) (κ : I → ℝ) : Prop where
  «over» : Systems k 𝒰 T
  pos (n) : 0 < κ n
  full : ∃ u > 0, u ≤ hullIn k 𝒰 T κ u ∧ ∀ Λ ≥ 0, 𝓢.hull T Λ ≤ u
  large {ε : ℝ} : 0 < ε → ∃ M v, Systems k 𝒰 M ∧ 0 < v ∧ v ≤ 𝓢.hull M v ∧ hullIn k 𝒰 (T * M) κ (2 * v) < hullIn k 𝒰 (T * M) κ v + ε * v

theorem efficient (𝓢' : Stable φ H' 𝒰 d) (γ : SitedFieldEmbedding Ω Ω) (const : ∀ A : Ω.Sub Unit, k A → γ A = A)
    (comm : ∀ t > 0, ∀ A : Ω.Sub Unit, γ (φ.emb t A) = φ.emb t (γ A)) (neg : H.Negligible 𝒰 fun n => sysMap γ (P n)) (w : H'.Bounded 𝒰 W)
    (v0 : 0 < v) (v0' : 0 < v') (e : ∀ Λ ≥ 0, 𝓢.hull (fun n => sysMap γ (W n)) Λ = min v Λ) (e' : ∀ Λ ≥ 0, 𝓢'.hull W Λ = min v' Λ) (a : ℤ)
    (b : 𝓢'.Reads P κ (φ.dyadic W a)) (b' : ∀ c, 𝓢'.Reads P κ (φ.dyadic W a * φ.dyadic W c)) :
    𝓢.Efficient (fun n => sysMap γ ((P * φ.dyadic W a) n)) fun n => v' / v * κ n := by
  have ov {X : I → Sys Ω} (x : Systems k 𝒰 X) : Systems k 𝒰 fun n => sysMap γ (X n) := x.mono fun _ => over_sysMap const
  have x := w.systems
  have vol (a : ℤ) {Λ} (l : 0 ≤ Λ) : 𝓢.hull (fun n => sysMap γ (φ.dyadic W a n)) Λ = min ((2 ^ a) ^ d * v) Λ := by
    rw [← 𝓢.hull_dyadic_min (ov x) e a l]; congr 1; ext n
    obtain ⟨N, A, h⟩ := (W n).exists_rep
    simp only [Scaling.dyadic, ← h, φ.flow_sys, sysMap_sys, comm (2 ^ a) (by positivity)]
  have read {X Λ} (b : 𝓢'.Reads P κ X) (l : 0 ≤ Λ) :
      hullIn k 𝒰 (fun n => sysMap γ ((P * X) n)) (fun n => v' / v * κ n) (Λ * v) = 𝓢'.hull X (Λ * v') / v' * v := by
    rw [hullIn_unit (ov b.systems) b.pos (by positivity) (by positivity), ← b.eq (by positivity), show v' / v * (Λ * v) = Λ * v' by field_simp]
    simp only [hullIn, hull_sysMap const]; rw [div_div_eq_mul_div, mul_div_right_comm]
  refine ⟨ov b.systems, fun n => mul_pos (by positivity) (b.pos n), ⟨(2 ^ a) ^ d * v, by positivity, ?_, fun Λ l => ?_⟩, fun {ε} p => ?_⟩
  · rw [read b (by positivity), 𝓢'.hull_dyadic_min x e' a (by positivity), min_self, mul_div_cancel_right₀ _ v0'.ne']
  · simp only [Pi.mul_apply, map_mul]
    exact ((𝓢.hull_negligible neg (ov b.over) l).trans (vol a l)).trans_le (min_le_left ..)
  obtain ⟨g, lt⟩ := ((𝓢'.tendsto_hull_dyadic (Λ := 2 * v') w x (by positivity)).eventually_lt_const
    ((e' _ (by positivity)).trans_lt ((min_le_left ..).trans_lt (lt_add_of_pos_right _ (mul_pos p v0'))))).exists
  refine ⟨_, (2 ^ (a - g)) ^ d * v, ov (x.dyadic φ (a - g)), by positivity, by rw [vol _ (by positivity), min_self], ?_⟩
  have hi := 𝓢'.hull_dyadic (Λ := 2 * v') ((x.dyadic φ g).mul x) (a - g) (by positivity)
  have lo := 𝓢'.hull_le_mul_left (Λ := (2 ^ (a - g)) ^ d * v') (x.dyadic φ (a - g)) (x.dyadic φ a) (by positivity)
  rw [φ.dyadic_mul, φ.dyadic_dyadic, sub_add_cancel, mul_left_comm, ← mul_assoc] at hi
  rw [𝓢'.hull_dyadic_min x e' _ (by positivity), min_self] at lo
  rw [show ((fun n => sysMap γ ((P * φ.dyadic W a) n)) * fun n => sysMap γ (φ.dyadic W (a - g) n)) =
    fun n => sysMap γ ((P * (φ.dyadic W a * φ.dyadic W (a - g))) n) by ext; simp [mul_assoc], ← mul_assoc 2, read (b' _) (by positivity), read (b' _) (by positivity), hi]
  grw [← lo]
  exact lt_of_lt_of_eq (b := (2 ^ (a - g)) ^ d * (v' + ε * v') / v' * v) (by gcongr) (by field_simp)

namespace Efficient
variable {𝓢} (e : 𝓢.Efficient T κ)
include e

theorem controls (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2) (x : Systems k 𝒰 N) (y : Systems k 𝒰 Y) :
    ∃ S κ', 𝓢.Reads S κ' N ∧ 𝓢.Reads S κ' Y ∧ ∀ᶠ n in 𝒰, Controls k ε (κ' n / κ n) (T n) (S n) := by
  obtain ⟨u, u0, full, few⟩ := e.full
  obtain ⟨M, v, m, v0, lo, hi⟩ := e.large (pow_pos ε0 4)
  obtain ⟨S, κ', h⟩ := 𝓢.exists_reads ![N, Y, T, M]
  have bt : 𝓢.Reads S κ' T := h 2 e.over
  have bm : 𝓢.Reads S κ' M := h 3 m
  have := mul_pos (pow_pos ε0 2) u0
  have := mul_pos (pow_pos ε0 2) v0
  have l : 0 ≤ 2 / ε ^ 4 * u := by positivity
  refine ⟨S, κ', h 0 x, h 1 y, ?_⟩
  filter_upwards [e.over, bt.negligible.systems, m, eventually_le_hull (c := (1 - ε ^ 2) * u) e.over e.pos u0.le (by linarith),
    eventually_hull_le (c := (1 + ε ^ 2) * u) bt.systems bt.pos l (by linarith [bt.eq l, few _ l]),
    eventually_le_hull (c := (1 - ε ^ 2) * v) bm.systems bt.pos v0.le (by linarith [bm.eq v0.le]),
    (tendsto_hullIn (e.over.mul m) e.pos (by positivity)).eventually_lt ((tendsto_hullIn (e.over.mul m) e.pos v0.le).add_const _) hi] with n t s m full few lo hi
  have p := e.pos n
  have := bt.pos n
  have un (y : ℝ) : κ' n / κ n * (y * κ n) = y * κ' n := by field_simp
  rw [div_add' _ _ _ p.ne', div_lt_div_iff_of_pos_right p] at hi
  simp only [mul_assoc, Pi.mul_apply] at full few lo hi
  exact Count.controls 𝓢.rich t s m ε0 ε1 (by positivity) (by positivity) (by positivity) full (by rwa [un]) (by rwa [un]) hi.le

theorem hull_le (x : Systems k 𝒰 N) (l : 0 ≤ Λ) : 𝓢.hull N Λ ≤ hullIn k 𝒰 (T * N) κ Λ := by
  refine (le_of_small (f := fun ε => hullIn k 𝒰 (T * N) κ Λ + 9 * ε * Λ) (fun ε ε0 ε1 => ?_) (by fun_prop)).trans_eq (by simp)
  obtain ⟨S, κ', b, -, h⟩ := e.controls ε0 ε1 x x
  refine le_of_tendsto_of_tendsto (b.tendsto l) ((tendsto_hullIn (e.over.mul x) e.pos l).add_const _) ?_
  filter_upwards [h, e.over, b.negligible.systems, x] with n h t s x
  have := e.pos n
  have := b.pos n
  have le := h.hull_le (Λ := Λ * κ n) t s ε0.le (by positivity) x (by positivity)
  rw [show κ' n / κ n * (Λ * κ n) = Λ * κ' n by field_simp] at le
  exact (div_le_iff₀ (b.pos n)).2 (le.trans_eq (by simp only [Pi.mul_apply]; field_simp))

end Efficient

theorem compare (𝓢' : Stable φ H' 𝒰 d) (γ : SitedFieldEmbedding Ω Ω) {v v' : ℝ} (const : ∀ A : Ω.Sub Unit, k A → γ A = A)
    (comm : ∀ t > 0, ∀ A : Ω.Sub Unit, γ (φ.emb t A) = φ.emb t (γ A))
    (le : ∀ Z, H'.Negligible 𝒰 Z → H.Negligible 𝒰 fun n => sysMap γ (Z n)) (w : H'.Bounded 𝒰 W) (v0 : 0 < v) (v0' : 0 < v')
    (e : ∀ Λ ≥ 0, 𝓢.hull (fun n => sysMap γ (W n)) Λ = min v Λ) (e' : ∀ Λ ≥ 0, 𝓢'.hull W Λ = min v' Λ) (x : Systems k 𝒰 N) (l : 0 ≤ Λ) :
    𝓢.hull (fun n => sysMap γ (N n)) (v * Λ) / v ≤ 𝓢'.hull N (v' * Λ) / v' := by
  refine ge_of_tendsto' ((𝓢'.tendsto_hull_dyadic w x (by positivity)).div_const v') fun a => ?_
  have o := w.systems.dyadic φ
  obtain ⟨P, κ, h⟩ := 𝓢'.exists_reads (Sum.elim ![φ.dyadic W a, φ.dyadic W a * N] (φ.dyadic W a * φ.dyadic W ·))
  have b : 𝓢'.Reads P κ (φ.dyadic W a * N) := h (.inl 1) ((o a).mul x)
  have t := 𝓢.efficient 𝓢' γ const comm (le _ b.negligible) w v0 v0' e e' a (h (.inl 0) (o a)) fun c => h (.inr c) ((o a).mul (o c))
  have q := hullIn_unit (c := v' / v) (Λ := v * Λ) b.systems b.pos (by positivity) (by positivity)
  rw [b.eq (by positivity), ← mul_assoc (v' / v), div_mul_cancel₀ _ v0.ne', div_div_eq_mul_div, mul_div_right_comm] at q
  rw [div_le_iff₀ v0, ← q]
  refine (t.hull_le (x.mono fun _ => over_sysMap const) (by positivity)).trans_eq ?_
  simp only [hullIn, Pi.mul_apply, ← map_mul, hull_sysMap const, mul_assoc]

theorem exists_base_le {α : Type*} [Countable α] (N : α → I → Sys Ω) : ∃ (P : I → Sys Ω) (κ : I → ℝ),
    (∀ n, (P n).Over k ⊤ ∧ ∃ m : ℕ, (P n).rank = (m : ℝ)⁻¹) ∧ ∀ a, Systems k 𝒰 (N a) → 𝓢.Reads P κ (N a) ∧ ∀ (Y : I → Sys Ω) σ c Λ Λ',
    (∀ᶠ n in 𝒰, (Y n).IsSub k (P n * N a n)) → Tendsto (fun n => (Y n).rank / (P n * N a n).rank) 𝒰 (𝓝 σ) →
    Tendsto (fun n => ((P n * N a n).size - (Y n).size) / (P n * N a n).rank / κ n) 𝒰 (𝓝 c) → 0 < σ → 0 ≤ Λ → 0 < Λ' →
      𝓢.hull (N a) Λ ≤ σ * 𝓢.hull Y Λ + 𝓢.hull (N a) Λ' / Λ' * Λ + c := by
  obtain ⟨W, v, w, v0, e⟩ := 𝓢.big
  have o := w.systems.dyadic φ
  obtain ⟨P, κ, inv, h⟩ := 𝓢.exists_reads_inv fun ((i, a, c, j) : α × ℤ × ℤ × Fin 4) => ![N i, φ.dyadic W a * N i, φ.dyadic W a, φ.dyadic W a * φ.dyadic W c] j
  refine ⟨P, κ, inv, fun i x => ?_⟩
  have b : 𝓢.Reads P κ (N i) := h (i, 0, 0, 0) x
  refine ⟨b, fun Y σ c Λ Λ' sub share corank σ0 l l' => ?_⟩
  have y := (IsPart.of_tendsto b.systems sub share σ0).systems b.systems
  have lim := 𝓢.tendsto_hull_dyadic w x l'.le
  refine le_of_le_of_eq (ge_of_tendsto' ((((𝓢.tendsto_hull_dyadic w y l).const_mul σ).add ((lim.div_const Λ').mul_const Λ)).add
    ((lim.sub_const (𝓢.hull (N i) Λ')).add_const c)) fun a => ?_) (by simp)
  have b' : 𝓢.Reads P κ (φ.dyadic W a * N i) := h (i, a, 0, 1) ((o a).mul x)
  have t := 𝓢.efficient (P := P) (κ := κ) 𝓢 (.id Ω) (fun _ _ => rfl) (fun _ _ _ => rfl) (by simpa using b.negligible) w v0 v0 (by simpa using e) e a
    (h (i, a, 0, 2) (o a)) fun c => h (i, a, c, 3) ((o a).mul (o c))
  simp only [sysMap_id, div_self v0.ne', one_mul] at t
  refine (le_of_small (f := fun ε => σ * 𝓢.hull (φ.dyadic W a * Y) Λ + (8 * ε + 𝓢.hull (φ.dyadic W a * N i) Λ' / Λ') * Λ +
    (1 + ε) * (𝓢.hull (φ.dyadic W a * N i) Λ' - 𝓢.hull (N i) Λ' + c)) (fun ε ε0 ε1 => ?_) (by fun_prop)).trans_eq (by simp)
  obtain ⟨S, κ', s, s', h⟩ := t.controls ε0 ε1 x ((o a).mul y)
  refine le_of_tendsto_of_tendsto (s.tendsto l) (((share.mul (s'.tendsto l)).add ((((b'.tendsto l'.le).div_const Λ').const_add _).mul_const Λ)).add
    ((((b'.tendsto l'.le).sub (b.tendsto l'.le)).add corank).const_mul _)) ?_
  filter_upwards [h, b.negligible.systems, o a, s.negligible.systems, x, sub] with n h p w os x sub
  have := b.pos n
  have := s.pos n
  exact (div_le_iff₀ (s.pos n)).2 ((h.le_of_mul (Λ' := Λ' * κ n) 𝓢.rich p w os x ε0.le (by positivity) sub (by positivity) (by positivity)).trans_eq
    (by simp only [Pi.mul_apply]; field_simp))

end Stable
end Grand.Count
