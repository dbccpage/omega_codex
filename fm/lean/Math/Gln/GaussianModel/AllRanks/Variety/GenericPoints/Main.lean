import Gln.GaussianModel.AllRanks.Variety.GenericPoints.Defs
import Gln.GaussianModel.AllRanks.Variety.Ultrapowers

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)

variable {I K F R Ω ι κ : Type} [OpField K] [OpField F] [OpField R] [OpField Ω] [Fintype κ] {U : Ultrafilter I} {C C' : Set (κ → R)} {Λ : ℝ}

variable (K) in
def comb {M : Type} [AddCommGroup M] [Module Kᵐᵒᵖ M] (V : κ → M) : (κ → K) →ₗ[Kᵐᵒᵖ] M :=
  Fintype.linearCombination Kᵐᵒᵖ V ∘ₗ (LinearEquiv.piCongrRight fun _ => opLinearEquiv Kᵐᵒᵖ (M := K)).toLinearMap

@[simp] theorem comb_apply {M : Type} [AddCommGroup M] [Module Kᵐᵒᵖ M] (V : κ → M) (c) : comb K V c = ∑ a, op (c a) • V a := rfl

theorem range_comb {M : Type} [AddCommGroup M] [Module Kᵐᵒᵖ M] (V : κ → M) : (comb K V).range = span Kᵐᵒᵖ (range V) := by simp [comb]

def annihilatorSubmodule (C : Set (κ → R)) : Submodule Rᵐᵒᵖ (κ → R) := ⨅ r ∈ C, (comb R r).ker

@[simp] theorem mem_nullSpace {x} : x ∈ annihilatorSubmodule C ↔ ∀ r ∈ C, ∑ a, r a * x a = 0 := by simp [annihilatorSubmodule]

def rowRank (C : Set (κ → R)) : ℝ := (Rk ⊤ (annihilatorSubmodule C)).toReal

theorem rowRank_range [Fintype ι] (a : ι → κ → R) : rowRank (range a) = Mx.rk (.of a) :=
  congrArg ENNReal.toReal (.symm ((Rk.range_left ..).trans (congrArg _ (by ext; rw [mem_nullSpace, forall_mem_range]; exact funext_iff))))

theorem rowRank_map (φ : R →+* Ω) (f : C.Finite) : rowRank ((fun r a => φ (r a)) '' C) = rowRank C := by
  obtain ⟨n, a, -, rfl⟩ := f.fin_param
  rw [← range_comp, rowRank_range, rowRank_range]; exact Mx.rk_map (norm_hom φ) (.of a)

theorem rowRank_mono (h : C ⊆ C') : rowRank C ≤ rowRank C' := ENNReal.toReal_mono (by simp) (Rk.anti_right (biInf_mono h))

theorem rowRank_insert (v : κ → R) (C) : rowRank (insert v C) = rowRank C + (Rk ((annihilatorSubmodule C).map (comb R v)) ⊥).toReal := by
  rw [rowRank, annihilatorSubmodule, iInf_insert, inf_comm, Rk.inf_right, ENNReal.toReal_add (by simp) (by simp), top_inf_eq, Rk.map_bot]; rfl

theorem exists_rowRank_insert (v : κ → R) (C) : ∃ y : R, rowRank (insert v C) = rowRank C + ‖y‖ ∧ ∀ x ∈ annihilatorSubmodule C, y ∣ ∑ a, v a * x a := by
  obtain ⟨y, -, e⟩ := saturated_iff_img.1 (Rk.closed_closure ((annihilatorSubmodule C).map (comb R v)))
  exact ⟨y, by rw [rowRank_insert, ← Rk.closure_left, e]; simp, fun x m => mem_img.1 (e.le (Rk.le_closure _ ⟨x, m, rfl⟩))⟩

theorem tendsto_rowRank {a : ι → κ → I → R} {s : ι → κ → Power R U} (h : ∀ i j, Rep (a i j) (s i j)) {B : Set ι} (f : B.Finite) :
    Tendsto (fun ω => rowRank ((a · · ω) '' B)) U (𝓝 (rowRank (s '' B))) := by
  have := f.fintype
  simpa only [image_eq_range, rowRank_range] using Rep.tendsto_rk fun i : B => h i

theorem tendsto_rowRank_insert {a : ι → κ → I → R} {s : ι → κ → Power R U} {b : κ → I → R} {t : κ → Power R U} (h : ∀ i j, Rep (a i j) (s i j))
    (k : ∀ j, Rep (b j) (t j)) {B : Set ι} (f : B.Finite) : Tendsto (fun ω => rowRank (insert (b · ω) ((a · · ω) '' B))) U (𝓝 (rowRank (insert t (s '' B)))) := by
  simpa [image_insert_eq, image_image] using
    tendsto_rowRank (a := (Option.elim · b a)) (s := (Option.elim · t s)) (Option.forall.2 ⟨k, h⟩) ((f.image some).insert none)

theorem rankAt_range (p : ι → F →ₒ Ω) (B : Finset ι) (V : κ → F) : rankAt p B (range V) = rowRank ((fun k a => p k (V a)) '' B) := by
  rw [image_eq_range, rowRank_range, rankAt, values, ← range_comp, Mx.rk, Mx.img_eq_span]; rfl

variable [Consts K F]

namespace IsGeneric

variable {j : K →ₒ Ω} {p : ι → F →ₒ Ω} {B : Finset ι} {V : Set F} (h : IsGeneric j p)
include h

theorem rankAt_le : rankAt p B V ≤ B.card * excess K B.card V ∅ := by
  have k (y : F) r (z : 0 ≤ r) (l : Rk (span Kᵐᵒᵖ V) (ideal K y) ≤ .ofReal (B.card * r)) : rankAt p B V ≤ B.card * (r + ‖y‖) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((Rk.triangle _ (.pi univ fun k : B => img (p k y)) _).trans ?_)
    rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (le_trans ?_ l) (by simp [Mx.Rk_pi_bot, ENNReal.ofReal_mul])
    exact Rk_image_le j.toRingHom (.mk' (fun s (k : B) => p k s) fun _ _ => by ext; simp) (fun _ _ => by ext; simp [h.const]) V
      fun x m k _ => mem_img.2 (map_dvd (p k) m)
  obtain z | z := B.card.eq_zero_or_pos
  · simpa [z] using k 1 0
  exact (div_le_iff₀' (by simpa using z)).1 (le_excess fun y r q l => (div_le_iff₀' (by simpa using z)).2 (k y r q (by simpa using l)))

theorem le_rankAt (f : V.Finite) (l : 0 < Λ) : B.card * (excess K Λ V ∅ - B.card / Λ) ≤ rankAt p B V := by
  obtain rfl | n := B.eq_empty_or_nonempty
  · simp [rankAt]
  have u : rankAt p B V ≤ B.card := h.rankAt_le.trans (mul_le_of_le_one_right (by simp) excess_le_one)
  have z : (0 : ℝ) < B.card := by simpa
  rw [← le_div_iff₀' z, sub_le_iff_le_add]
  exact (h.le n f l).trans (by rw [add_mul, inv_mul_eq_div, inv_mul_eq_div]; gcongr)

end IsGeneric

theorem exists_iterate (U : Ultrafilter I) : ∃ W : Ultrafilter (ℕ → I), ∀ (B : Finset ℕ) k, (∀ l ∈ B, l < k) → ∀ Φ : Set I → I → Prop,
    (∀ᶠ ω : ℕ → I in W, Φ (ω '' B) (ω k)) ↔ ∀ᶠ ω : ℕ → I in W, ∀ᶠ x in U, Φ (ω '' B) x := by
  have := U.neBot.nonempty
  let W : ℕ → Ultrafilter (ℕ → I) := Nat.rec (pure Classical.ofNonempty) fun n W => W.bind fun ω => U.map (update ω n)
  have succ (n : ℕ) (P : (ℕ → I) → Prop) : (∀ᶠ ω in W (n + 1), P ω) ↔ ∀ᶠ ω in (W n).toFilter, ∀ᶠ x in U, P (update ω n x) := .rfl
  refine ⟨(hyperfilter ℕ).bind W, fun B k l Φ => ?_⟩
  have bind (P : (ℕ → I) → Prop) : (∀ᶠ ω in ((hyperfilter ℕ).bind W).toFilter, P ω) ↔ ∀ᶠ n in (hyperfilter ℕ).toFilter, ∀ᶠ ω in (W n).toFilter, P ω := .rfl
  rw [bind, bind]
  refine eventually_congr (((eventually_gt_atTop k).filter_mono Nat.hyperfilter_le_atTop).mono fun n h => ?_)
  have e {n} (h : k ≤ n) (ω : ℕ → I) x : update ω n x '' B = ω '' B := image_congr fun i m => update_of_ne ((l i m).trans_le h).ne ..
  induction n, h using Nat.le_induction with
  | base => simp only [succ, e le_rfl, update_self, eventually_const]
  | succ n h i => simpa only [succ, e (Nat.le_of_succ_le h), update_of_ne (Nat.ne_of_lt h), eventually_const] using i

variable (F) in
theorem exists_generic_over [HasPoints K F] (j : K →ₒ R) : ∃ (Ω : Type) (_ : OpField Ω) (i : R →ₒ Ω) (p : ℕ → F →ₒ Ω), IsGeneric (i.comp j) p ∧
    ∀ ρ : F →+* R, (∀ a, ρ (emb K F a) = ev (j a)) → ∀ (κ : Type) [Fintype κ] (V : κ → F), ∀ n > 0, ∃ y : Ω, ‖y‖ ≤ excess K (n : ℕ) (range V) ∅ ∧
      ∀ x : κ → Ω, (∀ k < n, ∑ a, ev (p k (V a)) * x a = 0) → y ∣ ∑ a, i (ρ (V a)) * x a := by
  obtain ⟨I, U, p, h⟩ := HasPoints.points (K := K) (F := F)
  obtain ⟨W, fresh⟩ := exists_iterate U
  choose P rep const using fun k => (h.comp (W := W) (f := (· k)) fun S m => (fresh ∅ k (by simp) fun _ x => x ∈ S).2 (.of_forall fun _ => m)).exists_hom j
  have same (B : Finset ℕ) (Φ : Set I → Prop) : (∀ᶠ ω : ℕ → I in W, Φ (ω '' B)) ↔ (fun Φ S => ∀ᶠ x in U, Φ (insert x S))^[B.card] Φ ∅ := by
    induction B using Finset.induction_on_max generalizing Φ with
    | empty => simp
    | insert k B l i =>
      rw [Finset.card_insert_of_notMem fun m => (l k m).false, iterate_succ_apply, ← i, ← fresh B k l fun S x => Φ (insert x S)]
      simp [image_insert_eq]
  have lim {κ : Type} [Fintype κ] (V : κ → F) (B : Finset ℕ) :
      Tendsto (fun ω : ℕ → I => rowRank ((fun x a => p x (V a)) '' (ω '' B))) W (𝓝 (rankAt P B (range V))) :=
    rankAt_range P B V ▸ (tendsto_rowRank (fun k a => rep k (V a)) B.finite_toSet).congr fun ω => by
      rw [← rowRank_map j.toRingHom (toFinite _)]; simp only [image_image]; rfl
  have even {B B' : Finset ℕ} {V : Set F} (f : V.Finite) (e : B.card = B'.card) : rankAt P B V = rankAt P B' V := by
    obtain ⟨n, V, -, rfl⟩ := f.fin_param
    refine tendsto_nhds_unique (lim V B) fun S m => ?_
    have k B := same B fun T => rowRank ((fun x a => p x (V a)) '' T) ∈ S
    exact (k B).2 (e ▸ (k B').1 (lim V B' m))
  have next {κ : Type} [Fintype κ] (V : κ → F) n : Tendsto (fun ω : ℕ → I => rowRank (insert V ((fun x a => emb K F (p x (V a))) '' (ω '' Finset.range n)))) W
      (𝓝 (rankAt P (.range (n + 1)) (range V))) := by
    obtain ⟨φ, r, c⟩ := h.exists_hom (.id K)
    refine (closed_nhds_basis _).tendsto_right_iff.2 fun S ⟨m, cl⟩ => ?_
    refine ((fresh (.range n) n (by simp) fun T x => rowRank ((fun x a => p x (V a)) '' insert x T) ∈ S).1
      (by simpa only [Finset.range_add_one, Finset.coe_insert, image_insert_eq] using (lim V _).eventually_mem m)).mono fun ω => cl.mem_of_tendsto ?_
    rw [← rowRank_map φ.toRingHom (toFinite _)]
    simpa [image_insert_eq, image_image, c] using
      tendsto_rowRank_insert (fun x a => Rep.const (p x (V a))) (fun a => r (V a)) (toFinite (ω '' Finset.range n))
  have generic : IsGeneric ((Power.diag W).comp j) P := ⟨const, even, fun {B V Λ} n f l => by
    rw [even f (Finset.card_range _).symm]
    obtain ⟨_, V, -, rfl⟩ := f.fin_param
    have step k : excess K Λ (range V) ∅ ≤ rankAt P (.range k) (range V) / Λ + (rankAt P (.range (k + 1)) (range V) - rankAt P (.range k) (range V)) := by
      refine ge_of_tendsto' (((lim V _).div_const Λ).add ((next V k).sub (lim V _))) fun ω => ?_
      obtain ⟨y, e, d⟩ := exists_rowRank_insert V ((fun x a => emb K F (p x (V a))) '' (ω '' Finset.range k))
      rw [e, ← image_image (fun (r : _ → K) a => emb K F (r a))]
      erw [rowRank_map (emb K F).toRingHom (toFinite _), add_sub_cancel_left]
      refine excess_le (div_nonneg ENNReal.toReal_nonneg l.le) ?_
      rw [mul_div_cancel₀ _ l.ne', rowRank, ENNReal.ofReal_toReal (by simp), ← range_comb, Rk.range_left]
      refine Rk.anti_right fun c m => Submodule.mem_sup_right (d (fun a => emb K F (c a)) (mem_nullSpace.2 (forall_mem_image.2 fun x i => ?_)))
      simpa using congrArg (emb K F) (mem_nullSpace.1 m _ ⟨x, i, rfl⟩)
    have := Finset.card_nsmul_le_sum (.range B.card) (fun k => rankAt P (.range (k + 1)) (range V) - rankAt P (.range k) (range V))
      (excess K Λ (range V) ∅ - rankAt P (.range B.card) (range V) / Λ) fun k m => sub_le_iff_le_add'.2 <| (step k).trans <| by
        gcongr; simp only [rankAt_range]; exact rowRank_mono (image_mono (by simpa using (Finset.mem_range.1 m).le))
    rw [Finset.sum_range_sub fun k => rankAt P (.range k) (range V), Finset.card_range, nsmul_eq_mul] at this
    replace := (le_div_iff₀' (by simpa)).2 (this.trans (sub_le_self _ ENNReal.toReal_nonneg))
    rw [add_mul, inv_mul_eq_div, inv_mul_eq_div]; linarith⟩
  refine ⟨_, _, Power.diag W, P, generic, fun ρ c κ _ V n z => ?_⟩
  obtain ⟨y, e, d⟩ := exists_rowRank_insert (fun a => Power.diag W (ρ (V a))) ((fun k a => ev (P k (V a))) '' Finset.range n)
  refine ⟨y, le_of_mul_le_mul_left (a := (n : ℝ)) (le_trans ?_ (by simpa using generic.rankAt_le (B := .range n) (V := range V))) (by simpa),
    fun x k => d x (by simpa)⟩
  rw [tendsto_nhds_unique (tendsto_rowRank_insert (s := fun k a => ev (P k (V a))) (fun k a => (rep k (V a)).move GaussianFoundations.TestsBoundedBy.even)
      (fun a => .const (ρ (V a))) (Finset.range n).finite_toSet) ((next V n).congr fun ω => by
        rw [← rowRank_map ρ (toFinite _)]; simp only [image_insert_eq, image_image, c]; rfl),
    ← image_image (fun (r : κ → Power R W) a => ev (r a)), rowRank_map ev (toFinite _), ← rankAt_range] at e
  refine le_trans (by simp) ((Finset.card_nsmul_le_sum (.range n) _ ‖y‖ fun k m => ?_).trans
    ((Finset.sum_range_sub (fun k => rankAt P (.range k) (range V)) n).trans_le (sub_le_self _ ENNReal.toReal_nonneg)))
  replace m := (Finset.mem_range.1 m).le
  rw [← sub_eq_of_eq_add' e, even (B := .range (k + 1)) (B' := insert n (.range k)) (finite_range V) (by simp [m]), Finset.range_add_one]
  simp only [rankAt_range, Finset.coe_insert, image_insert_eq, rowRank_insert, add_sub_cancel_left]
  exact ENNReal.toReal_mono (by simp) (Rk.mono_left (Submodule.map_mono (biInf_mono (image_mono (by simpa)))))

variable (F) in
theorem exists_generic [HasPoints K F] (j : K →ₒ R) : ∃ (Ω : Type) (_ : OpField Ω) (i : R →ₒ Ω) (p : ℕ → F →ₒ Ω), IsGeneric (i.comp j) p :=
  let ⟨Ω, _, i, p, h, _⟩ := exists_generic_over F j; ⟨Ω, _, i, p, h⟩

end Grand.Variety
