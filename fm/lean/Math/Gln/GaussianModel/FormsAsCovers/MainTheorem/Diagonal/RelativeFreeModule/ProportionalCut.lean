import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeSlopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Hull
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.LinearFunctional

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Seeds

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le mem_sup mem_sup_left mem_sup_right)
open scoped Pointwise ENNReal

variable {K Φ R N M ι : Type} [OpField K] [OpField Φ] [Consts K Φ] [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) [AddCommGroup M] [Module Φᵐᵒᵖ M] {ε : ℝ}

theorem exists_avoid {T : Set Site} (c : T.Countable) : ∃ J : Site ↪ Site, range J ⊆ Tᶜ := let ⟨g, e⟩ := Site.exists_extend c even.injective.injOn
  ⟨odd.trans g.symm, range_subset_iff.2 fun _ m => by simpa using e _ m⟩

theorem gauge_biSup_le {α : Type} {L : Set α} {X : α → Submodule R N} {Y r} (h : ∀ A ⊆ L, A.Finite → G (⨆ a ∈ A, X a) Y ≤ r) : G (⨆ a ∈ L, X a) Y ≤ r := by
  have mono : Monotone fun s : Finset L => ⨆ a ∈ s, X a := fun _ _ l => biSup_mono fun _ m => l m
  rw [iSup_subtype', iSup_eq_iSup_finset, G.iSup_left mono.directed_le]
  exact iSup_le fun s => le_of_eq_of_le (by rw [iSup_image]; rfl) (h _ (Subtype.coe_image_subset L s) (toFinite _))

theorem gauge_smul_le {A : Type} [Monoid A] [DistribMulAction A N] [SMulCommClass A R N] (a : A) (X : Submodule R N) : G (a • X) ⊥ ≤ G X ⊥ :=
  (G.anti_right (Submodule.map_bot _).le).trans (G.map_le ..)

section

variable [Module Φ N] [SMulCommClass Φ R N]

variable (K Φ N) in
theorem exists_corner {m n : ℕ} (l : m ≤ n) (p : 0 < n) : ∃ e : K, ‖e‖ = m / n ∧ ∃ C : Set K, C.Finite ∧
    ∀ Z : Submodule R N, (∀ c ∈ C, emb K Φ c • Z ≤ Z) → G (emb K Φ e • Z) ⊥ = .ofReal (m / n) * G Z ⊥ := by
  have : NeZero n := ⟨p.ne'⟩
  obtain ⟨E, mul, one, rank⟩ := exists_matrix_units K (Fin n)
  obtain ⟨s, -, rfl⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := Fin n)) (n := m) (by simpa)
  let e (s : Finset (Fin n)) := ∑ i ∈ s, E i i
  have split {i s} (no : i ∉ s) : E i i * E i i = E i i ∧ e s * e s = e s ∧ E i i * e s = 0 ∧ e s * E i i = 0 := by
    simp +contextual [e, Finset.mul_sum, Finset.sum_mul, mul, no]
  refine ⟨e s, ?_, _, finite_range E.uncurry, fun Z h => ?_⟩
  · clear l
    induction s using Finset.induction_on with
    | empty => simp [e]
    | insert i s no ih =>
      obtain ⟨a, b, c, d⟩ := split no
      rw [show e _ = _ + e s from Finset.sum_insert no, rank_add a b c d, ih, rank, Finset.card_insert_of_notMem no]; simp [add_div, add_comm]
  replace h (i j) : emb K Φ (E i j) • Z ≤ Z := h _ ⟨(i, j), rfl⟩
  have same (i j) : G (emb K Φ (E i i) • Z) ⊥ ≤ G (emb K Φ (E j j) • Z) ⊥ := by
    rw [show E i i = E i j * (E j j * E j i) by simp [mul], map_mul, map_mul, mul_smul, mul_smul]
    exact (gauge_smul_le ..).trans (G.mono_left (Submodule.map_mono (h j i)))
  have count (s) : G (emb K Φ (e s) • Z) ⊥ = s.card * G (emb K Φ (E 0 0) • Z) ⊥ := by
    induction s using Finset.induction_on with
    | empty => simpa [e] using G.eq_zero (by rintro _ ⟨_, -, rfl⟩; simp)
    | insert i s no ih =>
      obtain ⟨a, b, c, d⟩ := split no
      let f (c : K) := DistribSMul.toLinearMap R N (emb K Φ c)
      have comp (a b x) : f a (f b x) = f (a * b) x := by simp [f, mul_smul]
      have zero (x) : f 0 x = 0 := by simp [f]
      have sum (x) : f (e (insert i s)) x = f (E i i) x + f (e s) x := by simp only [f, e, Finset.sum_insert no, map_add, DistribSMul.toLinearMap_apply, add_smul]
      have ker : (f (e (insert i s))).ker = (f (e s)).ker ⊓ (f (E i i)).ker := Submodule.ext fun x => ⟨fun k : _ = _ =>
        ⟨by simpa [sum, comp, b, d, zero] using congrArg (f (e s)) k, by simpa [sum, comp, a, c, zero] using congrArg (f (E i i)) k⟩, by simp +contextual [sum]⟩
      rw [Finset.card_insert_of_notMem no, Nat.cast_succ, add_one_mul, ← ih, (same 0 i).antisymm (same i 0)]
      change G (Z.map (f _)) ⊥ = G (Z.map (f _)) ⊥ + G (Z.map (f _)) ⊥
      rw [G.map_bot, ker, G.inf_right, ← G.map_bot, ← G.map_bot]
      congr 2
      exact (Submodule.map_mono inf_le_left).antisymm (Submodule.map_le_iff_le_comap.2 fun x m =>
        ⟨f (E i i) x, ⟨h i i ⟨x, m, rfl⟩, by simp [comp, d, zero]⟩, by rw [comp, a]⟩)
  have total := count .univ
  rw [show e .univ = 1 from one, map_one, one_smul, Finset.card_fin] at total
  rw [count, total, ← mul_assoc, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity), ENNReal.ofReal_natCast]

variable (Φ N) in
theorem exists_smul_le (c : K) (p : 0 < ε) : ∃ C : Set K, C.Finite ∧ ∀ Z : Submodule R N, (∀ c ∈ C, emb K Φ c • Z ≤ Z) → G (emb K Φ c • Z) ⊥ ≤ .ofReal (‖c‖ + ε) * G Z ⊥ := by
  obtain ⟨n, z, inv⟩ := Real.exists_nat_pos_inv_lt p
  have pos : (0 : ℝ) < n := mod_cast z
  obtain ⟨e, rank, C, f, h⟩ := exists_corner K Φ N G (m := ⌈‖c‖ * n⌉₊) (Nat.ceil_le.2 (mul_le_of_le_one_left pos.le (Laurent.rank_le_one c))) z
  obtain ⟨a, b, eq⟩ := exists_factor (((le_div_iff₀ pos).2 (Nat.le_ceil _)).trans rank.ge)
  refine ⟨insert b C, f.insert b, fun Z k => le_trans ?_ ((h Z (k · <| .inr ·)).trans_le (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))⟩
  · rw [← eq, map_mul, map_mul, mul_smul, mul_smul]; exact (gauge_smul_le ..).trans (G.mono_left (Submodule.map_mono (k b (.inl rfl))))
  · grw [Nat.ceil_lt_add_one (by positivity), add_div, mul_div_cancel_right₀ _ pos.ne', one_div, inv]

theorem le_gauge_smul [Serves K Φ] {Z : Submodule R N} (k : ∀ c, emb K Φ c • Z ≤ Z) (φ : Φ) : .ofReal ‖φ‖ * G Z ⊥ ≤ G (φ • Z) ⊥ := ENNReal.mul_le_of_forall_lt fun x l y u => by
  obtain ⟨r, r0, l, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  obtain ⟨n, z, inv⟩ := Real.exists_nat_pos_inv_lt (sub_pos.2 (ENNReal.ofReal_lt_ofReal_iff'.1 lt).1)
  have pos : (0 : ℝ) < n := mod_cast z
  obtain ⟨e, rank, C, -, h⟩ := exists_corner K Φ N G (m := ⌊‖φ‖ * n⌋₊) (Nat.floor_le_of_le (mul_le_of_le_one_left pos.le (Laurent.rank_le_one φ))) z
  obtain ⟨γ, eq⟩ := exists_rank_mul_const K φ (emb K Φ e)
  rw [OpHom.rank_map, min_eq_right (rank.trans_le ((div_le_iff₀ pos).2 (Nat.floor_le (by positivity))))] at eq
  obtain ⟨g, zero, a, b, one⟩ := exists_ker (φ * emb K Φ γ * emb K Φ e)
  have null : emb K Φ e * g = 0 := norm_le_zero_iff.1 (by simpa [zero, eq] using rank_frobenius (φ * emb K Φ γ) (emb K Φ e) g)
  have fac : emb K Φ e = emb K Φ e * a * (φ * emb K Φ (γ * e)) := by simpa [mul_add, ← mul_assoc, null] using congr(emb K Φ e * $one.symm)
  refine le_trans (mul_le_mul' (l.le.trans (ENNReal.ofReal_le_ofReal ?_)) u.le) ((h Z fun c _ => k c).ge.trans ?_)
  · grw [← Nat.sub_one_lt_floor, sub_div, mul_div_cancel_right₀ _ pos.ne', one_div]; linarith
  · rw [fac, mul_smul, mul_smul φ]; exact (gauge_smul_le ..).trans (G.mono_left (Submodule.map_mono (k _)))

end

theorem exists_principal (X : Submodule Φᵐᵒᵖ Φ) : ∃ p : Φ, (∀ a ∈ X, p ∣ a) ∧ .ofReal ‖p‖ ≤ Rk X ⊥ := by
  let ι : X →ₗ[Φᵐᵒᵖ] Unit → Φ := .pi fun _ => X.subtype
  obtain ⟨E, h⟩ := Model.exists_shows (ι := ι) (Rk.eq_zero fun _ e => Subtype.ext (congrFun e ()))
  refine ⟨E () (), fun a m => ⟨a, by simpa [ι, Matrix.mulVec, dotProduct] using (congrFun (h.fix ⟨a, m⟩) ()).symm⟩, ?_⟩
  have := (Rk.map_le (LinearMap.proj (R := Φᵐᵒᵖ) (φ := fun _ : Unit => Φ) ()) ..).trans h.dense.le
  refine le_of_eq_of_le (by simp : _ = Rk (img (E () ())) ⊥) ((Rk.triangle _ X _).trans (add_le_of_nonpos_left (le_trans (Rk.mono ?_ ?_) this)))
  · exact fun _ m => let ⟨a, e⟩ := mem_img.1 m; ⟨_, ⟨fun _ => a, rfl⟩, by simp [Matrix.mulVec, dotProduct, e]⟩
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact a.2

theorem exists_functional (v : M) (W : Submodule Φᵐᵒᵖ M) : ∃ π : M →ₗ[Φᵐᵒᵖ] Φ, W ≤ π.ker ∧ Rk (Φᵐᵒᵖ ∙ v) W ≤ .ofReal ‖π v‖ := by
  let f : Φ →ₗ[Φᵐᵒᵖ] M := ⟨⟨(op · • v), by simp [add_smul]⟩, by simp [mul_smul]⟩
  obtain ⟨p, d, l⟩ := exists_principal (W.comap f)
  obtain ⟨q, ann⟩ := exists_ann p
  obtain ⟨π, h⟩ := Global.Charts.exists_through (X := ⊤) (W.mkQ ∘ₗ f) (DistribSMul.toLinearMap _ Φ q) fun a _ e => ann.iff.2 (d a (by simpa using e))
  refine ⟨π ∘ₗ W.mkQ, fun w m => by simp [(Submodule.Quotient.mk_eq_zero W).2 m], ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
    ((add_le_add (Rk.mono_left (X' := f.range) (span_le.2 (singleton_subset_iff.2 ⟨1, one_smul ..⟩))) l).trans ?_)⟩
  rw [Rk.range_left, Rk.add_of_le le_top bot_le, show (π ∘ₗ W.mkQ) v = q by simpa [f] using h 1 trivial, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ann.norm]
  simp

variable (K) in
theorem exists_rows [Serves K Φ] (π : ι → M →ₗ[Φᵐᵒᵖ] Φ) (s : Finset ι) (X : Submodule Φᵐᵒᵖ M) :
    ∃ c : ι → K, .ofReal (∑ j ∈ s, ‖c j‖) ≤ Rk X ⊥ ∧ ∀ x ∈ X, (∀ j ∈ s, emb K Φ (c j) * π j x = 0) → ∀ j ∈ s, π j x = 0 := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty => simp
  | insert i s no ih =>
    obtain ⟨⟨c, sum, h⟩, p, d, l⟩ := And.intro (ih (X ⊓ (π i).ker)) (exists_principal (X.map (π i)))
    obtain ⟨e, -, rank⟩ := exists_idempotent K (norm_nonneg p) (Laurent.rank_le_one p)
    obtain ⟨γ, eq⟩ := exists_rank_mul_const K (emb K Φ e) p
    have old {j} (m : j ∈ s) : Function.update c i (e * γ) j = c j := Function.update_of_ne (ne_of_mem_of_not_mem m no) ..
    refine ⟨Function.update c i (e * γ), ?_, fun x m k => ?_⟩
    · grw [Finset.sum_insert no, Function.update_self, Finset.sum_congr rfl fun _ m => congrArg _ (old m), ENNReal.ofReal_add_le, rank_mul_le_left, rank, l, sum, Rk.map_add_ker]
    rw [Finset.forall_mem_insert] at k ⊢
    obtain ⟨w, o⟩ := d _ ⟨x, m, rfl⟩
    rw [Function.update_self, o, map_mul, ← mul_assoc] at k
    have null : π i x = 0 := o.trans (norm_le_zero_iff.1 (by simpa [k.1, eq, rank] using rank_frobenius (emb K Φ e * emb K Φ γ) p w))
    exact ⟨null, h x ⟨m, null⟩ fun j m => old m ▸ k.2 j m⟩

theorem exists_sharp [Serves K Φ] [Fintype ι] (u : ι → M) (e : ι → K) {δ : ℝ≥0∞} (h : .ofReal (∑ j, ‖e j‖) ≤ Rk (span Φᵐᵒᵖ (range fun j => op (emb K Φ (e j)) • u j)) ⊥ + δ)
    (X : Submodule Φᵐᵒᵖ M) : ∃ (v : ι → M) (a : ι → K), .ofReal (∑ j, ‖a j‖) ≤ Rk X ⊥ + δ ∧
      ∀ c : ι → Φ, ∑ j, op (emb K Φ (e j) * c j) • u j ∈ X → ∑ j, op (emb K Φ (e j) * c j) • u j = ∑ j, op (emb K Φ (a j) * c j) • v j := by
  classical
  let Y : Submodule Φᵐᵒᵖ (ι → Φ) := .pi univ fun j => img (emb K Φ (e j))
  have size : Rk Y ⊥ = .ofReal (∑ j, ‖e j‖) := by rw [← Submodule.pi_univ_bot, Rk.pi, ENNReal.ofReal_sum_of_nonneg (by simp)]; simp
  obtain ⟨a, sum, k⟩ := exists_rows K (fun j => (LinearMap.proj j : (ι → Φ) →ₗ[Φᵐᵒᵖ] Φ)) .univ (Y ⊓ X.comap (Free.comb u))
  let f : (ι → Φ) →ₗ[Φᵐᵒᵖ] ι → Φ := .pi fun j => emb K Φ (a j) • .proj j
  choose π eq using fun j => Global.Charts.exists_through f (.proj j) fun x m z => k x m (fun i _ => congrFun z i) j (by simp)
  let g := Free.comb u ∘ₗ .pi π
  refine ⟨fun j => g (Pi.single j 1), a * e, (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun _ _ => rank_mul_le_left ..)).trans (sum.trans ?_), fun c m => ?_⟩
  · rw [← Rk.map_add_ker (Free.comb u)]
    refine add_le_add (Rk.mono_left (Submodule.map_le_iff_le_comap.2 inf_le_right)) ((Rk.mono_left (inf_le_inf_right _ inf_le_left)).trans ?_)
    refine ENNReal.le_of_add_le_add_left (a := Rk (Y.map (Free.comb u)) ⊥) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans ((Rk.map_add_ker ..).trans size).le)) ?_
    rw [Rk.map_add_ker, size]
    refine h.trans (add_le_add (Rk.mono_left (span_le.2 (range_subset_iff.2 fun j => ⟨Pi.single j (emb K Φ (e j)), fun i _ => ?_, ?_⟩))) le_rfl)
    · rcases eq_or_ne i j with rfl | n <;> simp [*]
    · simp +contextual [Fintype.sum_eq_single j]
  have lin (x : ι → Φ) : ∑ j, op (x j) • g (Pi.single j 1) = g x := by simp only [← map_smul, ← map_sum]; congr 1; ext; simp [Pi.single_apply]
  simp only [Pi.mul_apply, map_mul, mul_assoc, lin]
  exact congrArg (Free.comb u) (funext fun j => (eq j (fun j => emb K Φ (e j) * c j) ⟨fun _ _ => by simp, m⟩).symm)

end FormsAsCovers.Summit.Diagonal.Seeds
