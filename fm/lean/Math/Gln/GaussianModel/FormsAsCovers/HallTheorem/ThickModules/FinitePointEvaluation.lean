import Gln.GaussianModel.AllRanks.Variety.GenericPoints.Main

noncomputable section

namespace FormsAsCovers.Hall.Pad

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped ENNReal

variable {K F L Ω M ι : Type} [OpField K] [OpField F] [OpField L] [AddCommGroup M] [Module Kᵐᵒᵖ M] [Fintype ι] {U : Ultrafilter Ω} {δ θ : ℝ}

structure PointEvaluationData (c : K →+* L) (T : Set GaussianFoundations.Site) (δ : ℝ) (s : L) (A B : Set L) where
  {ι κ : Type}
  [fintype : Fintype ι]
  [points : Fintype κ]
  (α β : ι → L)
  s₀ : κ → K
  (a b : κ → ι → K)
  α_mem (i) : α i ∈ A
  β_mem (i) : β i ∈ B
  lies_s (k) : Lies T (s₀ k)
  lies_a (k i) : Lies Tᶜ (a k i)
  lies_b (k i) : Lies Tᶜ (b k i)
  small : ∃ y : L, ‖y‖ ≤ δ ∧ ∀ x : ι → K, (∀ k, ∑ i, (s₀ k * a k i - b k i) * x i = 0) → y ∣ ∑ i, (s * α i - β i) * c (x i)
  large : ∃ x : ι → K, (∀ k, ∑ i, (s₀ k * a k i - b k i) * x i = 0) ∧ 1 - δ ≤ ‖∑ i, α i * c (x i)‖

attribute [instance] PointEvaluationData.fintype PointEvaluationData.points

theorem exists_greedy (f : Ω → M →ₗ[Kᵐᵒᵖ] K) {g : M → ℝ} (lim : ∀ x, Tendsto (‖f · x‖) U (𝓝 (g x))) {N : Submodule Kᵐᵒᵖ M} {θ : ℝ≥0∞}
    (up : ∀ᶠ ω in U, Rk N (f ω).ker ≤ θ) (δ : ℝ) (n : ℕ) : ∃ P : Finset Ω, Rk N (P.inf fun ω => (f ω).ker) ≤ n * θ ∧
      ((∀ x ∈ P.inf fun ω => (f ω).ker, g x ≤ δ) ∨ n * .ofReal δ ≤ Rk ⊤ (P.inf fun ω => (f ω).ker)) := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n h =>
    obtain ⟨P, l, h⟩ := h
    by_cases done : ∀ x ∈ P.inf fun ω => (f ω).ker, g x ≤ δ
    · exact ⟨P, l.trans (by gcongr; simp), .inl done⟩
    replace h := h.resolve_left done
    push Not at done
    obtain ⟨x, m, big⟩ := done
    obtain ⟨ω, a, b⟩ := (up.and ((lim x).eventually_const_lt big)).exists
    refine ⟨insert ω P, ?_, .inr ?_⟩ <;> rw [Finset.inf_insert, inf_comm, Nat.cast_succ, add_one_mul]
    · exact (Rk.inf_le_add ..).trans (add_le_add l a)
    rw [Rk.inf_right, top_inf_eq, ← Rk.map_bot]
    refine add_le_add h (le_trans ?_ (Rk.mono_left (X := img (f ω x)) fun z k => ?_))
    · simpa using ENNReal.ofReal_le_ofReal b.le
    obtain ⟨c, rfl⟩ := mem_img.1 k
    exact ⟨op c • x, Submodule.smul_mem _ _ m, by simp⟩

variable [Consts K F] {φ : F →ₒ Power K U}

theorem rep_comb (hc : ∀ a, φ (emb K F a) = Power.diag U a) {V : ι → F} {r : Ω → ι → K} (h : ∀ i, Variety.Rep (r · i) (φ (V i))) (x) :
    Variety.Rep (fun ω => comb K (r ω) x) (φ (comb K V x)) := by
  simpa [hc] using Variety.Rep.sum fun i => (h i).mul (.const (x i))

theorem eventually_small (hφ : ∀ s, ∃ x, Variety.Rep x (φ s)) (hc : ∀ a, φ (emb K F a) = Power.diag U a) {V : ι → F} {r : Ω → ι → K}
    (h : ∀ i, Variety.Rep (r · i) (φ (V i))) {y : F} (l : ‖y‖ < θ) : ∀ᶠ ω in U, Rk ((ideal K y).comap (comb K V)) (comb K (r ω)).ker ≤ .ofReal θ := by
  choose p hp using hφ
  obtain ⟨η, l, l'⟩ := exists_between l
  obtain ⟨_, le, ⟨t, rfl⟩, near⟩ := Rk.exists_fg_near (X := (ideal K y).comap (comb K V)) (Y := ⊥) (by simp) (ε := .ofReal (θ - η)) (by simpa)
  choose! u e using fun x (m : x ∈ t) => (le (subset_span m) : y ∣ comb K V x)
  have lim := (hp y).tendsto.add (tendsto_finsetSum t fun x m => (((rep_comb hc h x).eq_iff ((hp y).mul (hp (u x)))).1 (by rw [e x m, map_mul])).norm)
  filter_upwards [lim.eventually_lt_const (u := η) (by simpa)] with ω small
  obtain ⟨w, dvd, hw⟩ := exists_dvd_all t fun x => comb K (r ω) x - p y ω * p (u x) ω
  have : Rk (span Kᵐᵒᵖ (t : Set (ι → K))) (comb K (r ω)).ker ≤ .ofReal η := by
    rw [← Rk.map_bot]
    refine (Rk.mono_left (X' := img (p y ω) ⊔ img w) (Submodule.map_span_le _ _ _ |>.2 fun x m => ?_)).trans ((Rk.sup_le_add ..).trans ?_)
    · exact Submodule.mem_sup.2 ⟨_, mem_img.2 (dvd_mul_right _ (p (u x) ω)), _, mem_img.2 (dvd x m), add_sub_cancel ..⟩
    · exact le_of_eq_of_le (by simp [ENNReal.ofReal_add]) (ENNReal.ofReal_le_ofReal (show ‖p y ω‖ + ‖w‖ ≤ η by linarith))
  rw [sup_bot_eq] at near
  refine (Rk.triangle _ _ _).trans ((add_le_add near.le this).trans ?_)
  rw [← ENNReal.ofReal_add (by linarith) ((norm_nonneg y).trans l.le), sub_add_cancel]

theorem exists_sample_of_fg [Serves K F] {Z : Submodule Kᵐᵒᵖ F} (h : Z.FG) : ∃ z ∈ Z, Z ≤ ideal K z := by
  obtain ⟨t, rfl⟩ := h
  exact (exists_sample K t.finite_toSet).imp fun _ => .imp_right fun h => span_le.2 h

theorem nonempty_evaluation_data_of_le_excess [Serves K F] (hφ : ∀ s, ∃ x, Variety.Rep x (φ s)) (hc : ∀ a, φ (emb K F a) = Power.diag U a) {s y : F} {q : Ω → K}
    (hq : Variety.Rep q (φ s)) {T : Set GaussianFoundations.Site} (cT : T.Countable) (oq : Lies T q) {A B : Set F} (fA : A.Finite) (fB : B.Finite)
    (off : ∀ f ∈ A ∪ B, Lies Tᶜ f) {z c Λ : ℝ} {n : ℕ} (z0 : 0 ≤ z) (c0 : 0 ≤ c) (Λ0 : 0 < Λ) (hy : ‖y‖ < θ)
    (near : Rk (span Kᵐᵒᵖ ((s * ·) '' A)) (span Kᵐᵒᵖ B ⊔ ideal K y) ≤ .ofReal z) (few : Rk (span Kᵐᵒᵖ B) (ideal K y) ≤ .ofReal c)
    (many : c + z + n * θ < n * δ) (rich : 1 - δ + (z + n * θ) / Λ ≤ excess K Λ A ∅) :
    Nonempty (PointEvaluationData (emb K F).toRingHom T δ s (insert 0 A) (insert 0 B)) := by
  have := fA.fintype; have := fB.fintype
  have θ0 := (norm_nonneg y).trans hy.le
  have rep (f : F) : ∃ x, Variety.Rep x (φ f) ∧ (Lies Tᶜ f → Lies Tᶜ x) := by
    obtain ⟨x, h⟩ := hφ f
    by_cases o : Lies Tᶜ f
    · obtain ⟨g, e, l⟩ := o.exists_copy cT h.fst
      exact ⟨g • x, by simpa only [← map_smul, e] using! h.smul g, fun _ => l⟩
    exact ⟨x, h, o.elim⟩
  choose r hr or using rep
  let a : A ⊕ B → F := Sum.elim (↑) 0
  let b : A ⊕ B → F := Sum.elim 0 (↑)
  let V i := s * a i - b i
  have hV i : Variety.Rep (fun ω => q ω * r (a i) ω - r (b i) ω) (φ (V i)) := by simpa [V] using (hq.mul (hr _)).sub (hr _)
  obtain ⟨P, l, h⟩ := exists_greedy _ (fun x => (rep_comb (r := fun ω i => q ω * r (a i) ω - r (b i) ω) hc hV x).tendsto) (eventually_small hφ hc hV hy) δ n
  set I := P.inf fun ω => (comb K fun i => q ω * r (a i) ω - r (b i) ω).ker with hI
  have mem {x} : x ∈ I ↔ ∀ ω : P, ∑ i, (q ω * r (a i) ω - r (b i) ω) * x i = 0 := by
    simp only [hI, Submodule.mem_finsetInf, Subtype.forall]; rfl
  have fg : I.FG := saturated_iff_fg.1 (Finset.inf_induction (p := Saturated) Rk.closed_top (fun _ h _ => h.inf)
    fun _ _ => Gauge.Closed.comap (saturated_iff_fg.2 Submodule.fg_bot) _)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg] at l h
  replace h := h.resolve_right fun h => many.not_ge <| by
    have : Rk ⊤ ((ideal K y).comap (comb K V)) ≤ .ofReal c + .ofReal z := by
      rw [← Rk.range_left, range_comb]
      refine (Rk.mono_left (span_le.2 ?_)).trans ((Rk.sup_left ..).trans_le (add_le_add few near))
      rintro _ ⟨i | i, rfl⟩
      exacts [Submodule.mem_sup_right (subset_span ⟨i, i.2, by simp [V, a, b]⟩), Submodule.mem_sup_left (by simpa [V, a, b] using subset_span i.2)]
    have := h.trans ((Rk.triangle ..).trans (add_le_add this l))
    rwa [← ENNReal.ofReal_add c0 z0, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  refine ⟨{ κ := P, α := a, β := b, s₀ := (q ·), a := fun ω i => r (a i) ω, b := fun ω i => r (b i) ω, α_mem := by simp +contextual [a],
            β_mem := by simp +contextual [b], lies_s := fun _ => oq.apply _, lies_a := fun _ i => (or _ ?_).apply _,
            lies_b := fun _ i => (or _ ?_).apply _, small := ?_, large := ?_ }⟩
  · rcases i with i | i; exacts [off _ (.inl i.2), .of_fixed smul_zero]
  · rcases i with i | i; exacts [.of_fixed smul_zero, off _ (.inr i.2)]
  · obtain ⟨_, ⟨x, m, rfl⟩, le⟩ := exists_sample_of_fg (fg.map (comb K V))
    exact ⟨_, (φ.rank_map _).ge.trans (h x m), fun x e => le ⟨x, mem.2 e, rfl⟩⟩
  obtain ⟨_, ⟨x, m, rfl⟩, le⟩ := exists_sample_of_fg (fg.map (comb K a))
  have : Rk (span Kᵐᵒᵖ A) (((ideal K y).comap (comb K V)).map (comb K a)) ≤ .ofReal z := by
    rw [show (s * ·) = lmul K s from rfl, ← Submodule.map_span, Rk.map_left, ← Rk.self_inf] at near
    refine le_trans (Rk.anti_right ?_) near
    rintro f ⟨m, k⟩
    obtain ⟨f', m', w, hw, e⟩ := Submodule.mem_sup.1 k
    rw [← Subtype.range_coe (s := A), ← range_comb] at m
    rw [← Subtype.range_coe (s := B), ← range_comb] at m'
    obtain ⟨⟨x, rfl⟩, x', rfl⟩ := And.intro m m'
    refine ⟨Sum.elim x x', mem_of_eq_of_mem (s := (ideal K y : Set F)) ?_ hw, by simp [a]⟩
    rw [eq_sub_of_add_eq' e]; simp [V, a, b, mul_assoc, Finset.mul_sum, sub_eq_add_neg]
  have := excess_le (K := K) (S := A) (T := ∅) (y := comb K a x) (Λ := Λ) (r := (z + n * θ) / Λ) (by positivity) (by
    rw [mul_div_cancel₀ _ Λ0.ne', ENNReal.ofReal_add z0 (by positivity)]
    exact (Rk.anti_right (le.trans le_sup_right)).trans ((Rk.triangle ..).trans (add_le_add this ((Rk.map_le ..).trans l))))
  exact ⟨x, mem.1 m, show _ ≤ ‖comb K a x‖ by linarith⟩

variable (K F) in
theorem exists_tie_of_rich [HasPoints K F] {C v : ℝ} (C0 : 0 < C) (v0 : 0 < v) (δ0 : 0 < δ) : ∃ θ > 0, ∀ s : F, ∃ T₀ : Set GaussianFoundations.Site, T₀.Countable ∧
    ∀ T ⊇ T₀, T.Countable → ∀ Λ ≥ 1, ∀ A B : Set F, A.Finite → B.Finite → (∀ f ∈ A ∪ B, Lies Tᶜ f) → excess K Λ ((s * ·) '' A) B < θ →
      excess K (Λ * (C / θ)) B ∅ < θ → 1 - δ / 2 ≤ excess K (Λ * v) A ∅ → Nonempty (PointEvaluationData (emb K F).toRingHom T δ s (insert 0 A) (insert 0 B)) := by
  obtain ⟨Ω, U, p, hp⟩ := HasPoints.points (K := K) (F := F)
  obtain ⟨φ, hφ, hc⟩ := hp.exists_hom (.id K)
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, m * δ = 2 * (C + 1) := ⟨2 * (C + 1) / δ, by positivity, by field_simp⟩
  obtain ⟨θ, θ0, lt⟩ := exists_between (show 0 < min (min 1 (δ / 4)) (δ / 2 * v / (2 * m + 3)) by positivity)
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀ (c := 2 * m + 3) (by positivity)] at lt
  refine ⟨θ, θ0, fun s => ?_⟩
  obtain ⟨T₀, -, c₀, o⟩ := (hφ s).fst.exists_countable
  refine ⟨T₀, c₀, fun T sub cT Λ Λ1 A B fA fB off near few rich => ?_⟩
  have Λ0 : 0 < Λ := by linarith
  obtain ⟨y₁, r₁, p₁, near, l₁⟩ := exists_of_excess_lt near
  obtain ⟨y₂, r₂, p₂, few, l₂⟩ := exists_of_excess_lt few
  obtain ⟨y, i₁, i₂, l⟩ := exists_ideal_sup K y₁ y₂
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, m * Λ < n ∧ n ≤ m * Λ + Λ :=
    ⟨⌊m * Λ⌋₊ + 1, mod_cast Nat.lt_floor_add_one _, by push_cast; exact add_le_add (Nat.floor_le (by positivity)) Λ1⟩
  have := norm_nonneg y₁; have := norm_nonneg y₂
  refine nonempty_evaluation_data_of_le_excess (θ := 2 * θ) (y := y) (z := Λ * θ) (c := Λ * C) (Λ := Λ * v) (n := n) (fun s => ⟨_, hφ s⟩) hc (hφ s) cT (o.mono sub) fA fB off
    (by positivity) (by positivity) (by positivity) (by linarith) ((Rk.anti_right (sup_le_sup_left i₁ _)).trans (near.trans (by gcongr; linarith)))
    ((Rk.anti_right (by simpa using i₂)).trans (few.trans (ENNReal.ofReal_le_ofReal ?_))) ?_ (le_trans ?_ rich)
  · grw [show r₂ ≤ θ by linarith]; exact le_of_eq (by field_simp)
  · nlinarith [mul_lt_mul_of_pos_right lo δ0, mul_le_mul_of_nonneg_left lt.1.2.le n.cast_nonneg, lt.1.1]
  have : (Λ * θ + n * (2 * θ)) / (Λ * v) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [mul_lt_mul_of_pos_left lt.2 Λ0]
  linarith

end FormsAsCovers.Hall.Pad
