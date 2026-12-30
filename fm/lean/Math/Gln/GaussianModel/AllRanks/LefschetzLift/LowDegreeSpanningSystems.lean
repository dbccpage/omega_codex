import Gln.GaussianModel.AllRanks.LefschetzLift.SmallAmbientSpace
import Mathlib.Data.Pi.Interval
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology
open GaussianFoundations.TestsBoundedBy (odd)
open scoped Pointwise

variable {K M M' A ι κ α β : Type} [OpField K] [Ring A] [AddCommGroup M] [AddCommGroup M'] [Module Kᵐᵒᵖ M] [Module Kᵐᵒᵖ M'] [Fintype κ]
  {X X' Y Z : RIdeal K} {S : Set Site} {c ε : ℝ}

theorem real_smul_le (a : K) (h : Y ≤ RIdeal.colon Z a) : Rk.real (a • X) Z ≤ Rk.real X Y :=
  (Rk.real_map_left (DistribSMul.toLinearMap Kᵐᵒᵖ K a) X Z).trans_le (Rk.real_mono' le_rfl h)

theorem real_iSup_le (s : Finset α) (X : α → RIdeal K) (Y) : Rk.real (⨆ i ∈ s, X i) Y ≤ ∑ i ∈ s, Rk.real (X i) Y := by
  rw [← Finset.sup_eq_iSup]
  exact (ENNReal.toReal_mono (by simp [Gauge.ne_top]) (Rk.finsetSup_le s X Y)).trans (ENNReal.toReal_sum (by simp [Gauge.ne_top])).le

theorem real_le_add (h : X ≤ Y ⊔ X') : Rk.real X Z ≤ Rk.real Y Z + Rk.real X' Z :=
  (Rk.real_mono' h (sup_idem Z).le).trans (Rk.real_sup_sup ..)

def times (f : M →+ K) (I : Submodule Kᵐᵒᵖ M) (X : RIdeal K) : RIdeal K := ⨆ c ∈ I, f c • X

variable {f : M →+ K} {I I' : Submodule Kᵐᵒᵖ M}

theorem times_le : times f I X ≤ Y ↔ ∀ c ∈ I, ∀ v ∈ X, f c * v ∈ Y := by simp [times, RIdeal.smul_le]

theorem mem_times {c v} (a : c ∈ I) (b : v ∈ X) : f c * v ∈ times f I X := times_le.1 le_rfl c a v b

theorem times_mono (l : I ≤ I') : times f I X ≤ times f I' X := biSup_mono l

theorem times_sup : times f (I ⊔ I') X = times f I X ⊔ times f I' X := le_antisymm (times_le.2 fun _ m v n => by
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add, add_mul]; exact Submodule.add_mem_sup (mem_times p n) (mem_times q n)) (sup_le (times_mono le_sup_left) (times_mono le_sup_right))

@[simps!] def form (x : κ → K) (m : K →+* K) : (κ → K) →+ K := .mk' (fun c => ∑ i, x i * m (c i)) (by simp [mul_add, Finset.sum_add_distrib])

def Rich (S : Set Site) (x : κ → K) (W : RIdeal K) (c ε : ℝ) : Prop :=
  ∀ m : K →+* K, (∀ a, Lies Sᶜ (m a)) → ∀ I, Rk.real ⊤ I ≤ c → Rk.real W (times (form x m) I ⊤) ≤ ε

variable {x : κ → K}

theorem Rich.mono {c' ε'} (h : Rich S x X c ε) (a : c' ≤ c) (b : ε ≤ ε') : Rich S x X c' ε' := fun m o I l => (h m o I (l.trans a)).trans b

theorem IsSum.rich {ρ : ι → A →+* K} {σ} (h : IsSum S ρ σ) {T} (sub : S ⊆ T) {x : κ → A}
    (k : ∀ i e, e * e = e → Lies S e → (∀ a, Commute e (ρ i a)) → Rich T (ρ i <| x ·) (QuaternionForms.img e) c (ε * ‖e‖)) : Rich T (σ <| x ·) ⊤ c ε := fun m o I l => by
  obtain ⟨s, a, b, on, one, size, idem, comm⟩ := h
  calc _ ≤ Rk.real (⨆ p ∈ s, b p • QuaternionForms.img (a p * b p)) _ := Rk.real_mono' (RIdeal.eq_top_iff.2 (one ▸ Submodule.sum_mem_biSup (by simp [idem]))).ge le_rfl
    _ ≤ ∑ p ∈ s, ε * ‖a p * b p‖ := (real_iSup_le ..).trans (Finset.sum_le_sum fun p _ => le_trans (real_smul_le _ ?_)
      (k p.2 _ (by rw [mul_assoc, idem]) (lies_mul (on p).1 (on p).2) (fun y => by rw [commute_iff_eq, mul_assoc, (comm p y).1, ← mul_assoc, (comm p y).2, mul_assoc]) m o I l))
    _ = ε := by rw [← Finset.mul_sum, size, mul_one]
  refine times_le.2 fun c n v _ => RIdeal.mem_colon.2 ?_
  convert mem_times (f := form (σ <| x ·) m) (X := ⊤) (v := b p * v) n trivial using 1
  simp only [form_apply, Finset.sum_mul, Finset.mul_sum, ← mul_assoc, (comm p _).1]
  simp only [(((on p).2.mono sub).apart (o _) disjoint_compl_right).commute.right_comm]

theorem exists_petridis [Module.Finite Kᵐᵒᵖ M] (f : M →+ K) (X Y : RIdeal K) {l η : ℝ} (p : 0 ≤ l) (pos : 0 < η) :
    ∃ V, l * Rk.real ⊤ V ≤ Rk.real (times f ⊤ X) Y + η ∧ ∀ B, Rk.real (times f V X) (times f B X ⊔ Y) ≤ l * Rk.real V B + η := by
  let Φ (V) := Rk.real (times f V X) Y + l * Rk.real ⊤ V
  obtain ⟨V, lt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ V, Φ V) pos)
  have min (B) : Φ V ≤ Φ B + η := by linarith [ciInf_le (f := Φ) ⟨0, forall_mem_range.2 fun _ => add_nonneg (by simp) (mul_nonneg p (by simp))⟩ B]
  refine ⟨V, (le_add_of_nonneg_left (Rk.real_nonneg ..)).trans ((min ⊤).trans (by simp [Φ])), fun B => ?_⟩
  have a := min (V ⊓ B)
  have b := Rk.real_sup_left (times f (V ⊓ B) X) (times f V X) Y
  rw [sup_of_le_right (times_mono inf_le_left)] at b
  simp only [Φ, Rk.real_inf_right ⊤ V B, top_inf_eq] at a
  linarith [Rk.real_mono' (le_refl (times f V X)) (sup_le_sup_right (times_mono (f := f) (X := X) (inf_le_right : V ⊓ B ≤ B)) Y)]

theorem petridis_sup [Module.Finite Kᵐᵒᵖ M'] {g : M' →+ K} {e : α → M →ₗ[Kᵐᵒᵖ] M'} {t : α → K} (ge : ∀ a c, g (e a c) = t a * f c)
    (stable : ∀ a, ∀ v ∈ Y, t a * v ∈ Y) {V} {l η : ℝ} (h : ∀ B, Rk.real (times f V X) (times f B X ⊔ Y) ≤ l * Rk.real V B + η) (s : Finset α) (B) :
    Rk.real (times g (s.sup (V.map <| e ·)) X) (times g B X ⊔ Y) ≤ l * Rk.real (s.sup (V.map <| e ·)) B + s.card * η := by
  induction s using Finset.cons_induction generalizing B with
  | empty => simp [show times g ⊥ X = ⊥ from bot_unique (times_le.2 (by simp))]
  | cons a s _ ih =>
    have : Rk.real (times g (V.map (e a)) X) (times g B X ⊔ Y) ≤ Rk.real (times f V X) (times f (B.comap (e a)) X ⊔ Y) := by
      refine (Rk.real_mono' (times_le.2 ?_) le_rfl).trans (real_smul_le (t a) (sup_le (times_le.2 fun c n v k => ?_)
        fun v n => Submodule.mem_sup_right (stable a v n)))
      · rintro _ ⟨c, n, rfl⟩ v k; rw [ge, mul_assoc]; exact RIdeal.mul_mem_smul _ (mem_times n k)
      · rw [RIdeal.mem_colon, ← mul_assoc, ← ge]; exact Submodule.mem_sup_left (mem_times n k)
    rw [Finset.sup_cons, times_sup, Rk.real_sup_left, Rk.real_sup_left, ← sup_assoc, ← times_sup, Rk.real_map_left, Finset.card_cons, Nat.cast_succ]
    linarith [ih (V.map (e a) ⊔ B), h (B.comap (e a))]

theorem real_times_le [Fintype β] {g : M' →+ K} {e : α → M →ₗ[Kᵐᵒᵖ] M'} {t : α → K} {q : β → K} (ge : ∀ a c, g (e a c) = f c * t a)
    (good : ∀ b, (∀ c, Commute (q b) (f c)) ∧ (∀ c, Commute (q b) (g c)) ∧ ∀ v ∈ Y, q b * v ∈ Y) (span : ⊤ ≤ Z ⊔ ⨆ (b) (a), (q b * t a) • X)
    (maps : ∀ c, ∀ v ∈ Z, f c * v ∈ Y) {V W B} (l : ∀ a, .map (e a) V ≤ W) :
    Rk.real (times f V ⊤) (times g B ⊤) ≤ Rk.real Y ⊥ + Fintype.card β * Rk.real (times g W X) (times g B X ⊔ Y) := by
  have : times f V ⊤ ≤ Y ⊔ ⨆ i ∈ Finset.univ, q i • times g W X := times_le.2 fun c n => by
    change ⊤ ≤ RIdeal.colon (Y ⊔ ⨆ i ∈ Finset.univ, q i • times g W X) (f c)
    refine span.trans (sup_le (fun v k => Submodule.mem_sup_left (maps c v k)) (iSup₂_le fun i j => RIdeal.smul_le.2 fun v k => ?_))
    rw [RIdeal.mem_colon, mul_assoc, ← ((good i).1 c).left_comm, ← mul_assoc (f c), ← ge]
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.mem_univ i)
      (RIdeal.mul_mem_smul _ (mem_times (l j (Submodule.mem_map_of_mem n)) k))))
  refine (Rk.real_mono' this le_rfl).trans ((Rk.real_sup_left _ _ _).trans_le (add_le_add (Rk.real_mono' le_rfl bot_le) ((real_iSup_le ..).trans ?_)))
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => real_smul_le _ (sup_le (times_le.2 fun c n v _ => ?_) fun v n => Submodule.mem_sup_left ((good i).2.2 v n))
  rw [RIdeal.mem_colon, ((good i).2.1 c).left_comm]
  exact Submodule.mem_sup_right (mem_times n trivial)

theorem Rich.mul [Fintype α] [Fintype β] {c₀ r : ℝ} (h : Rich S x ⊤ c₀ ε) (p₀ : 0 < c₀) (p : 0 < c) (pr : 0 < r) {t : α → K} {q : β → K}
    (qt : ∀ a b, Commute (q b) (t a)) (good : ∀ u ∈ range t ∪ range q, Lies S u ∧ (∀ i, Commute u (x i)) ∧ ∀ v ∈ Y, u * v ∈ Y)
    (span : ⊤ ≤ Z ⊔ ⨆ (b) (a), (q b * t a) • X) (maps : ∀ i a, Lies Sᶜ a → (∀ v ∈ X, x i * a * v ∈ X' ⊔ Y) ∧ ∀ v ∈ Z, x i * a * v ∈ Y)
    (small : Rk.real X' ⊥ ≤ r) : Rich S (fun i : κ × α => x i.1 * t i.2) ⊤ c (ε + Rk.real Y ⊥ + Fintype.card β * (4 * r / c₀ * c)) := fun m o I l => by
  classical
  have comm {u} (n : u ∈ range t ∪ range q) (a) : Commute u (m a) := ((good u n).1.apart (o a) disjoint_compl_right).commute
  have cf {u} (n : u ∈ range t ∪ range q) (c) : Commute u (form x m c) := .sum_right _ _ _ fun i _ => ((good u n).2.1 i).mul_right (comm n _)
  have cg (i c) : Commute (q i) (form (fun i : κ × α => x i.1 * t i.2) m c) :=
    .sum_right _ _ _ fun _ _ => (((good _ (.inr ⟨i, rfl⟩)).2.1 _).mul_right (qt ..)).mul_right (comm (.inr ⟨i, rfl⟩) _)
  obtain ⟨e, ge⟩ : ∃ e : α → (κ → K) →ₗ[Kᵐᵒᵖ] κ × α → K, ∀ a c, form (fun i : κ × α => x i.1 * t i.2) m (e a c) = t a * form x m c := by
    refine ⟨fun a => .pi fun i => if i.2 = a then .proj i.1 else 0, fun a c => ?_⟩
    rw [(cf (.inl ⟨a, rfl⟩) c).eq]
    simp [Fintype.sum_prod_type, apply_ite (fun l : _ →ₗ[Kᵐᵒᵖ] K => l c), apply_ite m, Finset.sum_mul, (comm (.inl ⟨a, rfl⟩) _).right_comm]
  replace maps (c) : (∀ v ∈ X, form x m c * v ∈ X' ⊔ Y) ∧ ∀ v ∈ Z, form x m c * v ∈ Y := by
    simp only [form_apply, Finset.sum_mul]
    exact ⟨fun v n => sum_mem fun i _ => (maps i _ (o _)).1 v n, fun v n => sum_mem fun i _ => (maps i _ (o _)).2 v n⟩
  specialize h m o
  generalize form x m = f at *
  generalize form (fun i : κ × α => x i.1 * t i.2) m = g at *
  obtain ⟨η, pos, η₁, η₂⟩ : ∃ η > 0, η ≤ r ∧ Fintype.card α * η ≤ 2 * r / c₀ * c :=
    let ⟨η, a, b⟩ := exists_pos_mul_lt (a := 2 * r / c₀ * c) (by positivity) (Fintype.card α); ⟨min r η, by positivity, by simp, le_trans (by gcongr; simp) b.le⟩
  obtain ⟨V, size, near⟩ := exists_petridis f X Y (l := 2 * r / c₀) (by positivity) pos
  have large : Rk.real ⊤ V ≤ c₀ := by
    have := real_le_add (Z := Y) (times_le (I := ⊤).2 fun c _ => (maps c).1)
    rw [Gauge.real_self] at this
    refine le_of_mul_le_mul_left (a := 2 * r / c₀) ?_ (by positivity)
    linarith [Rk.real_mono' (le_refl X') (bot_le (a := Y)), div_mul_cancel₀ (2 * r) p₀.ne']
  have a := (petridis_sup ge (fun a => (good _ (.inl ⟨a, rfl⟩)).2.2) near .univ I).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((Rk.real_mono' le_top le_rfl).trans l) (by positivity)) η₂)
  have b := real_times_le (B := I) (fun a c => (ge a c).trans (cf (.inl ⟨a, rfl⟩) c).eq) (fun b => ⟨cf (.inr ⟨b, rfl⟩), cg b, (good _ (.inr ⟨b, rfl⟩)).2.2⟩) span
    (maps · |>.2) fun a => Finset.le_sup (f := (V.map <| e ·)) (Finset.mem_univ a)
  refine (Rk.real_triangle _ _ _).trans ((add_le_add (h V large) (b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left a (by simp))))).trans_eq (by ring))

theorem Rich.smul (h : Rich S x ⊤ c ε) (g : 𝔖) : Rich (g '' S) (g • x) ⊤ c ε := fun m o I l => by
  refine le_trans (ENNReal.toReal_mono (Rk.ne_top _ _) ?_) (h ((MulSemiringAction.toRingHom 𝔖 K g⁻¹).comp m)
    (fun a => lies_smul_iff.2 ((o a).mono fun t n k => n ⟨_, k, by simp⟩)) I l)
  rw [← Rk_push (φ := MulSemiringAction.toRingHom 𝔖 K g) (by simp) ⊤ (times (form x _) I ⊤)]
  refine Rk.mono (by simp) ((RIdeal.gc _).l_le (times_le.2 fun c n v _ => ?_))
  simpa [Finset.smul_sum] using mem_times (f := form (g • x) m) (X := ⊤) (v := g • v) n trivial

theorem Rich.copies [Fintype ι] (h : Rich S x ⊤ c ε) (d : S.Countable) (l : S ⊆ range odd) {u : ι → Site} (inj : u.Injective) (few : Fintype.card ι ≤ c) :
    (1 - ε) * Fintype.card ι ≤ Mx.rk (.of fun i k => move (mixed (range odd) (odd (u i))) (x k)) := by
  let y (i) := move (mixed (range odd) (odd (u i))) x
  let r (i) : (κ → K) →ₗ[Kᵐᵒᵖ] K := ∑ k, y i k • .proj k
  suffices ∀ s : Finset ι, Rk.real ⊤ (s.inf fun i => (r i).ker) ∈ Icc ((1 - ε) * s.card) s.card by
    refine (this .univ).1.trans_eq (congrArg _ (.trans (congrArg _ ?_) (Rk.range_left ..).symm))
    ext; simp [r, y, funext_iff, Matrix.mulVec, dotProduct, fun e k => map_move e (· k) (fun _ _ => rfl) x]
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    rw [Finset.inf_cons, inf_comm, Rk.real_inf_right, top_inf_eq, Finset.card_cons, Nat.cast_succ, ← Submodule.comap_bot (r i), ← Rk.real_map_left]
    have sum := Rk.real_add_of_le (le_top (a := (s.inf fun i => (r i).ker).map (r i))) bot_le
    rw [show Rk.real (⊤ : RIdeal K) ⊥ = 1 by simp [Gauge.real]] at sum
    suffices Rk.real ⊤ ((s.inf fun i => (r i).ker).map (r i)) ∈ Icc 0 ε by constructor <;> linarith [ih.1, ih.2, this.1, this.2]
    obtain ⟨T, cT, o⟩ := exists_lies x
    obtain ⟨g, e⟩ := GaussianFoundations.Site.exists_extend (d.union cT) (mixed (range odd) (odd (u i))).injective.injOn
    obtain ⟨T', off, cT', o'⟩ := (lies_pi (S := (g '' S)ᶜ) (x := fun j : s => y j).2 fun j => (lies_range ..).mono (by
      rintro _ ⟨t, rfl⟩ ⟨v, m, k⟩
      exact mixed_mixed.ne_slot (by simp [inj.eq_iff]; grind) (k.symm.trans ((e v (.inl m)).trans (mixed_of_mem (l m)))))).exists_countable
    obtain ⟨w, fix, out⟩ := exists_fix cT' (d.image g)
    refine ⟨by simp, le_trans (Rk.real_mono' le_rfl (times_le.2 fun c m v _ => RIdeal.mul_mem ?_ v))
      (h.smul g (moveHom w) (fun a => (lies_range w a).mono (by grind)) _ (ih.2.trans (le_trans (mod_cast s.card_le_univ) few)))⟩
    refine ⟨fun k => moveHom w (c k), ?_, ?_⟩
    · refine Submodule.mem_finsetInf.2 fun j k => ?_
      have (t : κ) : moveHom w (y j t) = y j t := move_eq_self w ((o'.apply ⟨j, k⟩).apply t) fix
      simpa [r, -moveHom_apply, this] using congrArg (moveHom w) (Submodule.mem_finsetInf.1 m j k)
    · simp [r, y, move_eq _ o fun t m => e t (.inr m)]

variable {s : ℕ}

def monomial (w : Fin s → ℕ) : MvPolynomial (Fin s) ℚ := ∏ i, .X i ^ w i

theorem monomial_add (v w : Fin s → ℕ) : monomial (v + w) = monomial v * monomial w := by simp [monomial, pow_add, Finset.prod_mul_distrib]

def Spans (c : MvPolynomial (Fin s) ℚ →+* K) (L : ℕ) (X Y : RIdeal K) : Prop := ⊤ ≤ Y ⊔ ⨆ w ≤ fun _ => L, c (monomial w) • X

theorem eventually_spans {p : MvPolynomial (Fin s) ℚ} (n : p ≠ 0) {η : ℝ} (pos : 0 < η) : ∀ᶠ L in atTop, ∀ {K : Type} [OpField K] [Algebra ℚ K] {c} {X Y : RIdeal K},
    Spans c L X Y → 1 - ‖c p‖ ≤ Rk.real Y ⊥ + η * L ^ s * Rk.real X ⊥ := by
  obtain ⟨e, mem, top⟩ := p.support.exists_max_image (fun w => toLex ⇑w) (by simpa)
  obtain ⟨k, bound⟩ : ∃ k, ∀ w ∈ p.support, ∀ i, w i ≤ k := ⟨_, fun w m i => (MvPolynomial.monomial_le_degreeOf i m).trans (p.degreeOf_le_totalDegree i)⟩
  have t (a : ℝ) : Tendsto (fun L : ℕ => (1 + a / L) ^ s) atTop (𝓝 1) := by simpa using ((tendsto_const_div_atTop_nhds_zero_nat a).const_add 1).pow s
  filter_upwards [((t (k + 1)).sub (t (1 - k))).eventually_le_const (u := η) (by simpa), eventually_gt_atTop k] with L small big K _ _ c X Y h
  let B : Finset (Fin s → ℕ) := Finset.Iic (fun _ => L + k) \ Finset.Icc (fun _ => k) fun _ => L
  have card : B.card ≤ η * L ^ s := by
    have : (L : ℝ) ≠ 0 := mod_cast by omega
    grw [← small, Finset.cast_card_sdiff fun w m => by simp_all [Pi.le_def]; grind]
    simp [Pi.card_Iic, Pi.card_Icc, sub_mul, ← mul_pow, add_mul, this, Nat.cast_sub (by omega : k ≤ L + 1), add_assoc, add_sub_assoc]
  have all (w : Lex (Fin s → ℕ)) : (∀ i, ofLex w i ≤ L + k) → c (monomial (ofLex w)) • X ≤ QuaternionForms.img (c p) ⊔ ⨆ w ∈ B, c (monomial w) • X := by
    induction w using WellFoundedLT.induction with | _ w ih
    intro l
    by_cases m : ofLex w ∈ B; exact le_sup_of_le_right (le_iSup₂_of_le _ m le_rfl)
    replace m (i) : k ≤ ofLex w i ∧ ofLex w i ≤ L := by simp only [B, Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Icc, Pi.le_def] at m; grind
    obtain ⟨u, add⟩ : ∃ u : Fin s → ℕ, u + ⇑e = ofLex w := ⟨ofLex w - e, funext fun i => Nat.sub_add_cancel ((bound e mem i).trans (m i).1)⟩
    refine RIdeal.smul_le.2 fun v x => ?_
    have : c (p * monomial u) * v ∈ QuaternionForms.img (c p) ⊔ ⨆ w ∈ B, c (monomial w) • X := Submodule.mem_sup_left (by simp [mul_assoc])
    rw [show p * monomial u = ∑ d ∈ p.support, p.coeff d • monomial (u + ⇑d) by
      conv_lhs => rw [p.as_sum]
      simp only [Finset.sum_mul, add_comm u, monomial_add, MvPolynomial.monomial_eq, MvPolynomial.smul_eq_C_mul, mul_assoc]; simp [monomial],
      map_sum, Finset.sum_mul, ← Finset.add_sum_erase _ _ mem, Submodule.add_mem_iff_left] at this
    · simpa [map_rat_smul, MvPolynomial.mem_support_iff.1 mem, add] using Submodule.smul_of_tower_mem _ (p.coeff e)⁻¹ this
    refine sum_mem fun d n => ?_
    rw [Finset.mem_erase] at n
    rw [map_rat_smul, smul_mul_assoc]
    refine Submodule.smul_of_tower_mem _ _ (ih (toLex (u + ⇑d)) ?_ (fun i => ?_) (RIdeal.mul_mem_smul _ x))
    · obtain ⟨i, a, b⟩ := (top d n.2).lt_of_ne fun e => n.1 (DFunLike.coe_injective e)
      exact ⟨i, fun j l => (congrArg (u j + ·) (a j l)).trans (congrFun add j), (Nat.add_lt_add_left b (u i)).trans_eq (congrFun add i)⟩
    · exact Nat.add_le_add ((Nat.le_add_right _ (e i)).trans ((congrFun add i).trans_le (m i).2)) (bound d n.2 i)
  have := real_le_add (Z := QuaternionForms.img (c p)) (h.trans (sup_le_sup_left (iSup₂_le fun w l => all (toLex w) fun i => (l i).trans (by simp)) Y))
  rw [Rk_real_top_img, Gauge.real_self_sup] at this
  refine this.trans (add_le_add (Rk.real_mono' le_rfl bot_le) ((real_iSup_le ..).trans ?_))
  grw [← card, ← nsmul_eq_mul]; exacts [Finset.sum_le_card_nsmul _ _ _ fun _ _ => real_smul_le _ bot_le, by simp]

end Grand.Lift
