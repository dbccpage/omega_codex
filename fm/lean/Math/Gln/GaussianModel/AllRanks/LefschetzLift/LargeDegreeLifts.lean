import Gln.GaussianModel.AllRanks.LefschetzLift.LowDegreeSpanningSystems

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology
open Chow (ch fibre)
open GaussianFoundations.TestsBoundedBy (odd)
open scoped Pointwise

variable {U K ι κ : Type} [AddCommGroup U] {𝒜 : ToricAlg U} [OpField K] {s : ℕ} (τ : Fin s → U) {S T : Set Site} {P D : Val U → ℝ}

def aug : Chow U →ₐ[ℝ] ℝ := Chow.Obeys.lift (f := 0) ⟨by simp, by simp, fun _ _ _ h => (h 0).elim fun i _ => Finset.prod_eq_zero (Finset.mem_univ i) rfl⟩

@[simp] theorem aug_of : aug (Chow.of D) = 0 := by by_cases t : IsToric D; exacts [Chow.Obeys.lift_of _ t, by simp [Chow.of_eq_zero_of_not_isToric t]]

@[simp] theorem augmentation_compatibility : aug (ch D) = 1 := by simpa [sub_eq_zero] using map_dvd aug (Chow.dvd_chernCharacter_sub D 0)

def cube : Val U → ℝ := fun G => ∑ j, max (G (τ j)) 0

@[fun_prop] theorem isPolytope_cube : IsPolytope (cube τ) := by unfold cube; fun_prop

theorem tendsto_cube (χ : Chow U →ₗ[ℝ] ℝ) (k : ℕ) (p : IsPolytope P) :
    Tendsto (fun L : ℕ => χ (ch (P + (k * L) • cube τ)) / L ^ s) atTop (𝓝 (k ^ s * χ (ch P * ∏ i, fibre (τ i)))) := by
  have one (n : ℕ) (φ : U) : ch (n • Toric.seg φ) = 1 + (n : ℝ) • fibre φ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, Chow.chernCharacter_add (by fun_prop) (by fun_prop), ih, Chow.chernCharacter_seg]
      simp [add_mul, mul_add, add_smul, add_assoc, ← sq, show fibre φ ^ 2 = 0 from Chow.of_posPart_sq φ]
  have (n : ℕ) : ch (P + n • cube τ) = ch P * ∏ i, (1 + (n : ℝ) • fibre (τ i)) := by
    simp only [← one]
    rw [← Chow.chernCharacter_sum (by fun_prop), ← Chow.chernCharacter_add p.toric (by fun_prop), ← Finset.smul_sum]; congr; ext; simp [cube, Toric.seg]
  simp only [this]
  suffices ∀ (t : Finset (Fin s)) z, Tendsto (fun L : ℕ => χ (z * ∏ i ∈ t, (1 + ((k * L : ℕ) : ℝ) • fibre (τ i))) / L ^ t.card) atTop
    (𝓝 (k ^ t.card * χ (z * ∏ i ∈ t, fibre (τ i)))) by simpa using this .univ (ch P)
  intro t
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t _ ih =>
    intro z
    convert (((ih z).div_atTop tendsto_natCast_atTop_atTop).add ((ih (z * fibre (τ i))).const_mul (k : ℝ))).congr' ?_ using 2
    · simp only [Finset.card_cons, Finset.prod_cons, mul_assoc]; ring
    filter_upwards [eventually_ne_atTop 0] with L n
    simp only [Finset.card_cons, Finset.prod_cons, add_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul, mul_assoc, pow_succ, Nat.cast_mul]
    field_simp

theorem exists_tendsto_aeval (χ : Chow U →ₗ[ℝ] ℝ) (d : IsPolytope D) (p : Polynomial ℝ) : ∃ γ, ∀ P, IsPolytope P →
    Tendsto (fun L : ℕ => χ (ch P * p.aeval (ch (D + L • cube τ))) / L ^ s) atTop (𝓝 (χ (ch P * ((∏ i, fibre (τ i)) * γ)))) := by
  induction p using Polynomial.induction_on' with
  | add _ _ a b =>
    obtain ⟨⟨x, a⟩, y, b⟩ := And.intro a b
    exact ⟨x + y, fun P p => by simpa only [map_add, mul_add, add_div] using (a P p).add (b P p)⟩
  | monomial k a =>
    refine ⟨(a * k ^ s) • ch (k • D), fun P p => ?_⟩
    convert (tendsto_cube τ χ k (p.add (d.nsmul k))).const_mul a using 2 with L
    · have := Chow.chernCharacter_sum (s := .range k) (D := fun _ => D + L • cube τ) (by fun_prop)
      rw [Finset.sum_const, Finset.prod_const, Finset.card_range] at this
      rw [add_assoc, mul_smul, ← smul_add, Chow.chernCharacter_add p.toric (by fun_prop), this, Polynomial.aeval_monomial, ← Algebra.smul_def, mul_smul_comm, map_smul,
        smul_eq_mul, mul_div_assoc]
    · rw [Chow.chernCharacter_add p.toric (by fun_prop), mul_right_comm (ch P)]; simp only [mul_smul_comm, map_smul, smul_eq_mul, mul_assoc]

theorem le_of_translates {α : Type*} [Lattice α] {N : (Val U → ℝ) → α} (h : ExactFrom N 0) {Z : α} (L : ℕ) (t : Finset (Fin s)) (p : IsPolytope P)
    (k : ∀ w ≤ fun _ => L, N (fun G => P G + ∑ i ∈ t, (max (G (τ i)) 0 + (w i : ℕ) * G (τ i))) ≤ Z) :
    N (fun G => P G + (L + 1 : ℕ) * ∑ i ∈ t, max (G (τ i)) 0) ≤ Z := by
  have one {P : Val U → ℝ} (p : IsPolytope P) (φ : U) (n : ℕ) (k : ∀ j ≤ n, N (fun G => P G + (max (G φ) 0 + j * G φ)) ≤ Z) :
      N (fun G => P G + (n + 1 : ℕ) * max (G φ) 0) ≤ Z := by
    induction n with
    | zero => simpa using k 0
    | succ n ih =>
      have sign (G : Val U) := (le_total (G φ) 0).imp (fun l => And.intro l (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg l)) fun l => And.intro l (mul_nonneg n.cast_nonneg l)
      refine le_trans (le_of_eq (congrArg N ?_)) (((zero_add P ▸ h.add p).sup (P := fun G => (n + 1 : ℕ) * max (G φ) 0) (Q := fun G => max (G φ) 0 + (n + 1 : ℕ) * G φ)
        (by fun_prop) (by fun_prop) ?_).trans (sup_le (ih fun j l => k j (by omega)) (k _ le_rfl)))
      · ext G; have := sign G; simp only [Pi.add_apply, Pi.sup_apply]; push_cast; grind
      · convert (isPolytope_unit φ).natCast_mul (n + 1) using 2 with G
        have := sign G; simp only [Pi.inf_apply]; push_cast; grind
  induction t using Finset.cons_induction generalizing P with
  | empty => simpa using k _ le_rfl
  | cons i t n ih =>
    convert one (P := fun G => P G + (L + 1 : ℕ) * ∑ i ∈ t, max (G (τ i)) 0) (by fun_prop) (τ i) L fun j l => ?_ using 3
    · rw [Finset.sum_cons]; ring
    convert ih (P := fun G => P G + (max (G (τ i)) 0 + j * G (τ i))) (by fun_prop) fun w le => ?_ using 3
    · ring
    convert k (Function.update w i j) (update_le_iff.2 ⟨l, fun _ _ => le _⟩) using 3
    rw [Finset.sum_cons, Function.update_self, add_assoc]; congr! 6; grind

variable (𝒜) in
def param : MvPolynomial (Fin s) ℚ →+* 𝒜.A :=
  ((Subalgebra.center ℚ 𝒜.A).val.comp (MvPolynomial.aeval fun i => ⟨𝒜.unit (τ i), Subalgebra.mem_center_iff.2 fun a => (𝒜.central _ a).symm⟩)).toRingHom

@[simp] theorem param_X (i) : param 𝒜 τ (.X i) = 𝒜.unit (τ i) := by simp [param]

theorem commute_param (p a) : Commute (param 𝒜 τ p) a := (Subalgebra.mem_center_iff.1 (SetLike.coe_mem _) a).symm

theorem param_monomial (w) : param 𝒜 τ (monomial w) = 𝒜.unit (∑ i, w i • τ i) := by
  unfold monomial
  induction Finset.univ (α := Fin s) using Finset.induction <;> simp [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, *]

def Thin (S : Set Site) (σ : 𝒜.A →+* K) (D : Val U → ℝ) (L : ℕ) (r ε : ℝ) : Prop :=
  ∃ X X' Y : RIdeal K, Spans (σ.comp (param 𝒜 τ)) L X Y ∧ Rk.real X' ⊥ ≤ r ∧ Rk.real Y ⊥ ≤ ε ∧
    ∀ a c, Lies Sᶜ c → (a ∈ 𝒜.sec D → X ≤ X'.colon (σ a * c)) ∧ Y ≤ Y.colon (σ a * c)

variable {τ} {ρ : ι → 𝒜.A →+* K} {σ : 𝒜.A →+* K} {N : Source S ρ}

theorem Boxed.thin {P : ℕ → Val U → ℝ} {J L : ℕ} {w m t} (B : Boxed N J (P · + cube τ + L • cube τ) w m t) (p : ∀ j, IsPolytope (P j)) (d : IsPolytope D)
    (pos : ∀ j, 0 ≤ w j) {k} (l : k ≤ J) :
    Thin τ B.T B.σ D L (∑ j ∈ .range k, w j / N.chi (ch (P j + cube τ + L • cube τ)) * N.chi (ch (D + (P j + cube τ)))) (∑ j ∈ .Ico k J, w j) := by
  have q (j) := (p j).add (isPolytope_cube τ)
  refine ⟨⨆ j ∈ Finset.range k, (N.sec (P j + cube τ)).map (B.β j), ⨆ j ∈ Finset.range k, (N.sec (D + (P j + cube τ))).map (B.β j),
    ⨆ j ∈ Finset.Ico k J, (B.β j).range, B.cover.ge.trans (iSup₂_le fun j lt => ?_), (real_iSup_le ..).trans (Finset.sum_le_sum fun j m => B.size (by grind) (d.add (q j))),
    (real_iSup_le ..).trans (Finset.sum_le_sum fun j m => ?_), fun a c o => ⟨fun sec => iSup₂_le ?_, iSup₂_le ?_⟩⟩
  · obtain le | lt := le_or_gt k j; exact le_sup_of_le_left (le_iSup₂_of_le j (by grind) le_rfl)
    rw [← B.onto, Submodule.map_le_iff_le_comap]
    refine le_trans (le_of_eq (congrArg _ (by ext; simp [cube]; ring))) (le_of_translates τ N.exact L .univ (p j) fun w le ξ m => ?_)
    have := N.act_mem (isPolytope_unit _) (by have := p j; fun_prop) (𝒜.unit_mem (-∑ i, w i • τ i)) m
    rw [show (fun G : Val U => G (-∑ i, w i • τ i)) + _ = P j + cube τ by ext; simp [cube, Finset.sum_add_distrib]; ring] at this
    refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem le (RIdeal.mem_smul.2
      ⟨_, Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_range.2 lt) (Submodule.mem_map_of_mem this)), ?_⟩)))
    simp [param_monomial, ← B.β_act, ← mul_assoc, ← map_mul, ← AddChar.map_add_eq_mul]
  · rw [← B.onto]
    refine (B.size (by grind) ((q j).add (by fun_prop))).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_of_le_one_right (pos j) (div_self_le_one _)
  · rintro j m _ ⟨ξ, n, rfl⟩
    rw [RIdeal.mem_colon, mul_assoc, ← B.β_smul _ _ o, ← B.β_act]
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem m (Submodule.mem_map_of_mem (N.act_mem d (q j) sec
      (N.smul_mem (q j) (o.mono (compl_subset_compl.2 B.subset)) ξ n))))
  · rintro j m _ ⟨ξ, rfl⟩
    rw [RIdeal.mem_colon, mul_assoc, ← B.β_smul _ _ o, ← B.β_act]
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem m ⟨_, rfl⟩)

def Lives (S : Set Site) (σ : 𝒜.A →+* K) : Prop := ∀ a, Lies (S ∪ (range odd)ᶜ) (σ a) ∧ ∀ b, Across (range odd) (σ a) (σ b)

theorem IsSum.lives (h : IsSum S ρ σ) (l : S ⊆ range odd) (k : ∀ i, Lives S (ρ i)) : Lives S σ := fun x => by
  obtain ⟨s, a, b, on, one, -, -, comm⟩ := h
  rw [show σ x = ∑ p ∈ s, b p * ρ p.2 x * a p by simp [(comm _ x).1, mul_assoc, ← Finset.mul_sum, one]]
  refine ⟨lies_sum fun p _ => lies_mul (lies_mul ((on p).2.mono le_sup_left) (k _ x).1) ((on p).1.mono le_sup_left), fun y e f same far => ?_⟩
  rw [← moveHom_apply, map_sum]
  refine .sum_left _ _ _ fun p _ => ?_
  have u := congrArg (moveHom f) (comm p y).1
  have v := congrArg (moveHom f) (comm p y).2
  simp only [map_mul, moveHom_apply, move_congr ((on p).1.mono l) same, move_congr ((on p).2.mono l) same] at u v ⊢
  exact SemiconjBy.mul_left (.mul_left u ((k p.2 x).2 y e f same far)) v

variable (τ S ρ) in
structure Stages (χ : Chow U →ₗ[ℝ] ℝ) where
  T : ℕ → Set Site
  σ : ℕ → 𝒜.A →+* K
  {z : ℕ → (Val U → ℝ) → ℝ}
  {Good : ℕ → (Val U → ℝ) → ℕ → Prop}
  X (n) : Lifted (σ n) (z n) (Good n)
  sum (n) : (T n).Countable ∧ S ⊆ T n ∧ T n ⊆ range odd ∧ IsSum (T n) ρ (σ n)
  good {P : Val U → ℝ} : IsPolytope P → ∃ k, ∀ᶠ n in atTop, Good n P k
  tendsto {P : Val U → ℝ} : IsPolytope P → Tendsto (z · P) atTop (𝓝 (χ (ch P)))
  thin {D : Val U → ℝ} {ε} : IsPolytope D → 0 < ε → ∃ C > 0, ∀ L₀, ∀ᶠ n in atTop, ∃ L ≥ L₀, Thin τ (T n) (σ n) D L (C / L ^ s) ε

theorem exists_cofinal [Countable U] (d : IsPolytope D) : ∃ e : ℕ → Val U → ℝ, (∀ j, IsPolytope (e j)) ∧ (∀ j, D ≤ e j) ∧ ∀ P, IsPolytope P → ∃ j, P ≤ e j := by
  classical
  obtain ⟨f, onto⟩ := exists_surjective_nat (Finset U)
  refine ⟨fun j => D ⊔ fun G => (insert 0 (f j)).sup' (by simp) (G ·), fun _ => by fun_prop, fun _ => le_sup_left, fun P p => ?_⟩
  obtain ⟨j, -, h⟩ := onto.exists.1 (isPolytope_iff.1 p)
  exact ⟨j, le_sup_of_le_right fun G => (h G).elim fun φ k => Finset.le_sup'_of_le _ (Finset.mem_insert_of_mem k.1) k.2.ge⟩

theorem Source.exists_boxes [Countable U] (N : Source S ρ) {z} (ne : N.chi (z * ∏ i, fibre (τ i)) ≠ 0) :
    ∃ e : ℕ → Val U → ℝ, (∀ j, IsPolytope (e j)) ∧ (∀ P, IsPolytope P → ∃ j, P ≤ e j) ∧
      ∃ c > 0, ∀ j, ∃ C, ∀ᶠ L : ℕ in atTop, N.chi (ch (e j + cube τ + L • cube τ)) ∈ Icc (c * L ^ s : ℝ) (C * L ^ s) := by
  obtain ⟨P, p, ne⟩ : ∃ P, IsPolytope P ∧ N.chi (ch (P + cube τ) * ∏ i, fibre (τ i)) ≠ 0 := by
    contrapose! ne
    exact congr($(Chow.chernCharacter_ext (χ := N.chi ∘ₗ .mulRight ℝ _) (χ' := 0) (isPolytope_cube τ).toric fun P p => add_comm P _ ▸ ne P p) z)
  have lim {P} (p : IsPolytope P) := tendsto_cube τ N.chi 1 (p.add (isPolytope_cube τ))
  simp only [one_mul, Nat.cast_one, one_pow] at lim
  obtain ⟨c, pos, lt⟩ := exists_between ((ge_of_tendsto' (lim p) fun L => by rw [← N.rank (by fun_prop)]; positivity).lt_of_ne' ne)
  obtain ⟨e, q, le, top⟩ := exists_cofinal p
  refine ⟨e, q, top, c, pos, fun j => (lim (q j)).isBoundedUnder_le.imp fun C h => ?_⟩
  filter_upwards [eventually_map.1 h, (lim p).eventually_const_le lt, eventually_gt_atTop 0] with L a b n
  refine ⟨((le_div_iff₀ (by positivity)).1 b).trans ?_, (div_le_iff₀ (by positivity)).1 a⟩
  have := q j
  rw [← N.rank (by fun_prop), ← N.rank (by fun_prop)]
  exact ENNReal.toReal_mono (Rk_ne_top (N.fg (by fun_prop)) _) (Rk.mono_left (N.exact.mono (by fun_prop) (by fun_prop) (by grw [le j])))

theorem Liftable.stages [Countable U] [Algebra ℚ K] {ξ z} (h : Liftable 𝒜 τ ξ) (zero : aug ξ = 0) (N : Source S ρ) (piv : HasPivots ρ) (cS : S.Countable)
    (sub : S ⊆ range odd) (lives : ∀ i, Lives S (ρ i)) (hs : s ≠ 0) (ne : N.chi (z * ∏ i, fibre (τ i)) ≠ 0) :
    ∃ (a : ℝ) (γ : Chow U), a ≠ 0 ∧ Nonempty (Stages τ S ρ (a • N.chi ∘ₗ .mulRight ℝ ((∏ i, fibre (τ i)) * γ + ξ))) := by
  obtain ⟨H, b, p, hH, pos, real⟩ := h
  obtain ⟨γ, lim⟩ := exists_tendsto_aeval τ N.chi hH p
  obtain ⟨e, q, top, c, pc, k⟩ := N.exists_boxes ne
  choose C k using k
  have (n : ℕ) := ((eventually_gt_atTop n).and ((tendsto_id.const_mul_atTop' b.succ_pos).eventually
    (((((tendsto_pow_atTop hs).comp tendsto_natCast_atTop_atTop).const_mul_atTop pc).eventually_ge_atTop 1).and
      ((eventually_all_finite (finite_Iio (n + 1))).2 fun j _ => k j)))).exists
  choose Λ big one size using this
  have pΛ (n) : 0 < Λ n := n.zero_le.trans_lt (big n)
  obtain ⟨w, total, hw⟩ : ∃ w : ℕ → ℕ → ℝ, (∀ n, ∑ j ∈ .range (n + 1), w n j = 1) ∧ ∀ n j, w n j ∈ Icc ((1 / 2) ^ j / 2) ((1 / 2) ^ j) := by
    have (n : ℕ) : (1 : ℝ) ≤ ∑ j ∈ .range (n + 1), (1 / 2) ^ j := by rw [Finset.sum_range_succ']; simp; positivity
    exact ⟨fun n j => (1 / 2) ^ j / ∑ j ∈ .range (n + 1), (1 / 2) ^ j, fun n => by rw [← Finset.sum_div, div_self (one_pos.trans_le (this n)).ne'],
      fun n j => ⟨div_le_div_of_nonneg_left (by positivity) (one_pos.trans_le (this n)) (sum_geometric_two_le _), div_le_self (by positivity) (this n)⟩⟩
  have pw (n j) : 0 < w n j := lt_of_lt_of_le (by positivity) (hw n j).1
  choose m hm using fun j => exists_nat_ge (C j * b.succ ^ s / ((1 / 2) ^ j / 2))
  have B (n) : Boxed N (n + 1) (e · + cube τ + (b.succ * Λ n) • cube τ) (w n) m ((Λ n : ℝ) ^ s)⁻¹ := Nonempty.some <| by
    refine piv.boxed N cS sub (lives · · |>.1) (fun j => by have := q j; fun_prop) ⟨by positivity, mod_cast Nat.cast_inv_le_one _⟩ (total n) fun j l =>
      ⟨pw n j, (hw n j).2.trans ((pow_le_one₀ (by simp) (by norm_num)).trans ((one n).trans (size n j l).1)), ?_⟩
    have := pΛ n
    refine (mul_le_mul_of_nonneg_left (size n j l).2 (by positivity)).trans (le_trans (le_of_eq ?_) (mul_le_mul (hm j) (hw n j).1 (by positivity) (by simp)))
    simp only [id, Nat.cast_mul, mul_pow]; field_simp
  have val (n) : aug (p.aeval (ch (H + Λ n • cube τ)) + (Λ n : ℝ) ^ s • ξ) = p.eval 1 := by simp [zero, ← Polynomial.aeval_algHom_apply]
  have X (n) := Nonempty.some <| Realised.lifted (ν := p.aeval (ch (H + Λ n • cube τ)) + (Λ n : ℝ) ^ s • ξ) (B := b • (H + Λ n • cube τ))
    (by have := real _ (pΛ n); rwa [Fintype.card_fin] at this) (by fun_prop) (ε := aug.toLinearMap) (by simp) (pos.trans_eq (val n).symm) (B n).small (B n).countable (B n).odd
    (have (i : ι) : Lives (B n).T (ρ i) := fun a => (lives i a).imp_left (·.mono (union_subset_union_left _ (B n).subset))
    forall_mem_insert.2 ⟨(B n).sum.lives (B n).odd this, forall_mem_range.2 this⟩) (B n).F (B n).lies (B n).comm ((Finset.Iic n).sup (fun j => j.pair (m j)) + 1)
  refine ⟨(p.eval 1)⁻¹, γ, inv_ne_zero pos.ne', ⟨_, _, X, fun n => ⟨(B n).countable, (B n).subset, (B n).odd, (B n).sum⟩, fun {P} hP => ?_, fun {P} hP => ?_, fun {D ε} d pε => ?_⟩⟩
  · obtain ⟨j, le⟩ := top _ (hP.add (hH.nsmul b))
    refine ⟨j.pair (m j), (eventually_ge_atTop j).mono fun n l => ⟨Nat.le_succ_of_le (Finset.le_sup (f := fun j : ℕ => j.pair (m j)) (Finset.mem_Iic.2 l)),
      fun x k => (B n).parts (by omega) x ((B n).small.exact.mono (by fun_prop) (by have := q j; fun_prop) (fun G => ?_) k)⟩⟩
    have : 0 ≤ cube τ G := by unfold cube; positivity
    have l := le G
    simp at l ⊢; linarith [mul_nonneg (Λ n).cast_nonneg this]
  · convert (((lim P hP).comp (tendsto_atTop_mono (big · |>.le) tendsto_id)).add_const (N.chi (ch P * ξ))).const_mul (p.eval 1)⁻¹ using 2 with n
    · have := pΛ n
      rw [AlgHom.toLinearMap_apply, val, (B n).chi]
      simp only [LinearMap.smul_apply, mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul, Function.comp]; field_simp
    · simp [mul_add]
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (half_pos pε) one_half_lt_one
  have nonneg (j) : 0 ≤ N.chi (ch (D + (e j + cube τ))) := by have := q j; rw [← N.rank (by fun_prop)]; simp
  refine ⟨(∑ j ∈ .range k, N.chi (ch (D + (e j + cube τ))) + 1) / c, div_pos (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => nonneg j) one_pos) pc, fun L => ?_⟩
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop L] with n l l'
  obtain ⟨A, A', Y, span, u, v, maps⟩ := (B n).thin q d (pw n · |>.le) (Nat.le_succ_of_le l)
  have := pΛ n
  refine ⟨_, l'.trans ((big n).le.trans (Nat.le_mul_of_pos_left _ b.succ_pos)), A, A', Y, span, u.trans ?_, v.trans ?_, maps⟩
  · grw [div_div, ← le_add_of_nonneg_right (zero_le_one (α := ℝ)), Finset.sum_div]
    refine Finset.sum_le_sum fun j m => (mul_le_mul_of_nonneg_right (div_le_div₀ zero_le_one ((hw n j).2.trans (pow_le_one₀ (by simp) (by norm_num)))
      (by dsimp; positivity) (size n j (by grind)).1) (nonneg j)).trans_eq (one_div_mul_eq_div ..)
  · exact (Finset.sum_le_sum fun j _ => (hw n j).2).trans ((geom_sum_Ico_le_of_lt_one (by simp) one_half_lt_one).trans (by rw [div_le_iff₀] <;> linarith))

end Grand.Lift
