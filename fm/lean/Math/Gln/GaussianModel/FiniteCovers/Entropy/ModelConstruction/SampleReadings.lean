import Gln.GaussianModel.FiniteCovers.Entropy.GaussianModel
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon
import Gln.GaussianModel.Foundations.Motives.Readings.Fano
import Gln.GaussianModel.Foundations.Motives.Readings.RegisterFlags
import Gln.GaussianModel.Foundations.Motives.Readings.Values.Entropy

noncomputable section
namespace FiniteCoverTheory.Entropy.Build
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

variable {L : Lin} [World L] {ℓ s m m' : ℕ} {α β : Type} {S T : Finset Reg}

def Free (y z : L.SubspaceFlag) : Prop := joint y z = y.law.prod z.law

theorem on_smul {U} {y : L.SubspaceFlag} (h : y.In (On U ·)) (c : ℝ) : (c • y).In (On U ·) := h.smul (isLat_class _) c

theorem free_of_on {U V} {y z : L.SubspaceFlag} (τ : Aut L) (d : Disjoint U V) (a : (τ • y).In (On U ·)) (b : (τ • z).In (On V ·)) (c : ℝ) :
    Free (c • y) (c • z) := by
  simpa only [← aut_smul, joint_aut, law_aut, Free] using (factors_on d).joint_eq (on_smul a c) (on_smul b c)

theorem law_sqrt_smul {y : L.SubspaceFlag} {v} (h : y.law = gaussianReal 0 v) {c : ℝ} (p : 0 ≤ c) : (√c • y).law = gaussianReal 0 (c * v).toNNReal := by
  rw [Flag.smul_eq _ (sqrt_nonneg c), law_comp, h, gaussianReal_map_const_mul, mul_zero]
  congr 1; ext; simp [p, mul_nonneg]

def samples (T : Finset Reg) (s : ℕ) (x : Reg × ℕ → Fin ℓ) : Fin s → T → Fin ℓ := fun i r => x (r, i)

def digits (T : Finset Reg) (s : ℕ) : Finset (Reg × ℕ) := T ×ˢ .range s

@[simp] theorem mem_digits {p} : p ∈ digits T s ↔ p.1 ∈ T ∧ p.2 < s := by simp [digits]

theorem samples_eq_iff {x y : Reg × ℕ → Fin ℓ} : samples T s x = samples T s y ↔ EqOn x y (digits T s) :=
  ⟨fun h p m => congrFun₂ h ⟨p.2, (mem_digits.1 m).2⟩ ⟨p.1, (mem_digits.1 m).1⟩, fun h => funext₂ fun i r => h (by simp)⟩

theorem dependsOn_samples (h : (Fin s → T → Fin ℓ) → α) : DependsOn (fun x => h (samples T s x)) (digits T s) :=
  fun _ _ e => congrArg h (samples_eq_iff.2 e)

def each (s : ℕ) (f : (T → Fin ℓ) → T → Fin ℓ) (x : Reg × ℕ → Fin ℓ) (p : Reg × ℕ) : Fin ℓ :=
  if h : p.1 ∈ T ∧ p.2 < s then f (fun r => x (r, p.2)) ⟨p.1, h.1⟩ else x p

theorem each_each (f g : (T → Fin ℓ) → T → Fin ℓ) (x) : each s f (each s g x) = each s (fun z => f (g z)) x :=
  funext fun p => by by_cases h : p.1 ∈ T ∧ p.2 < s <;> simp [each, h]

theorem each_id (x) : each s (fun z : T → Fin ℓ => z) x = x := funext fun p => by simp [each]

theorem samples_each (f : (T → Fin ℓ) → T → Fin ℓ) (x) : samples T s (each s f x) = fun i => f (samples T s x i) :=
  funext₂ fun i r => dite_eq_left ⟨r.2, i.2⟩

def lift (s : ℕ) : Equiv.Perm (T → Fin ℓ) →* Gate (Reg × ℕ) (Fin ℓ) :=
  .mk' (fun σ => ⟨⟨each s σ, each s σ.symm, fun _ => by simp [each_each, each_id], fun _ => by simp [each_each, each_id]⟩,
    digits T s, Finset.finite_toSet _, fun _ _ n => dite_eq_right (mt mem_digits.2 n), fun e =>
      samples_eq_iff.1 (by simp only [Equiv.coe_fn_mk, samples_each, samples_eq_iff.2 e])⟩)
    fun _ _ => Subtype.ext (Equiv.ext fun x => (each_each ..).symm)

theorem gateOn_preimage_lift {σ : Equiv.Perm (T → Fin ℓ)} (h : GateOn {r : T | r.1 ∈ S} σ) : GateOn (Prod.fst ⁻¹' S) (lift s σ).1 := by
  refine ⟨fun x p n => show dite .. = _ from ?_, fun {x y} e p m => show dite .. = dite .. from ?_⟩ <;> split
  exacts [h.writes _ _ n, rfl, h.reads (fun r m => e m) m, e m]

variable [two : Fact (1 < ℓ)]

theorem logb_base_pos : 0 < logb 2 ℓ := logb_pos one_lt_two (mod_cast two.out)

theorem reads_samples : Reads (samples (ℓ := ℓ) T s) (digits T s).card := .of_digits fun _ _ => samples_eq_iff

theorem integral_samples (f : (Fin s → T → Fin ℓ) → ℝ) : ∫ x, f (samples T s x) ∂unif = 𝔼 z, f z := by
  have c : Nat.card (Fin s → T → Fin ℓ) = Fintype.card (Fin ℓ) ^ (digits T s).card := by simp [digits, pow_mul]
  rw [reads_samples.finitary.integral_eq (s := .univ) (by simp), Fintype.expect_eq_sum_div_card, Finset.sum_div, ← Nat.card_eq_fintype_card, c]
  exact Finset.sum_congr rfl fun z _ => by simp [reads_samples.law c, div_eq_inv_mul]

theorem unif_samples (E : (Fin s → T → Fin ℓ) → Prop) : unif.real {x | E (samples T s x)} = pr E := by
  rw [pr, ← integral_samples, ← integral_indicator_one (reads_samples.finitary.map E).measurableSet]; rfl

abbrev Level (h : (Fin s → T → Fin ℓ) → α) (m : ℕ) : Prop := Reads (fun x => h (samples T s x)) m

variable {h : (Fin s → T → Fin ℓ) → α} {h' : (Fin s → T → Fin ℓ) → β}

theorem level_of_uniform [Fintype α] (u : Uniform h) (c : Fintype.card α = ℓ ^ m) : Level h m :=
  ⟨reads_samples.finitary.map h, fun x => by rw [unif_samples (h · = _), uniform_iff.1 u, c]; simp⟩

theorem ent_level (r : Level h m) : ent h = m * logb 2 ℓ := by
  have e x : pr (h · = h (samples T s x)) = (ℓ : ℝ)⁻¹ ^ m := by rw [← unif_samples]; simpa using r.fibre x
  rw [ent, ← integral_samples]; simp [e, logb_pow]

theorem condEntropy_samples (h : (Fin s → T → Fin ℓ) → α) (h' : (Fin s → T → Fin ℓ) → β) :
    logb 2 ℓ * condEntropy (fun x => h (samples T s x)) (fun x => h' (samples T s x)) = given h h' := by
  rw [given, ent, ent, ← Finset.expect_sub_distrib, ← integral_samples, condEntropy, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have a := (reads_samples.finitary.map h').unif_pos x
  have b := (reads_samples.finitary.map fun z => (h z, h' z)).unif_pos x
  have l : 0 < log ℓ := log_pos (mod_cast two.out)
  simp only [← unif_samples, Prod.mk.injEq, Fintype.card_fin] at b ⊢
  simp only [logb, log_div a.ne' b.ne']; field_simp; ring

variable (R : SitedCharts L ℓ (Reg × ℕ))

def plus (h : (Fin s → T → Fin ℓ) → α) : L.SubspaceFlag := √(logb 2 ℓ / s) • R.flag fun x => h (samples T s x)

def minus (T : Finset Reg) (s : ℕ) : L.SubspaceFlag := √(logb 2 ℓ / s) • R.q (-ones (digits T s))

theorem unit_nonneg : 0 ≤ logb 2 ℓ / s := div_nonneg logb_base_pos.le s.cast_nonneg

theorem d2_plus (r : Level h m) (r' : Level h' m') : d2 (plus R h) (plus R h') ≤ √(given h h' / s) + √(given h' h / s) := by
  rw [plus, plus, d2_smul _ _ (sqrt_nonneg _)]
  grw [Readings.HasEntropy.out R r r']
  rw [mul_add, ← sqrt_mul unit_nonneg, ← sqrt_mul unit_nonneg]
  simp only [div_mul_eq_mul_div, condEntropy_samples, le_refl]

theorem law_plus (r : Level h m) : (plus R h).law = gaussianReal 0 (ent h / s).toNNReal := by
  rw [plus, law_sqrt_smul (R.law_flag r) unit_nonneg, ent_level r]; congr 2; push_cast; ring

theorem neutral_plus (r : Level h m) : (plus R h).In (Neutral ·) := (R.neutral_flag r).smul (isLat_class _) _

omit two in
theorem neutral_minus : (minus R T s).In (Neutral ·) := (R.neutral_q _).smul (isLat_class _) _

theorem on_plus (r : Level h m) {D} (d : DependsOn (fun x => h (samples T s x)) D) : (plus R h).In (On (R.site '' D) ·) :=
  on_smul (R.on_of (R.of_flag r d)) _

theorem gate_smul_plus (r : Level h m) (σ : Equiv.Perm (T → Fin ℓ)) :
    Level (fun z => h fun i => σ.symm (z i)) m ∧ R.gate (lift s σ) • plus R h = plus R fun z => h fun i => σ.symm (z i) := by
  have e x : samples T s ((lift s σ)⁻¹.1 x) = fun i => σ.symm (samples T s x i) := samples_each ..
  exact ⟨by simpa only [e] using r.gate (lift s σ)⁻¹, by rw [plus, aut_smul, R.gate_smul_flag_of_reads r]; simp only [e, plus]⟩

omit two in
theorem gate_smul_neg_ones {D : Finset (Reg × ℕ)} {γ : Gate _ _} (g : GateOn D γ.1) : R.gate γ • R.q (-ones D) = R.q (-ones D) :=
  R.gate_smul_q_of_const_on g fun i a j b => by simp [ones_of_mem a, ones_of_mem b]

omit two in
theorem gate_smul_minus (σ : Equiv.Perm (T → Fin ℓ)) : R.gate (lift s σ) • minus R T s = minus R T s := by
  rw [minus, aut_smul, gate_smul_neg_ones]
  exact ⟨fun _ _ n => dite_eq_right (mt mem_digits.2 n), fun {x y} e => samples_eq_iff.1 <|
    show samples T s (each s σ x) = samples T s (each s σ y) by simp only [samples_each, samples_eq_iff.2 e]⟩

theorem exists_forget {k : (Reg × ℕ → Fin ℓ) → α} (r : Reads k m) {D : Finset (Reg × ℕ)} (d : DependsOn k D) :
    ∃ (γ : Gate _ _) (A : Finset _), GateOn D γ.1 ∧ A ⊆ D ∧ A.card = m ∧ (∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) A) ∧
      R.flag k + R.q (-ones D) = R.gate γ⁻¹ • R.q (-ones (D \ A)) := by
  obtain ⟨γ, A, g, l, c, e⟩ := r.exists_chart d
  refine ⟨γ, A, g, l, c, e, ?_⟩
  rw [R.flag_eq e, ← gate_smul_neg_ones R (γ := γ⁻¹) g.inv, ← aut_add, ← R.q_add]
  congr 2; nth_rw 1 [← Finset.union_sdiff_of_subset l]
  rw [ones_union Finset.disjoint_sdiff]; abel

omit two in
theorem plus_add_minus (h : (Fin s → T → Fin ℓ) → α) :
    plus R h + minus R T s = √(logb 2 ℓ / s) • ((R.flag fun x => h (samples T s x)) + R.q (-ones (digits T s))) := (Flag.smul_add _ _ (sqrt_nonneg _)).symm

theorem law_minus (r : Level h m) : (plus R h + minus R T s).law = gaussianReal 0 (given id h / s).toNNReal := by
  obtain ⟨γ, A, -, l, rfl, -, e⟩ := exists_forget R r (dependsOn_samples h)
  rw [plus_add_minus, e, law_sqrt_smul ((law_aut ..).trans (R.law_q _)) unit_nonneg, given_id, ← ent_id, ent_level r,
    ent_level (h := id) reads_samples, Finsupp.sum_neg_index (by simp)]
  congr 2; simp [Finset.card_sdiff_of_subset l, Finset.card_le_card l]; ring

theorem free_minus (r : Level h m) (r' : Level h' m') (f : h.FactorsThrough h') : Free (plus R h) (plus R h' + minus R T s) := by
  obtain ⟨γ, A, -, -, -, k, e⟩ := exists_forget R r' (dependsOn_samples h')
  rw [plus_add_minus, e]
  refine free_of_on (R.gate γ) ((disjoint_image_iff R.site.injective).2 (Finset.disjoint_coe.2 (Finset.disjoint_sdiff (s := A) (t := digits T s)))) ?_ ?_ _
  · rw [R.gate_smul_flag_of_reads r]
    exact R.on_of (R.of_flag (r.gate γ⁻¹) fun x y e => f ((k _ _).2 (by simpa [EqOn] using e)))
  · rw [map_inv, smul_inv_smul]; exact R.on_of (R.of_neg_ones _)

theorem exists_both {k : (Reg × ℕ → Fin ℓ) → α} {k' : (Reg × ℕ → Fin ℓ) → β} (r : Reads k m) (r' : Reads k' m')
    (both : Reads (fun x => (k x, k' x)) (m + m')) {D : Finset (Reg × ℕ)} (d : DependsOn k D) (d' : DependsOn k' D) :
    ∃ (γ : Gate _ _) (A B : Finset _), GateOn D γ.1 ∧ Disjoint A B ∧ R.flag k = R.gate γ⁻¹ • R.q (ones A) ∧ R.flag k' = R.gate γ⁻¹ • R.q (ones B) := by
  have le := both.le_card (dependsOn_pair d d')
  obtain ⟨A, a, rfl⟩ := D.exists_subset_card_eq (n := m) (by omega)
  obtain ⟨B, b, rfl⟩ := (D \ A).exists_subset_card_eq (n := m') (by rw [Finset.card_sdiff_of_subset a]; omega)
  obtain ⟨b, apart⟩ := Finset.subset_sdiff.1 b
  obtain ⟨δ, e⟩ := r.exists_chart₂ r' both apart.symm
  obtain ⟨γ, g, same⟩ := exists_gateOn_of_exists_gate (T := D) (γ := δ) (f := fun x => (A.restrict x, B.restrict x))
    (dependsOn_pair ((dependsOn_digits A).mono a) ((dependsOn_digits B).mono b))
    (fun x y h => Prod.ext (restrict_eq_iff_eqOn.2 ((e x y).1.1 (d h))) (restrict_eq_iff_eqOn.2 ((e x y).2.1 (d' h)))) (g := fun x => (A.restrict (δ.1 x), B.restrict (δ.1 x))) fun _ => rfl
  simp only [Prod.ext_iff] at same
  exact ⟨γ, A, B, g, apart.symm, R.flag_eq fun x y => by simp only [e, ← restrict_eq_iff_eqOn, same],
    R.flag_eq fun x y => by simp only [e, ← restrict_eq_iff_eqOn, same]⟩

theorem free_plus (r : Level h m) (r' : Level h' m') (both : Level (fun z => (h z, h' z)) (m + m')) :
    Free (plus R h) (plus R h') ∧ plus R h + (plus R h' + minus R T s) = plus R h + plus R h' + minus R T s ∧
      plus R h + plus R h' = plus R fun z => (h z, h' z) := by
  obtain ⟨γ, A, B, g, d, a, b⟩ := exists_both R r r' both (dependsOn_samples h) (dependsOn_samples h')
  refine ⟨free_of_on (R.gate γ) ((disjoint_image_iff R.site.injective).2 (Finset.disjoint_coe.2 d)) ?_ ?_ _, ?_, ?_⟩
  · rw [a, map_inv, smul_inv_smul]; exact R.on_of (R.of_ones _)
  · rw [b, map_inv, smul_inv_smul]; exact R.on_of (R.of_ones _)
  · rw [plus, plus, minus, a, b, ← gate_smul_neg_ones R (γ := γ⁻¹) g.inv]
    simp only [← Flag.smul_add _ _ (sqrt_nonneg _), ← aut_add, ← R.q_add, add_assoc]
  · rw [plus, plus, ← Flag.smul_add _ _ (sqrt_nonneg _), ← (R.flag_indep r r' both).1]; rfl

theorem on_forget {k : (Reg × ℕ → Fin ℓ) → α} {k' : (Reg × ℕ → Fin ℓ) → β} (r : Reads k m) {D D' : Finset (Reg × ℕ)} (d : DependsOn k D)
    (sub : D ⊆ D') (same : ∀ x y, k' x = k' y ↔ k x = k y ∧ EqOn x y ↑(D' \ D)) :
    (∃ m', Reads k' m') ∧ (R.flag k' + R.q (-ones D')).In (On (R.site '' D) ·) := by
  obtain ⟨γ, A, g, l, -, e⟩ := r.exists_chart d
  have e' x y : k' x = k' y ↔ EqOn (γ.1 x) (γ.1 y) ↑(A ∪ D' \ D) := by
    rw [same, e, Finset.coe_union, eqOn_union]
    exact and_congr_right' (forall₂_congr fun i m => by rw [g.writes x i (Finset.mem_sdiff.1 m).2, g.writes y i (Finset.mem_sdiff.1 m).2])
  refine ⟨⟨_, .of_iff_gate_eqOn e'⟩, ?_⟩
  rw [R.flag_eq e', ← gate_smul_neg_ones R (γ := γ⁻¹) (g.inv.mono (Finset.coe_subset.2 sub)), ← aut_add, ← R.q_add]
  refine (R.on_of (R.of_q fun i (n : i ∉ D) => ?_)).aut (R.on_gate g.inv)
  by_cases m : i ∈ D' <;> simp [ones_apply, m, n, mt (@l i) n]

end FiniteCoverTheory.Entropy.Build
