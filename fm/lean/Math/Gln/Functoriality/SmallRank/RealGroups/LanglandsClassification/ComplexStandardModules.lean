import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
section
open Matrix MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.G
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL.Loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem ch1 : Ch (1 : G 𝕜 n → ℂ) := ⟨smoothG_const 1, by simp, by simp⟩
theorem onto {P M : Submodule ℂ (G 𝕜 n → ℂ)} {T} (hP : IsGK P) (hM : IsIrreducibleAdmissibleLieKModule M) (h : IsGKModuleMap (MonoidHom.id _) P M T)
    (h0 : ∃ f ∈ P, T f ≠ 0) : ∀ m ∈ M, ∃ f ∈ P, T f = m := by
  obtain ⟨f, hf, f0⟩ := h0
  have := (hM.2.2.1 (P.map T) (by rintro _ ⟨y, hy, rfl⟩; exact (h y hy).1) (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(hM.1 _ (h y hy).1).1, (hM.1 _ (h y hy).1).2.1, fun k hk => ⟨_, (hP y hy).2.2.1 k hk, (h y hy).2.1 k hk⟩,
      fun X => ⟨_, (hP y hy).2.2.2 X, funext fun g => (lD_eq_of_hasDerivAt ((h y hy).2.2 X g)).symm⟩⟩)).resolve_left
    fun e => f0 ((Submodule.mem_bot ℂ).1 (e.le ⟨f, hf, rfl⟩))
  exact fun m hm => this.ge hm
theorem finiteUnder_mul_of_finiteUnder {H : Type} [Group H] {S : Set H} {f g : H → ℂ} (a : IsRightTranslationFinite S f) (b : IsRightTranslationFinite S g) : IsRightTranslationFinite S (f * g) := by
  unfold IsRightTranslationFinite at a b
  have : FiniteDimensional ℂ _ := Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 a).mul (Module.Finite.iff_fg.1 b))
  exact BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem _ fun k hk => Submodule.mul_mem_mul (rightTranslate_mem_span_translates f hk) (rightTranslate_mem_span_translates g hk)
theorem continuous_of_smoothG {f : G 𝕜 n → ℂ} (h : SmoothG f) : Continuous f := smoothG_continuous_comp h (γ := id) fun a b => by fun_prop
theorem exists_norm_le_mul_sphericalVector {χ : Fin n → 𝕜 → ℂ} {ν : Fin n → ℝ} (h : ∀ a x, x ≠ 0 → ‖χ a x‖ = ‖x‖ ^ (dk 𝕜 * ν a))
    {f : G 𝕜 n → ℂ} (e : Eqv χ f) (c : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * ph ν x := by
  obtain ⟨C, hC⟩ := (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 1 (one_mem _)), fun x => ?_⟩
  obtain ⟨k, hk, hb, ex⟩ := (iwasawa_decomposition₂ x).choose_spec
  have : ‖cB χ (iwasawa_decomposition₂ x).choose‖ = ph ν x := by
    rw [cB, norm_prod, ph]
    refine Finset.prod_congr rfl fun a _ => ?_
    have p := norm_pos_iff.2 (tri_ne hb a)
    rw [norm_mul, h _ _ (tri_ne hb a), Complex.norm_cpow_eq_rpow_re_of_pos p, dI, ← Real.rpow_add p]
    simp [mul_add]
  rw [← this, mul_comm]
  conv_lhs => rw [ex, e _ _ hb, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC k hk) (norm_nonneg _)
theorem norm_complexCharacter (k u) {x : ℂ} (h : x ≠ 0) : ‖chC k u x‖ = ‖x‖ ^ (2 * u.re) := by
  rw [chC, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 h), norm_zpow, norm_div]
  simp [h]
theorem qcC (k u) : IsQuasiCharacter₂ (chC k u) :=
  ⟨(complexCharHom k u).map_one, fun x y _ _ => (complexCharHom k u).map_mul x y, contDiffOn_complexCharHom k u, fun x h => by
    rw [norm_complexCharacter _ _ (by rintro rfl; simp at h), h, Real.one_rpow]⟩
theorem coef_congr {χ χ' : Fin n → 𝕜 → ℂ} (e : ∀ a x, x ≠ 0 → χ a x = χ' a x) {F} (h : Coef χ F) : Coef χ' F := by
  obtain ⟨Y, _, _, _, _, _, μ, κ, w, a, b, c, d, q, r⟩ := h
  refine ⟨Y, _, ‹_›, ‹_›, _, ‹_›, μ, κ, w, a, b, c, d, fun y b g hb => ?_, r⟩
  rw [q y b g hb]; congr 1
  exact Finset.prod_congr rfl fun a _ => by rw [e a _ (tri_ne hb a)]
end LocalHarmonicAnalysis.Lr.G
namespace LocalHarmonicAnalysis.Lr
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL.Loc G
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem admissible_principalSeries_complex (k : Fin n → ℤ) (u : Fin n → ℂ) (h : Antitone fun i => (u i).re) :
    Adm (fun i => chC (k i) (u i)) (fun i => (u i).re) (PrincipalSeriesSubmodule₂ fun i => chC (k i) (u i)) ⊥ := by
  have sc : CompactSpace (⊥ : Subgroup (G ℂ n)) := Finite.compactSpace
  have d2 : dk ℂ = 2 := Complex.finrank_real_complex
  refine ⟨fun _ => qcC _ _, le_rfl, span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin, h, bot_le, sc,
    fun j _ s hs => Subgroup.mem_bot.1 hs ▸ (MaximalParabolicSubgroup ℂ n j).one_mem, fun j _ ψ hψ _ f hf =>
      ⟨smoothG_mul hψ.1 hf.1, finiteUnder_mul_of_finiteUnder hψ.2.1 hf.2.1, fun b g hb => ?_⟩, fun j _ t ht => ?_, fun f hf f₀ _ v c e _ => ?_⟩
  · rw [Pi.mul_apply, Pi.mul_apply, hψ.2.2 b g hb, hf.2.2 b g hb, Finset.prod_eq_one fun a _ => ?_]
    · ring
    · rw [← Complex.cpow_add _ _ (by simpa using tri_ne hb a)]; simp
  · rw [norm_prod, Finset.mul_sum, Real.rpow_sum_of_pos ht]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [norm_complexCharacter _ _ (by simpa using ht.ne')]; simp [d2, abs_of_pos ht]
  · obtain ⟨C, c0, hC⟩ := exists_norm_le_mul_sphericalVector (ν := fun i => (u i).re) (fun a x hx => by rw [norm_complexCharacter _ _ hx, d2]; simp) hf.2.2 (continuous_of_smoothG hf.1)
    obtain ⟨C', c0', hC'⟩ := exists_norm_le_mul_sphericalVector (ν := -fun i => (u i).re) (fun a x hx => by
      rw [norm_inv, norm_complexCharacter _ _ hx, d2, ← Real.rpow_neg (norm_nonneg _)]; simp) e c
    have := isProbabilityMeasure_hm (⊥ : Subgroup (G ℂ n))
    refine ⟨C * C', fun x y => ?_⟩
    have o : ∀ s : (⊥ : Subgroup (G ℂ n)), s.1 = 1 := fun s => Subgroup.mem_bot.1 s.2
    simp only [o, one_mul, integral_const, probReal_univ, one_smul, norm_mul]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (hC x) (hC' y) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
theorem link (hC : PrincipalSeriesMatrixCoefficient 𝕜) {σ : URep (G 𝕜 n)} {a : σ.E} (ha : a ≠ 0) {χ χ' ν ν' P P' S S'} (A : Adm χ ν P S)
    (A' : Adm χ' ν' P' S') (h : Maps (MonoidHom.id _) P (MatrixCoefficientModule σ a)) (h' : Maps (MonoidHom.id _) P' (MatrixCoefficientModule σ a)) :
    Link P P' := by
  obtain ⟨T, t, t0⟩ := h
  obtain ⟨T', t', t0'⟩ := h'
  have o := onto A.gk (irrGK_range_coefficient σ ch1 ha) t t0
  have o' := onto A'.gk (irrGK_range_coefficient σ ch1 ha) t' t0'
  obtain ⟨f, hf, f0⟩ := t0
  obtain ⟨u, hu⟩ := (t f hf).1
  have u0 : u.1 ≠ 0 := fun e => f0 (by rw [← hu, show u = 0 from Subtype.ext e, map_zero])
  obtain ⟨p, hp, e⟩ := hC n σ a χ P T ha A.qc A.le A.gk t u
  obtain ⟨p', hp', e'⟩ := hC n σ a χ' P' T' ha A'.qc A'.le A'.gk t' u
  have z : ∀ q y : G 𝕜 n → ℂ, (∀ g, ⟪u.1, σ.ρ g u.1⟫_ℂ = pr q y g) → q ≠ 0 := by
    rintro _ y h rfl
    have := h 1
    rw [show σ.ρ 1 u.1 = u.1 from (ur σ).one _] at this
    exact u0 (by simpa [pr] using this)
  obtain ⟨f', hf', q⟩ := o' _ ⟨u, rfl⟩
  refine ⟨p, hp, p', hp', z _ _ (e f hf u hu.symm), z _ _ (e' f' hf' u q), fun y hy => ?_, fun y' hy' => ?_⟩
  · obtain ⟨w, hw⟩ := (t y hy).1
    obtain ⟨y', hy', q⟩ := o' _ ⟨w, rfl⟩
    exact ⟨y', hy', funext fun g => (e y hy w hw.symm g).symm.trans (e' y' hy' w q g)⟩
  · obtain ⟨w, hw⟩ := (t' y' hy').1
    obtain ⟨y, hy, q⟩ := o _ ⟨w, rfl⟩
    exact ⟨y, hy, funext fun g => (e y hy w q g).symm.trans (e' y' hy' w hw.symm g)⟩
end LocalHarmonicAnalysis.Lr
end
end
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.G
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open SymmetricPowerDeduction (RI)
open scoped Classical
variable {n : ℕ} {ν : Fin n → ℝ}
theorem exists_break_of_antitone (h : Antitone ν) (p : ℝ → Prop) (hp : ∀ x y, x ≤ y → p x → p y) :
    ∃ j, Brk ν j ∧ ∀ a : Fin n, a.val < j ↔ p (ν a) := by
  have ex : ∃ j, ∀ a : Fin n, j ≤ a.val → ¬ p (ν a) := ⟨n, fun a h => absurd a.2 (not_lt.2 h)⟩
  have k : ∀ a : Fin n, a.val < Nat.find ex ↔ p (ν a) := fun a =>
    ⟨fun ha => by_contra fun c => Nat.find_min ex ha fun b hb q => c (hp _ _ (h hb) q),
      fun q => lt_of_not_ge fun c => Nat.find_spec ex a c q⟩
  exact ⟨_, ⟨Nat.find_le fun a h => absurd a.2 (not_lt.2 h), fun a b ha hb => lt_of_not_ge fun c =>
    Nat.find_spec ex b hb (hp _ _ c ((k a).1 ha))⟩, k⟩
theorem sum_cast {j : ℕ} (h : j ≤ n) (f : Fin n → ℕ) :
    ∑ a : Fin j, f (Fin.castLE h a) = ∑ a : Fin n, if a.val < j then f a else 0 := by
  rw [← sum_filter]
  exact sum_bij (fun a _ => Fin.castLE h a) (by simp) (fun a _ b _ e => Fin.castLE_injective h e)
    (fun b hb => ⟨⟨b, by simpa using hb⟩, mem_univ _, rfl⟩) fun _ _ => rfl
theorem lev (h : Antitone ν) {f f' : Fin n → ℕ}
    (e : ∀ j (b : Brk ν j), ∑ a : Fin j, f (Fin.castLE b.1 a) = ∑ a : Fin j, f' (Fin.castLE b.1 a)) (x : ℝ) :
    ∑ a, (if ν a = x then f a else 0) = ∑ a, if ν a = x then f' a else 0 := by
  obtain ⟨i, bi, hi⟩ := exists_break_of_antitone h (x < ·) fun _ _ a b => b.trans_le a
  obtain ⟨j, bj, hj⟩ := exists_break_of_antitone h (x ≤ ·) fun _ _ a b => b.trans a
  have k : ∀ f : Fin n → ℕ, ∑ a : Fin j, f (Fin.castLE bj.1 a) = ∑ a : Fin i, f (Fin.castLE bi.1 a) +
      ∑ a, if ν a = x then f a else 0 := fun f => by
    rw [sum_cast, sum_cast, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [hi, hj]
    rcases lt_trichotomy x (ν a) with c | c | c
    · simp [c, c.le, c.ne']
    · simp [c]
    · simp [c.ne, c.not_ge, c.not_gt]
  have := e j bj
  rw [k, k, e i bi] at this
  exact add_left_cancel this
theorem cnt_sum {α β : Type} [Fintype α] [DecidableEq β] (u : α → β) (z : β) :
    Multiset.count z (univ.val.map u) = ∑ a, if u a = z then 1 else 0 := by
  rw [Multiset.count_map, ← card_filter, ← card_val, filter_val]; simp only [eq_comm]
theorem ext2 {α : Type} [DecidableEq α] (R : α → Prop) {φ φ' : Multiset α} (h1 : ∀ y, R y → φ.count y = φ'.count y)
    (h2 : ∀ y, ¬ R y → ∃ g : α → ℕ, (∀ z, ¬ R z → g z = if z = y then 1 else 0) ∧ (φ.map g).sum = (φ'.map g).sum) :
    φ = φ' := by
  have e : φ.filter R = φ'.filter R := Multiset.ext.2 fun y => by
    simp only [Multiset.count_filter]; split_ifs with c; exacts [h1 y c, rfl]
  refine Multiset.ext.2 fun y => ?_
  by_cases c : R y
  · exact h1 y c
  obtain ⟨g, g1, g2⟩ := h2 y c
  have k : ∀ φ : Multiset α, (φ.map g).sum = ((φ.filter R).map g).sum + φ.count y := fun φ => by
    induction φ using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      by_cases d : R a
      · simp [d, ih, Multiset.count_cons_of_ne (show y ≠ a by rintro rfl; exact c d), add_assoc]
      · simp only [Multiset.map_cons, Multiset.sum_cons, ih, g1 a d, Multiset.filter_cons_of_neg _ d,
          Multiset.count_cons, eq_comm (a := y)]; ring
  rw [k φ, k φ', e] at g2
  exact add_left_cancel g2
def InducingCharacterData (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ) (a : Fin n) : ℕ × ℂ :=
  match φ (β.blk a) with
  | (.inl c, x) => (c.1.toNat, x + c.2 * Complex.I)
  | (.inr c, x) => if ∃ b, a < b ∧ β.blk b = β.blk a then
      ((c.1 : ℕ) + 1 + ε (β.blk a), x + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2)
    else (ε (β.blk a), x + c.2 * Complex.I - ((c.1 : ℕ) : ℂ) / 2)
theorem realInducingCharacter_eq_realCharacter (β : SymplecticTransfer.Blocks n) (φ ε a) : realInducingCharacter β φ ε a = chR (InducingCharacterData β φ ε a).1 (InducingCharacterData β φ ε a).2 := by
  simp only [realInducingCharacter, InducingCharacterData]
  rcases φ (β.blk a) with ⟨c | c, x⟩
  · rfl
  · dsimp only; split_ifs <;> rfl
def GG (F : ℝ → ℕ × ℂ → ℕ) : RI × ℝ → ℕ → ℕ
  | (.inl c, x), _ => F x (c.1.toNat, x + c.2 * Complex.I)
  | (.inr c, x), ε => F x ((c.1 : ℕ) + 1 + ε, x + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2) +
      F x (ε, x + c.2 * Complex.I - ((c.1 : ℕ) : ℂ) / 2)
theorem sum_inducingCharacterData_eq_sum_blocks {β : SymplecticTransfer.Blocks n} {a : Fin β.r → RI × ℝ} (ε) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (F) :
    ∑ i, F (a (β.blk i)).2 (InducingCharacterData β a ε i) = ∑ b, GG F (a b) (ε b) := by
  rw [← Fintype.sum_fiberwise β.blk]
  refine sum_congr rfl fun i _ => ?_
  have := a0 i
  rcases e : a i with ⟨c | c, y⟩ <;> rw [e] at this
  · rw [sum_congr rfl (g := fun _ => GG F (.inl c, y) (ε i)) fun x _ => by simp only [InducingCharacterData, x.2, e, GG],
      sum_const, card_univ, this]; simp [RI.dim]
  · obtain ⟨x, y, h1, h2⟩ := two this
    rw [Fintype.sum_eq_add x y (fun z => h1.ne (congrArg _ z)) fun z hz => absurd (h2 z) (not_or.2 hz)]
    have hx : ∃ b, x.1 < b ∧ β.blk b = i := ⟨y, h1, y.2⟩
    have hy : ¬ ∃ b, y.1 < b ∧ β.blk b = i := by
      rintro ⟨b, b1, b2⟩
      rcases h2 ⟨b, b2⟩ with rfl | rfl
      exacts [lt_asymm h1 b1, lt_irrefl _ b1]
    simp only [InducingCharacterData, x.2, y.2, e, hx, hy, if_true, if_false, GG]
theorem GG1 (k : ℕ+) (t x : ℝ) (a ε) : GG (fun y p => if y = x then
    if -p.2 = -(x + t * Complex.I + ((k : ℕ) : ℂ) / 2) then 1 else 0 else 0) a ε = if a = (.inr (k, t), x) then 1 else 0 := by
  have kp : (0 : ℝ) < (k : ℕ) := by exact_mod_cast k.2
  rcases a with ⟨⟨e, s⟩ | ⟨l, s⟩, y⟩ <;> by_cases c : y = x <;> simp only [GG, c, if_true, if_false, neg_inj]
  · rw [if_neg (fun h => by have := congrArg Complex.re h; simp at this), if_neg (by simp)]
  · simp
  · have lp : (0 : ℝ) < (l : ℕ) := by exact_mod_cast l.2
    rw [if_neg (c := _ - _ = _) (fun h => by have := congrArg Complex.re h; simp at this; linarith), add_zero]
    refine if_congr ⟨fun h => ?_, fun h => by simp_all⟩ rfl rfl
    have a := congrArg Complex.re h
    have b := congrArg Complex.im h
    simp at a b; simp [a, b]
  · simp [c]
def g2 (e : Bool) (t x : ℝ) : RI × ℝ → ℕ
  | (.inl c, y) => if (.inl c, y) = ((.inl (e, t), x) : RI × ℝ) then 1 else 0
  | (.inr c, y) => if y = x ∧ c.2 = t ∧ Even (c.1 : ℕ) then 1 else 0
theorem par_iff (s t x : ℝ) (u : ℂ) (A B : ℕ) (r : ℝ) (h : u = x + s * Complex.I - r) :
    (∃ m : ℤ, -u + A = -(x + t * Complex.I) + B + 2 * m) ↔ s = t ∧ ∃ m : ℤ, r + A = B + 2 * m := by
  subst h
  refine ⟨fun ⟨m, h⟩ => ?_, fun ⟨b, m, a⟩ => ⟨m, ?_⟩⟩
  · have a := congrArg Complex.re h
    have b := congrArg Complex.im h
    simp at a b
    exact ⟨b, m, by linarith⟩
  · have : (r : ℂ) + A = B + 2 * m := by exact_mod_cast a
    rw [b]; linear_combination this
theorem GG2 (e : Bool) (t x : ℝ) (a ε) : GG (fun y p => if y = x then
    if ∃ m : ℤ, -p.2 + p.1 = (-(x + t * Complex.I) + e.toNat) + 2 * m then 1 else 0 else 0) a ε = g2 e t x a := by
  rcases a with ⟨⟨d, s⟩ | ⟨l, s⟩, y⟩ <;> by_cases c : y = x <;> simp only [GG, g2, c, if_true, if_false]
  · refine if_congr ((par_iff s t x _ _ _ 0 (by simp)).trans ?_) rfl rfl
    simp only [zero_add, Prod.mk.injEq, Sum.inl.injEq, and_true]
    rw [and_comm]
    refine and_congr_left fun _ => ⟨fun ⟨m, h⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
    have : (d.toNat : ℤ) = e.toNat + 2 * m := by exact_mod_cast h
    cases d <;> cases e <;> simp at this ⊢ <;> omega
  · simp [c]
  · rw [par_iff s t x _ _ _ (-((l : ℕ) / 2)) (by simp), par_iff s t x _ _ _ ((l : ℕ) / 2) (by simp)]
    have k : ∀ (A : ℕ) (z : ℤ) (r : ℝ), r = z / 2 → ((∃ m : ℤ, r + A = e.toNat + 2 * m) ↔
        (z + 2 * A) % 4 = 2 * e.toNat % 4) := fun A z r hr => by
      subst hr
      refine ⟨fun ⟨m, h⟩ => ?_, fun h => ⟨(z + 2 * A - 2 * e.toNat) / 4, ?_⟩⟩
      · have : z + 2 * A = 2 * e.toNat + 4 * m := by
          have : (z : ℝ) + 2 * A = 2 * e.toNat + 4 * m := by linarith
          exact_mod_cast this
        omega
      · have : ((z + 2 * A : ℤ) : ℝ) = (2 * e.toNat + 4 * ((z + 2 * A - 2 * e.toNat) / 4) : ℤ) := by congr 1; omega
        push_cast at this; linarith
    rw [k _ (-(l : ℕ)) _ (by push_cast; ring), k _ (l : ℕ) _ (by simp)]
    simp only [Nat.even_iff]
    by_cases q : s = t
    · simp only [q, true_and]; push_cast; split_ifs <;> omega
    · simp [q]
  · simp
end LocalHarmonicAnalysis.Lr.G
end
end
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc G
open SymmetricPowerDeduction (RI)
open scoped Classical
theorem langlandsUnitaryComplex_of_casselman (h1 : CasselmanTheoremComplex) (h2 : ComplexExistenceStatement) (h3 : PrincipalSeriesMatrixCoefficient ℂ) (h4 : Lim ℂ) (h5 : ComplexCommonCoefficientExponents) : LanglandsUnitaryComplex := by
  intro n σ v hv
  obtain ⟨k, u, h⟩ := h1 n σ v hv
  refine existsUnique_of_exists_of_unique (h2 n _ k u h) ?_
  rintro _ _ ⟨a, a1, rfl, m⟩ ⟨a', a1', rfl, m'⟩
  rw [span_principalSeriesKFinite] at m m'
  have A := admissible_principalSeries_complex (fun i => (a i).1) _ a1
  have A' := admissible_principalSeries_complex (fun i => (a' i).1) _ a1'
  obtain ⟨e, L⟩ := h4 n _ _ _ _ _ _ _ _ A A' (link h3 hv A A' m m')
  have iv : ∀ k u (x : ℂ), x ≠ 0 → (chC k u x)⁻¹ = chC (-k) (-u) x := fun k u x hx =>
    inv_eq_of_mul_eq_one_right ((chC_mul _ _ _ _ hx).trans (by simp [chC]))
  refine Multiset.ext.2 fun y => ?_
  have := lev a1 (f := fun i => if -(a i).2 + (-(a i).1 : ℤ) / 2 = -y.2 + (-y.1 : ℤ) / 2 then 1 else 0)
    (f' := fun i => if -(a' i).2 + (-(a' i).1 : ℤ) / 2 = -y.2 + (-y.1 : ℤ) / 2 then 1 else 0) (fun j b => by
      obtain ⟨F, f0, c, c'⟩ := L j b
      have := h5 j _ _ _ _ F f0 (coef_congr (fun _ => iv _ _) c) (coef_congr (fun _ => iv _ _) c')
      rw [← cnt_sum, ← cnt_sum, this]) y.2.re
  have k : ∀ b : ℤ × ℂ, (if b.2.re = y.2.re then if -b.2 + (-b.1 : ℤ) / 2 = -y.2 + (-y.1 : ℤ) / 2 then 1 else 0 else 0) =
      if b = y then 1 else 0 := fun b => by
    rw [← ite_and]
    refine if_congr ⟨fun ⟨p, q⟩ => ?_, by rintro rfl; simp⟩ rfl rfl
    have a := congrArg Complex.re q
    have c := congrArg Complex.im q
    simp [p] at a c
    exact Prod.ext a (Complex.ext p c)
  rw [cnt_sum, cnt_sum]
  simp only [k] at this
  refine this.trans (sum_congr rfl fun i _ => ?_)
  rw [congrFun e i, k]
theorem langlandsUnitaryReal_of_casselman (h1 : CasselmanTheoremReal) (h2 : ExR) (h3 : PrincipalSeriesMatrixCoefficient ℝ) (h6 : RealInducedAdmissibility) (h4 : Lim ℝ) (h5 : RealCommonCoefficientExponents) : LanglandsUnitaryReal := by
  intro n σ v hv
  obtain ⟨k, u, h⟩ := h1 n σ v hv
  refine existsUnique_of_exists_of_unique (h2 n _ k u h) ?_
  rintro _ _ ⟨β, a, ε, a0, a1, rfl, m⟩ ⟨β', a', ε', a0', a1', rfl, m'⟩
  obtain ⟨S, A⟩ := h6 n β a ε a0 a1
  obtain ⟨S', A'⟩ := h6 n β' a' ε' a0' a1'
  obtain ⟨e, L⟩ := h4 n _ _ _ _ _ _ _ _ A A' (link h3 hv A A' m m')
  have iv : ∀ (β : SymplecticTransfer.Blocks n) a ε i (x : ℝ), x ≠ 0 → (realInducingCharacter β a ε i x)⁻¹ = chR (InducingCharacterData β a ε i).1 (-(InducingCharacterData β a ε i).2) x :=
    fun β a ε i x hx => inv_eq_of_mul_eq_one_right (by
      rw [realInducingCharacter_eq_realCharacter, chR_mul _ _ _ _ hx, realChar_congr_mod_two (e' := 0) (by omega) (add_neg_cancel _) hx]; simp [chR])
  have Z := fun j b => let ⟨F, f0, c, c'⟩ := L j b
    h5 j _ _ _ _ F f0 (coef_congr (fun _ => iv _ _ _ _) c) (coef_congr (fun _ => iv _ _ _ _) c')
  have key : ∀ (F : ℕ × ℂ → ℕ) (x : ℝ), (∀ j (b : Brk (fun i => (a (β.blk i)).2) j),
      ∑ i : Fin j, F (InducingCharacterData β a ε (Fin.castLE b.1 i)) = ∑ i : Fin j, F (InducingCharacterData β' a' ε' (Fin.castLE b.1 i))) →
      ∑ b, GG (fun y p => if y = x then F p else 0) (a b) (ε b) =
        ∑ b, GG (fun y p => if y = x then F p else 0) (a' b) (ε' b) := fun F x H => by
    rw [← sum_inducingCharacterData_eq_sum_blocks ε a0, ← sum_inducingCharacterData_eq_sum_blocks ε' a0']
    refine (lev A.anti (f := fun i => F (InducingCharacterData β a ε i)) (f' := fun i => F (InducingCharacterData β' a' ε' i)) H x).trans
      (sum_congr rfl fun i _ => ?_)
    rw [congrFun e i]
  refine ext2 (fun y => y.1.isRight) ?_ ?_
  · rintro ⟨_ | ⟨k, t⟩, x⟩ hy
    · simp at hy
    have := key (fun p => if -p.2 = -(x + t * Complex.I + ((k : ℕ) : ℂ) / 2) then 1 else 0) x fun j b => by
      rw [← cnt_sum, ← cnt_sum, (Z j b).1]
    simp only [GG1] at this
    rw [cnt_sum, cnt_sum]; exact this
  · rintro ⟨⟨d, t⟩ | _, x⟩ hy
    swap
    · simp at hy
    refine ⟨g2 d t x, ?_, ?_⟩
    · rintro ⟨c | c, y⟩ hz
      · exact if_congr Iff.rfl rfl rfl
      · simp at hz
    have := key (fun p => if ∃ m : ℤ, -p.2 + p.1 = (-(x + t * Complex.I) + d.toNat) + 2 * m then 1 else 0) x fun j b => by
      rw [← card_filter, ← card_filter]; exact (Z j b).2 _
    simp only [GG2] at this
    simp only [Multiset.map_map]; exact this
end LocalHarmonicAnalysis.Lr
end
end
section
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.I
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath G
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem maps_inv {P M : Submodule ℂ (G 𝕜 n → ℂ)} {T} (hP : IsGK P) (hM : IsIrreducibleAdmissibleLieKModule M) (t : IsGKModuleMap (MonoidHom.id _) P M T)
    (h0 : ∃ f ∈ P, T f ≠ 0) (k : ∀ x ∈ P, T x = 0 → x = 0) {V} (h : Maps (MonoidHom.id _) P V) :
    Maps (MonoidHom.id _) M V := by
  have s := onto hP hM t h0
  obtain ⟨U, u, f, hf, f0⟩ := h
  obtain ⟨g, hg⟩ := (T ∘ₗ P.subtype).exists_leftInverse_of_injective (
    (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext (k _ x.2 hx))
  have e (x) (hx : x ∈ P) : (U ∘ₗ P.subtype ∘ₗ g) (T x) = U x :=
    congrArg (fun y : P => U y.1) (LinearMap.congr_fun hg ⟨x, hx⟩)
  refine ⟨U ∘ₗ P.subtype ∘ₗ g, fun y hy => ?_, T f, (t f hf).1, by rwa [e f hf]⟩
  obtain ⟨x, hx, rfl⟩ := s y hy
  refine ⟨by rw [e x hx]; exact (u x hx).1, fun k hk => ?_, fun X g => ?_⟩
  · rw [e x hx, ← show T (rt k x) = rt k (T x) from (t x hx).2.1 k hk, e _ ((hP x hx).2.2.1 k hk)]
    exact (u x hx).2.1 k hk
  · rw [e x hx, ← show T (lD X x) = lieDerivativeAlong _ X (T x) from lieCompactModuleMap_lieDerivative t hx X, e _ ((hP x hx).2.2.2 X)]
    exact (u x hx).2.2 X g
theorem perm (hS : AdjacentCharacterExchangeComplex) {M : Submodule ℂ (G ℂ n → ℂ)} (w : Equiv.Perm (Fin n)) : ∀ a : Fin n → ℤ × ℂ,
    (∀ i, (a i).2.re = 0) → Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) M →
      Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ fun i => chC (a (w i)).1 (a (w i)).2) M := by
  rcases n with _ | n
  · rw [Subsingleton.elim w 1]; exact fun _ _ h => h
  have : w ∈ (⊤ : Submonoid _) := trivial
  rw [← Equiv.Perm.mclosure_swap_castSucc_succ] at this
  induction this using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun a z => hS _ M (fun i => (a i).1) (fun i => (a i).2) _ _ rfl ((z _).trans (z _).symm)
  | one => exact fun _ _ h => h
  | mul x y _ _ p q => exact fun a z h => q (a ∘ x) (fun _ => z _) (p a z h)
end LocalHarmonicAnalysis.Lr.I
namespace LocalHarmonicAnalysis.Lr
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath G I
theorem temperedParameterInjective_of_coefficients (hC : PrincipalSeriesMatrixCoefficient ℂ) (hI : UnitaryPrincipalSeriesIrreducible) (hS : AdjacentCharacterExchangeComplex) : TemperedParameterInjectiveComplex := by
  rintro n σ σ' v v' _ hv hv' z ⟨a, -, rfl, m⟩ ⟨a', -, e, m'⟩
  rw [span_principalSeriesKFinite] at m m'
  have z1 : ∀ i, (a i).2.re = 0 := fun i => z _ (by simp)
  have z2 : ∀ i, (a' i).2.re = 0 := fun i => z _ (by rw [e]; simp)
  let F : ∀ c, {i // a i = c} ≃ {i // a' i = c} := fun c => Fintype.equivOfCardEq (by
    have := congrArg (Multiset.count c) e
    rw [cnt_sum, cnt_sum, ← card_filter, ← card_filter] at this
    rw [Fintype.card_subtype, Fintype.card_subtype, this])
  have m' := perm hS (Equiv.ofFiberEquiv F) a' z2 m'
  simp only [Equiv.ofFiberEquiv_map] at m'
  obtain ⟨T, t, f, hf, f0⟩ := m
  have gk : IsGK (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) := span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin
  refine maps_inv gk (irrGK_range_coefficient σ ch1 hv) t ⟨f, hf, f0⟩ (fun x hx x0 => ?_) m'
  obtain ⟨u, hu⟩ := (t f hf).1
  have u0 : u.1 ≠ 0 := fun e => f0 (by rw [← hu, show u = 0 from Subtype.ext e, map_zero])
  obtain ⟨p, hp, q⟩ := hC n σ v _ _ T hv (fun _ => qcC _ _) le_rfl gk t u
  refine (hI n _ (fun _ => qcC _ _) (fun i y hy => by rw [norm_complexCharacter _ _ hy, z1]; simp) p x (continuous_of_smoothG hp.1) (continuous_of_smoothG hx.1)
    hp.2.2 hx.2.2 (funext fun g => (q x hx 0 (x0.trans (map_zero _).symm) g).symm.trans (by simp))).resolve_left ?_
  rintro rfl
  have := q f hf u hu.symm 1
  rw [show σ.ρ 1 u.1 = u.1 from (ur σ).one _] at this
  exact u0 (by simpa [pr] using this)
end LocalHarmonicAnalysis.Lr
end
end
