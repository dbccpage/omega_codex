import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.HaarMeasure.Scaling

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteNormalFormCosets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

variable {k : Type} [Field k] [NumberField k] (v : Pl k)

structure IsResidueSystem (c : kv v) (N : ℝ) (R : Finset (kv v)) : Prop where
  card : (R.card : ℝ) = N
  int : ∀ r ∈ R, ‖r‖ ≤ 1
  ex : ∀ x : kv v, ‖x‖ ≤ 1 → ∃ r ∈ R, ∃ t, ‖t‖ ≤ 1 ∧ x = r + c * t
  un : ∀ r ∈ R, ∀ r' ∈ R, ∀ t, ‖t‖ ≤ 1 → r' = r + c * t → r = r'

theorem i_add (hB : AdeleComponentProperties k) {x y : kv v} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  ((hB.nrm v x).2.2 y).2.trans (max_le hx hy)

theorem i_mul {x y : kv v} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

theorem i_sub (hB : AdeleComponentProperties k) {x y : kv v} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact i_add v hB hx (by rwa [norm_neg])

theorem i_sum (hB : AdeleComponentProperties k) {α : Type} (s : Finset α) (f : α → kv v) (h : ∀ a ∈ s, ‖f a‖ ≤ 1) : ‖∑ a ∈ s, f a‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact i_add v hB (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem isResidueSystem_one_singleton : IsResidueSystem v 1 1 {0} :=
  ⟨by simp, by simp, fun x hx => ⟨0, by simp, x, hx, by simp⟩, by simp⟩

theorem residueRepresentative_mul (hB : AdeleComponentProperties k) {c c' : kv v} {N N' : ℝ} {R R' : Finset (kv v)} (h : IsResidueSystem v c N R) (h' : IsResidueSystem v c' N' R')
    (hc : c ≠ 0) (hc1 : ‖c‖ ≤ 1) (hc' : ‖c'‖ ≤ 1) :
    IsResidueSystem v (c * c') (N * N') ((R ×ˢ R').image fun p => p.1 + c * p.2) := by
  have key : ∀ r ∈ R, ∀ s ∈ R', ∀ r' ∈ R, ∀ s' ∈ R', ∀ t, ‖t‖ ≤ 1 → r' + c * s' = r + c * s + c * c' * t →
      r = r' ∧ s = s' := by
    intro r hr s hs r' hr' s' hs' t ht e
    have e1 : r' = r + c * (s + c' * t - s') := by linear_combination e
    have i1 : ‖s + c' * t - s'‖ ≤ 1 := i_sub v hB (i_add v hB (h'.int s hs) (i_mul v hc' ht)) (h'.int s' hs')
    have e2 := h.un r hr r' hr' _ i1 e1
    subst e2
    refine ⟨rfl, h'.un s hs s' hs' t ht ?_⟩
    have : c * s' = c * (s + c' * t) := by linear_combination e
    exact mul_left_cancel₀ hc this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_product, Nat.cast_mul, h.card, h'.card]
    rintro ⟨r, s⟩ hp ⟨r', s'⟩ hp' e
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    obtain ⟨a, b⟩ := key r hp.1 s hp.2 r' hp'.1 s' hp'.2 0 (by simp) (by simpa using e.symm)
    rw [a, b]
  · intro x hx
    obtain ⟨⟨r, s⟩, hp, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_product] at hp
    exact i_add v hB (h.int r hp.1) (i_mul v hc1 (h'.int s hp.2))
  · intro x hx
    obtain ⟨r, hr, t, ht, rfl⟩ := h.ex x hx
    obtain ⟨s, hs, t', ht', rfl⟩ := h'.ex t ht
    exact ⟨r + c * s, Finset.mem_image.2 ⟨(r, s), Finset.mem_product.2 ⟨hr, hs⟩, rfl⟩, t', ht', by ring⟩
  · intro x hx x' hx' t ht e
    obtain ⟨⟨r, s⟩, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨⟨r', s'⟩, hp', rfl⟩ := Finset.mem_image.1 hx'
    rw [Finset.mem_product] at hp hp'
    obtain ⟨a, b⟩ := key r hp.1 s hp.2 r' hp'.1 s' hp'.2 t ht e
    simp only [a, b]

theorem norm_unif (hB : AdeleComponentProperties k) (ϖ : (kv v)ˣ) (hϖ : Unif v ϖ) : ‖ϖ.val‖ = (q v)⁻¹ := by
  have := ((hB.nrm v ϖ.val).2.1 1).1 hϖ
  rw [this, _root_.zpow_neg, zpow_one]

theorem exists_isResidueSystem_uniformizer (hB : AdeleComponentProperties k) (hq : 1 < q v) (ϖ : (kv v)ˣ) (hϖ : Unif v ϖ) : ∃ R, IsResidueSystem v ϖ.val (q v) R := by
  have : Fintype (SphericalMeasureScaling.LocalResidueField₃ v) := Fintype.ofFinite _
  have hn := norm_unif v hB ϖ hϖ
  have hinj : Function.Injective (SphericalMeasureScaling.rp : SphericalMeasureScaling.LocalResidueField₃ v → kv v) := fun a b h =>
    CompletedIntegersResidueField.rep_inj v (Subtype.val_injective h)
  have hcov := SphericalMeasureScaling.cover hB v hq
  have hdis := SphericalMeasureScaling.disj hB v hq
  refine ⟨Finset.univ.image SphericalMeasureScaling.rp, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card, CompletedIntegersResidueField.card_res]
  · intro r hr
    obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hr
    exact ((hB.nrm v _).1).2 (CompletedIntegersResidueField.rep v ξ).2
  · intro x hx
    have hx' : x ∈ {x : kv v | ‖x‖ ≤ 1} := hx
    rw [hcov, Set.mem_iUnion] at hx'
    obtain ⟨ξ, hξ⟩ := hx'
    have hξ' : ‖-SphericalMeasureScaling.rp ξ + x‖ ≤ (q v)⁻¹ := hξ
    refine ⟨SphericalMeasureScaling.rp ξ, Finset.mem_image_of_mem _ (Finset.mem_univ ξ), ϖ.val⁻¹ * (-SphericalMeasureScaling.rp ξ + x), ?_, ?_⟩
    · rw [norm_mul, norm_inv, hn, inv_inv]
      calc q v * ‖-SphericalMeasureScaling.rp ξ + x‖ ≤ q v * (q v)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (by linarith)
    · rw [mul_inv_cancel_left₀ ϖ.ne_zero]; ring
  · intro r hr r' hr' t ht e
    obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨ξ', -, rfl⟩ := Finset.mem_image.1 hr'
    by_contra hne
    have hne' : ξ ≠ ξ' := fun h => hne (by rw [h])
    refine (Set.disjoint_left.1 (hdis hne') : ∀ ⦃a⦄, _ → _) (a := SphericalMeasureScaling.rp ξ') ?_ ?_
    · change ‖-SphericalMeasureScaling.rp ξ + SphericalMeasureScaling.rp ξ'‖ ≤ (q v)⁻¹
      rw [e, neg_add_cancel_left, norm_mul, hn]
      exact mul_le_of_le_one_right (by positivity) ht
    · change ‖-SphericalMeasureScaling.rp ξ' + SphericalMeasureScaling.rp ξ'‖ ≤ (q v)⁻¹
      rw [neg_add_cancel, norm_zero]; positivity

theorem exists_isResidueSystem_uniformizer_pow (hB : AdeleComponentProperties k) (hq : 1 < q v) (ϖ : (kv v)ˣ) (hϖ : Unif v ϖ) (l : ℕ) : ∃ R, IsResidueSystem v (ϖ.val ^ l) (q v ^ l) R := by
  have hn : ‖ϖ.val‖ ≤ 1 := by
    rw [norm_unif v hB ϖ hϖ]; exact inv_le_one_of_one_le₀ hq.le
  obtain ⟨R1, h1⟩ := exists_isResidueSystem_uniformizer v hB hq ϖ hϖ
  induction l with
  | zero => exact ⟨{0}, by simpa using isResidueSystem_one_singleton v⟩
  | succ l ih =>
    obtain ⟨R, hR⟩ := ih
    have hl : ‖ϖ.val ^ l‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn
    have := residueRepresentative_mul v hB hR h1 (pow_ne_zero l ϖ.ne_zero) hl hn
    rw [← pow_succ, ← pow_succ] at this
    exact ⟨_, this⟩

end GeneralLinearForms.Proofs₂.HermiteNormalFormCosets
