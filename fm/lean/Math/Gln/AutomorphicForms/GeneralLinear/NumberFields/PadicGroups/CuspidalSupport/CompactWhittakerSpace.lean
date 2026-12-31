import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.MatrixIntegrals

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.SymmetricFunctions (Uni sup dg)
open GeneralLinearForms.GodementJacquet (muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs


variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m₁ m₂ : ℕ} {t : kv v} {L : Place v}

theorem left_right {ψ} {W : GLv v n → ℂ} (h : Left ψ W) (y : GLv v n) : Left ψ fun g => W (g * y) := fun u g hu => by simp only [mul_assoc, h u _ hu]
theorem whittaker_of_translates {ψ} {W W' : GLv v n → ℂ} (h : IsWhittaker ψ W) (h' : W' ∈ translates W) : IsWhittaker ψ W' := by obtain ⟨ν, rfl⟩ := h'; exact h.act ν
theorem translates_trans {W W' : GLv v n → ℂ} (h : W' ∈ translates W) : translates W' ⊆ translates W := by rintro _ ⟨ν, rfl⟩; exact act_mem_translates h ν
theorem whittaker_right {ψ} {W : GLv v n → ℂ} (h : IsWhittaker ψ W) (y : GLv v n) : IsWhittaker ψ fun g => W (g * y) := by
  simpa using whittaker_of_translates h (right_mem_translates (self_mem_translates W) 1 y)
theorem whittaker_continuous {ψ} {W : GLv v n → ℂ} (h : IsWhittaker ψ W) : Continuous W := let ⟨_, a, b⟩ := h.2; (isLocallyConstant_of_smoothOfLevel a b).continuous

variable (L) in
def living (t : kv v) (C : Set (GLv v m)) : Submodule ℂ (GLv v m → ℂ) where
  carrier := {φ | Left L.ψ φ ∧ IsCongruenceRightInvariant v t φ ∧ ∀ g, φ g ≠ 0 → ∃ u, Uni u ∧ u * g ∈ C}
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ _ _ _ => rfl, fun _ h => (h rfl).elim⟩
  add_mem' h h' := ⟨fun u g e => by simp only [Pi.add_apply, h.1 u g e, h'.1 u g e, mul_add], fun k a b g => by simp only [Pi.add_apply, h.2.1 k a b, h'.2.1 k a b],
    fun g e => (Function.support_add _ _ e).elim (h.2.2 g) (h'.2.2 g)⟩
  smul_mem' c _ h := ⟨fun u g e => by simp only [Pi.smul_apply, h.1 u g e, smul_eq_mul, mul_left_comm], fun k a b g => by simp only [Pi.smul_apply, h.2.1 k a b],
    fun g e => h.2.2 g (right_ne_zero_of_mul e)⟩
theorem mem_living {C} {φ : GLv v m → ℂ} : φ ∈ living L t C ↔ Left L.ψ φ ∧ IsCongruenceRightInvariant v t φ ∧ ∀ g, φ g ≠ 0 → ∃ u, Uni u ∧ u * g ∈ C := Iff.rfl
theorem living_mono {t' : kv v} {C C' : Set (GLv v m)} (h : ‖t'‖ ≤ ‖t‖) (h' : C ⊆ C') : living L t C ≤ living L t' C' :=
  fun _ e => ⟨e.1, smoothOfLevel_mono e.2.1 h, fun g a => (e.2.2 g a).imp fun _ b => ⟨b.1, h' b.2⟩⟩
theorem mem_compacts {φ : GLv v m → ℂ} : φ ∈ compacts L m ↔ ∃ t ≠ 0, ∃ C, IsCompact C ∧ φ ∈ living L t C :=
  ⟨fun ⟨⟨a, t, b, c⟩, C, d, e⟩ => ⟨t, b, C, d, a, c, e⟩, fun ⟨t, b, C, d, a, c, e⟩ => ⟨⟨a, t, b, c⟩, C, d, e⟩⟩
theorem living_finite (ht : t ≠ 0) {C : Set (GLv v m)} (hC : IsCompact C) : ∃ T : Finset (GLv v m), ∀ φ ∈ living L t C, (∀ s ∈ T, φ s = 0) → φ = 0 := by
  obtain ⟨T, -, hT⟩ := hC.elim_nhds_subcover (fun s => {g | s⁻¹ * g ∈ PrincipalCongruenceSubgroup₉ v m t}) fun s _ =>
    ((isOpen_Kl ht).preimage (continuous_const_mul _)).mem_nhds (by simp [← mem_congr])
  refine ⟨T, fun φ h h0 => funext fun g => by_contra fun e => ?_⟩
  obtain ⟨u, hu, hg⟩ := h.2.2 g e
  obtain ⟨s, hs, hk⟩ := Set.mem_iUnion₂.1 (hT hg)
  have := smoothOfLevel_iff.1 h.2.1 _ hk s
  rw [mul_inv_cancel_left, h0 s hs, h.1 u g hu] at this
  exact mul_ne_zero (norm_ne_zero_iff.1 (by simp [L.self.norm])) e this

variable (L) in
def compactSpace (m : ℕ) : Submodule ℂ (GLv v m → ℂ) where
  carrier := compacts L m
  zero_mem' := mem_compacts.2 ⟨1, one_ne_zero, ∅, isCompact_empty, zero_mem _⟩
  add_mem' h h' := by
    obtain ⟨t, a, C, b, c⟩ := mem_compacts.1 h
    obtain ⟨t', a', C', b', c'⟩ := mem_compacts.1 h'
    obtain ⟨s, s0, -, s1, s2⟩ := exists_small a a'
    exact mem_compacts.2 ⟨s, s0, _, b.union b', add_mem (living_mono s1 Set.subset_union_left c) (living_mono s2 Set.subset_union_right c')⟩
  smul_mem' z _ h := let ⟨t, a, C, b, c⟩ := mem_compacts.1 h; mem_compacts.2 ⟨t, a, C, b, Submodule.smul_mem _ z c⟩
theorem mem_compactSpace {φ : GLv v m → ℂ} : φ ∈ compactSpace L m ↔ φ ∈ compacts L m := Iff.rfl
section
variable {φ : GLv v m → ℂ} (h : φ ∈ compacts L m)
include h
theorem compacts_right (y : GLv v m) : (fun g => φ (g * y)) ∈ compacts L m := ⟨whittaker_right h.1 y, let ⟨C, a, b⟩ := h.2
  ⟨_, a.image (continuous_mul_const y⁻¹), fun g e => (b _ e).imp fun u c => ⟨c.1, _, c.2, by simp [mul_assoc]⟩⟩⟩
theorem compacts_act (ν : GLv v m →₀ ℂ) : act ν φ ∈ compacts L m := by
  rw [show act ν φ = ∑ y ∈ ν.support, ν y • fun g => φ (g * y) from funext fun g => by simp [act, Finsupp.sum]]
  exact (compactSpace L m).sum_mem fun y _ => Submodule.smul_mem _ _ (compacts_right h y)
theorem compacts_mul {f : GLv v m → ℂ} (hf : ∀ u g, Uni u → f (u * g) = f g) (ht : t ≠ 0) (hf' : IsCongruenceRightInvariant v t f) : (fun g => f g * φ g) ∈ compacts L m := by
  obtain ⟨⟨a, t', b, c⟩, C, d, e⟩ := h
  obtain ⟨s, s0, -, s1, s2⟩ := exists_small ht b
  exact ⟨⟨fun u g hu => by simp only [hf u g hu, a u g hu, mul_left_comm], s, s0, fun k x y g => by simp only [smoothOfLevel_mono hf' s1 k x y, smoothOfLevel_mono c s2 k x y]⟩,
    C, d, fun g h => e g (right_ne_zero_of_mul h)⟩
theorem compacts_degree (f : ℤ → ℂ) : (fun g => f (degree g) * φ g) ∈ compacts L m :=
  compacts_mul h (fun u g hu => by rw [degree_mul, degree_uni hu, zero_add]) one_ne_zero fun k a _ g => by simp only [degree_mul, degree_eq_zero_of_mem_maximalCompact a, add_zero]
theorem compacts_absDet (x : ℝ) : (fun g => absDet g x * φ g) ∈ compacts L m := by simpa only [absDet_eq] using compacts_degree h fun d => ((q v ^ (-(d * x)) : ℝ) : ℂ)
theorem compacts_finite : (degree '' {g | φ g ≠ 0}).Finite := by
  obtain ⟨C, a, b⟩ := h.2
  have c : IsLocallyConstant fun g : GLv v m => (degree g : ℂ) := isLocallyConstant_of_smoothOfLevel one_ne_zero fun k a _ g => by simp only [degree_mul, degree_eq_zero_of_mem_maximalCompact a, add_zero]
  refine (a.image (IsLocallyConstant.desc degree _ c Int.cast_injective).continuous).finite_of_discrete.subset ?_
  rintro _ ⟨g, e, rfl⟩
  obtain ⟨u, hu, hg⟩ := b g e
  exact ⟨_, hg, by rw [degree_mul, degree_uni hu, zero_add]⟩
end

theorem mem_span_products {X Y : Type} (T : Finset X) (S : Submodule ℂ (X → ℂ)) (S' : Submodule ℂ (Y → ℂ)) (hT : ∀ φ ∈ S, (∀ s ∈ T, φ s = 0) → φ = 0) (F : X → Y → ℂ)
    (h : ∀ b, (F · b) ∈ S) (h' : ∀ a, F a ∈ S') : F ∈ Submodule.span ℂ (Set.image2 (fun φ φ' a b => φ a * φ' b) (S : Set (X → ℂ)) (S' : Set (Y → ℂ))) := by
  induction T using Finset.induction_on generalizing S F with
  | empty => rw [show F = 0 from funext₂ fun a b => congrFun (hT _ (h b) (by simp)) a]; exact zero_mem _
  | insert s T _ ih =>
    obtain ⟨φ, hφ, e⟩ : ∃ φ ∈ S, ∀ b, φ s * F s b = F s b := by
      by_cases z : ∃ b, F s b ≠ 0
      · obtain ⟨b, z⟩ := z; exact ⟨_, S.smul_mem (F s b)⁻¹ (h b), by simp [z]⟩
      · exact ⟨0, zero_mem _, by simpa [eq_comm] using z⟩
    rw [← sub_add_cancel F fun a b => φ a * F s b]
    refine add_mem (Submodule.span_mono (Set.image2_subset_right inf_le_left) (ih (S ⊓ LinearMap.ker (LinearMap.proj s)) (fun φ a b => hT φ a.1 (by simpa using ⟨a.2, b⟩)) _
      (fun b => ⟨?_, by simp [e]⟩) fun a => sub_mem (h' a) (S'.smul_mem (φ a) (h' s)))) (Submodule.subset_span ⟨φ, hφ, _, h' s, rfl⟩)
    simp only [Pi.sub_apply, mul_comm (φ _)]; exact sub_mem (h b) (S.smul_mem (F s b) hφ)
section
variable {F : GLv v m₁ → GLv v m₂ → ℂ}
theorem mem_tensors : F ∈ tensors L m₁ m₂ ↔ ∃ t ≠ 0, ∃ C₁ C₂, IsCompact C₁ ∧ IsCompact C₂ ∧ (∀ b, (F · b) ∈ living L t C₁) ∧ ∀ a, F a ∈ living L t C₂ := by
  refine ⟨fun h => ?_, fun ⟨t, ht, C₁, C₂, h₁, h₂, h, h'⟩ => ?_⟩
  · induction h using Submodule.span_induction with
    | mem F h =>
      obtain ⟨φ, h, φ', h', rfl⟩ := h
      obtain ⟨t, a, C, b, c⟩ := mem_compacts.1 h
      obtain ⟨t', a', C', b', c'⟩ := mem_compacts.1 h'
      obtain ⟨s, s0, -, s1, s2⟩ := exists_small a a'
      exact ⟨s, s0, C, C', b, b', fun y => by simp only [mul_comm (φ _)]; exact Submodule.smul_mem _ (φ' y) (living_mono s1 le_rfl c), fun y => Submodule.smul_mem _ (φ y) (living_mono s2 le_rfl c')⟩
    | zero => exact ⟨1, one_ne_zero, ∅, ∅, isCompact_empty, isCompact_empty, fun _ => zero_mem _, fun _ => zero_mem _⟩
    | add F F' _ _ h h' =>
      obtain ⟨t, a, C, D, b, c, d, e⟩ := h
      obtain ⟨t', a', C', D', b', c', d', e'⟩ := h'
      obtain ⟨s, s0, -, s1, s2⟩ := exists_small a a'
      exact ⟨s, s0, _, _, b.union b', c.union c', fun y => add_mem (living_mono s1 Set.subset_union_left (d y)) (living_mono s2 Set.subset_union_right (d' y)),
        fun y => add_mem (living_mono s1 Set.subset_union_left (e y)) (living_mono s2 Set.subset_union_right (e' y))⟩
    | smul z F _ h => exact let ⟨t, a, C, D, b, c, d, e⟩ := h; ⟨t, a, C, D, b, c, fun y => Submodule.smul_mem _ z (d y), fun y => Submodule.smul_mem _ z (e y)⟩
  · obtain ⟨T, hT⟩ := living_finite (L := L) ht h₁
    exact Submodule.span_mono (Set.image2_subset (fun _ e => mem_compacts.2 ⟨t, ht, C₁, h₁, e⟩) fun _ e => mem_compacts.2 ⟨t, ht, C₂, h₂, e⟩) (mem_span_products T _ _ hT F h h')
theorem tensors_left (h : F ∈ tensors L m₁ m₂) (b) : (F · b) ∈ compacts L m₁ := let ⟨t, a, C, _, c, _, d, _⟩ := mem_tensors.1 h; mem_compacts.2 ⟨t, a, C, c, d b⟩
theorem tensors_right (h : F ∈ tensors L m₁ m₂) (a) : F a ∈ compacts L m₂ := let ⟨t, e, _, C, _, c, _, d⟩ := mem_tensors.1 h; mem_compacts.2 ⟨t, e, C, c, d a⟩
theorem tensors_span (h : F ∈ tensors L m₁ m₂) {S₁ S₂ : Submodule ℂ _} (h₁ : ∀ b, (F · b) ∈ S₁) (h₂ : ∀ a, F a ∈ S₂) :
    F ∈ Submodule.span ℂ (Set.image2 (fun φ φ' a b => φ a * φ' b) (S₁ : Set (GLv v m₁ → ℂ)) (S₂ : Set (GLv v m₂ → ℂ))) := by
  obtain ⟨t, ht, C, -, hC, -, d, -⟩ := mem_tensors.1 h
  obtain ⟨T, hT⟩ := living_finite (L := L) ht hC
  exact Submodule.span_mono (Set.image2_subset_right inf_le_left) (mem_span_products T (S₁ ⊓ living L t C) S₂ (fun φ e => hT φ e.2) F (fun b => ⟨h₁ b, d b⟩) h₂)
theorem tensors_degree (h : F ∈ tensors L m₁ m₂) (f : ℤ → ℤ → ℂ) : (fun a b => f (degree a) (degree b) * F a b) ∈ tensors L m₁ m₂ := by
  have e {m t C} {φ : GLv v m → ℂ} (h : φ ∈ living L t C) (f : ℤ → ℂ) : (fun g => f (degree g) * φ g) ∈ living L t C :=
    ⟨fun u g hu => by simp only [degree_mul, degree_uni hu, zero_add, h.1 u g hu, mul_left_comm], fun k a b g => by simp only [degree_mul, degree_eq_zero_of_mem_maximalCompact a, add_zero, h.2.1 k a b],
      fun g a => h.2.2 g (right_ne_zero_of_mul a)⟩
  exact let ⟨t, a, C, D, b, c, d, d'⟩ := mem_tensors.1 h; mem_tensors.2 ⟨t, a, C, D, b, c, fun y => e (d y) (f · (degree y)), fun y => e (d' y) _⟩
theorem tensors_absDet (h : F ∈ tensors L m₁ m₂) (x y : ℝ) : (fun a b => absDet a x * absDet b y * F a b) ∈ tensors L m₁ m₂ := by
  simpa only [absDet_eq] using tensors_degree h fun d e => ((q v ^ (-(d * x)) : ℝ) : ℂ) * ((q v ^ (-(e * y)) : ℝ) : ℂ)
theorem HasShells.absDet (h : HasShells L F) (x y : ℝ) : HasShells L fun a b => absDet a x * absDet b y * F a b := fun i j => by simpa using tensors_absDet (h i j) x y
end

end GeneralLinearForms.Deligne
