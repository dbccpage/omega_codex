import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.DegreeOfRationalElements
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {T : Finset (P ka K)}

theorem sc_mulVec (a : Kˣ) (v : Fin k → K) : (sc k a).val *ᵥ v = (a : K) • v := by
  ext i; simp [sc, Matrix.mulVec_diagonal]

theorem smul_mem_columnLattice_sc_mul_iff {V : P ka K} {g : GL (Fin k) K} {a : Kˣ} {v} : (a : K) • v ∈ ColumnLattice V (sc k a * g) ↔ v ∈ ColumnLattice V g := by
  rw [← sc_mulVec, mulVec_mem_columnLattice_mul_iff]

theorem smul_mem_columnLattice_sc_mul_of_valuation_le {V : P ka K} {g : GL (Fin k) K} {a : Kˣ} {v} {y : K} (h : V.1.valuation y ≤ V.1.valuation (a : K)) (hv : v ∈ ColumnLattice V g) :
    y • v ∈ ColumnLattice V (sc k a * g) := by
  obtain ⟨c, rfl⟩ := (V.1.valuation_le_iff _ _).1 h
  rw [mul_smul]; exact Submodule.smul_mem _ c (smul_mem_columnLattice_sc_mul_iff.2 hv)

theorem columnLattice_scalar_mul_le {V : P ka K} {g : GL (Fin k) K} {a : Kˣ} (h : (a : K) ∈ V.1) : ColumnLattice V (sc k a * g) ≤ ColumnLattice V g := fun v hv => by
  rw [← smul_inv_smul₀ a.ne_zero v] at hv ⊢
  exact Submodule.smul_mem _ (⟨a, h⟩ : V.1) (smul_mem_columnLattice_sc_mul_iff.1 hv)

theorem columnLattice_le_sc_mul_of_valuation_eq_one {V : P ka K} {g : GL (Fin k) K} {a : Kˣ} (h : V.1.valuation (a : K) = 1) : ColumnLattice V g ≤ ColumnLattice V (sc k a * g) := fun v hv => by
  simpa using smul_mem_columnLattice_sc_mul_of_valuation_le (y := 1) (a := a) (by simp [h]) hv

theorem inv_mul_mem_kx_of_columnLattice_eq {V : P ka K} {g h : GL (Fin k) K} (e : ColumnLattice V g = ColumnLattice V h) : g⁻¹ * h ∈ Kx k V :=
  mem_kx_iff_isIntegralAtPlace.2 ⟨columnLattice_le_iff_isIntegralAtPlace.1 e.ge, by simpa using columnLattice_le_iff_isIntegralAtPlace.1 e.le⟩

structure PlacesAboveFinite (X : Ce ka K) (T : Finset (P ka K)) : Prop where
  F : B.IsFunField X.kb X.L
  fin : Finite X.kb
  ex : ∃ V, liesOverSet X T V
  ft : {V | liesOverSet X T V}.Finite

theorem placesAboveFinite_of_nonempty (h : E0) (hX : X.IsValidConstantExtension) (hT : T.Nonempty) : PlacesAboveFinite X T := by
  obtain ⟨-, h1, -, -, -, -, h2⟩ := h ka K X ℚ 1 hX le_rfl
  have h3 : ∀ x, {V | liesOverPlace₄ X x V}.ncard ≠ 0 := fun x => by rw [(h2 x).1]; exact (Nat.gcd_pos_of_pos_left _ h1).ne'
  obtain ⟨x, hx⟩ := hT
  obtain ⟨V, hV⟩ := Set.nonempty_of_ncard_ne_zero (h3 x)
  exact ⟨hX.2.2.1, hX.1, ⟨V, x, hx, hV⟩, (T.finite_toSet.biUnion fun x _ => Set.finite_of_ncard_ne_zero (h3 x)).subset
    fun V ⟨x, hx, hV⟩ => Set.mem_biUnion hx hV⟩

theorem mem_ar_iff_not_oT {a : X.L} : a ∈ RegularFunctionsOff X T ↔ ∀ V, ¬ liesOverSet X T V → a ∈ V.1 := by
  simp only [mem_ar_iff_not_ov, liesOverSet, not_exists, not_and]

def FamilyModule (T : Finset (P ka K)) (g : ExtendedMatrixFamily X k) : AffineRingSubmodule X T k where
  carrier := {v | ∀ V, ¬ liesOverSet X T V → v ∈ ColumnLattice V (g V)}
  add_mem' := fun h h' V hV => add_mem (h V hV) (h' V hV)
  zero_mem' := fun _ _ => zero_mem _
  smul_mem' := fun a _ h V hV => Submodule.smul_mem _ (⟨a.1, mem_ar_iff_not_oT.1 a.2 V hV⟩ : V.1) (h V hV)

theorem mo_iff_ad_and_eq_familyModule {s g} {M : AffineRingSubmodule X T k} : IsModuleOfFamily X T s g M ↔ IsAdelicFamily g ∧ (∀ V, liesOverSet X T V → g V = io X (sc k s)) ∧ M = FamilyModule T g :=
  and_congr_right fun _ => and_congr_right fun _ => by rw [Submodule.ext_iff]; rfl

variable (H : PlacesAboveFinite X T) {g g' : ExtendedMatrixFamily X k}
include H

theorem exists_approx_columnLattice_pair (hg : IsAdelicFamily g) (hg' : IsAdelicFamily g') {V} (hV : ¬ liesOverSet X T V) (r : Fin k → X.L) : ∃ v, r - v ∈ ColumnLattice V (g V) ∧ r - v ∈ ColumnLattice V (g' V) ∧
    ∀ W, ¬ liesOverSet X T W → W ≠ V → v ∈ ColumnLattice W (g W) := by
  have := H.fin
  obtain ⟨V₀, h0⟩ := H.ex
  obtain ⟨v, hv⟩ := strong_approximation_columnLattice H.F V₀ (g := fun b => cond b g g') (fun b => by cases b <;> assumption) V r
  refine ⟨v, ?_, ?_, fun W hW e => ?_⟩
  · simpa using hv true V (by rintro rfl; exact hV h0)
  · simpa using hv false V (by rintro rfl; exact hV h0)
  · simpa [e] using hv true W (by rintro rfl; exact hW h0)

theorem familyModule_le_iff (hg : IsAdelicFamily g) (hg' : IsAdelicFamily g') : FamilyModule T g' ≤ FamilyModule T g ↔ ∀ V, ¬ liesOverSet X T V → ColumnLattice V (g' V) ≤ ColumnLattice V (g V) := by
  refine ⟨fun h V hV r hr => ?_, fun h v hv V hV => h V hV (hv V hV)⟩
  obtain ⟨v, h1, h2, h3⟩ := exists_approx_columnLattice_pair H hg' hg hV r
  have : v ∈ FamilyModule T g' := fun W hW => by
    by_cases e : W = V
    · subst e; simpa using sub_mem hr h1
    · exact h3 W hW e
  simpa using add_mem h2 (h this V hV)

theorem familyModule_eq_iff (hg : IsAdelicFamily g) (hg' : IsAdelicFamily g') : FamilyModule T g = FamilyModule T g' ↔ ∀ V, ¬ liesOverSet X T V → (g V)⁻¹ * g' V ∈ Kx k V := by
  rw [le_antisymm_iff, familyModule_le_iff H hg hg', familyModule_le_iff H hg' hg]
  exact ⟨fun h V hV => inv_mul_mem_kx_of_columnLattice_eq (le_antisymm (h.1 V hV) (h.2 V hV)), fun h => ⟨fun V hV => (columnLattice_eq_of_inv_mul_mem (h V hV)).le, fun V hV => (columnLattice_eq_of_inv_mul_mem (h V hV)).ge⟩⟩

theorem index_familyModule_eq_relIndex (hg' : IsAdelicFamily g') {V} (hV : ¬ liesOverSet X T V) (h : ColumnLattice V (g' V) ≤ ColumnLattice V (g V)) (e : ∀ W ≠ V, g' W = g W) :
    ix X T (FamilyModule T g') (FamilyModule T g) = (ColumnLattice V (g' V)).toAddSubgroup.relIndex (ColumnLattice V (g V)).toAddSubgroup := by
  have h1 : (FamilyModule T g').toAddSubgroup = (ColumnLattice V (g' V)).toAddSubgroup ⊓ (FamilyModule T g).toAddSubgroup := by
    ext v
    refine ⟨fun hv => ⟨hv V hV, fun W hW => ?_⟩, fun hv W hW => ?_⟩ <;> by_cases c : W = V
    · subst c; exact h (hv W hW)
    · exact e W c ▸ hv W hW
    · subst c; exact hv.1
    · exact (e W c).symm ▸ hv.2 W hW
  have h2 : (ColumnLattice V (g V)).toAddSubgroup = (ColumnLattice V (g' V)).toAddSubgroup ⊔ (FamilyModule T g).toAddSubgroup := by
    refine le_antisymm (fun r hr => ?_) (sup_le h fun v hv => hv V hV)
    obtain ⟨v, h1, -, h3⟩ := exists_approx_columnLattice_pair H hg' hg' hV r
    refine AddSubgroup.mem_sup.2 ⟨_, h1, v, fun W hW => ?_, sub_add_cancel _ _⟩
    by_cases c : W = V
    · subst c; simpa using (ColumnLattice W (g W)).sub_mem hr (h h1)
    · exact e W c ▸ h3 W hW c
  rw [ix, h1, h2, AddSubgroup.inf_relIndex_right, AddSubgroup.relIndex_sup_left]

theorem index_familyModule_eq_card_pow_sum (hg' : IsAdelicFamily g') (S : Finset (P X.kb X.L)) (D : P X.kb X.L → ℤ) : ∀ g : ExtendedMatrixFamily X k, IsAdelicFamily g → (∀ V ∈ S, ¬ liesOverSet X T V) →
    (∀ V, ¬ liesOverSet X T V → IsIntegralMatrixAtPlace V ((g V)⁻¹ * g' V) ∧ ∀ t, B.IsUnif V t → V.1.valuation ((g V)⁻¹ * g' V).val.det = V.1.valuation t ^ (if V ∈ S then D V else 0)) →
    ix X T (FamilyModule T g') (FamilyModule T g) = Nat.card X.kb ^ ∑ V ∈ S, (D V).toNat * V.deg := by
  have := H.fin
  induction S using Finset.induction_on with
  | empty =>
    intro g hg _ h
    rw [(familyModule_eq_iff H hg hg').2 fun V hV => ?_]
    · simp [ix]
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F V
    exact mem_kx_of_isIntegralAtPlace_of_det (h V hV).1 (by simpa using (h V hV).2 t ht)
  | insert V S hS ih =>
    intro g hg hT h
    have hV := hT V (Finset.mem_insert_self _ _)
    let u : ExtendedMatrixFamily X k := Function.update g V (g' V)
    have hu : IsAdelicFamily u := (Set.Finite.insert V hg).subset fun W hW => by
      by_cases c : W = V
      · exact Or.inl c
      · exact Or.inr (by simpa [u, c] using hW)
    have h1 : ∀ W, ¬ liesOverSet X T W → IsIntegralMatrixAtPlace W ((u W)⁻¹ * g' W) ∧ ∀ t, B.IsUnif W t →
        W.1.valuation ((u W)⁻¹ * g' W).val.det = W.1.valuation t ^ (if W ∈ S then D W else 0) := fun W hW => by
      by_cases c : W = V
      · subst c
        simp only [u, Function.update_self, inv_mul_cancel, if_neg hS]
        exact ⟨(mem_kx_iff_isIntegralAtPlace.1 (one_mem _)).1, by simp⟩
      · simpa only [u, Function.update_of_ne c, Finset.mem_insert, c, false_or] using h W hW
    have h2 : ColumnLattice V (u V) ≤ ColumnLattice V (g V) := by
      simp only [u, Function.update_self]; exact columnLattice_le_iff_isIntegralAtPlace.2 (h V hV).1
    have h3 := index_familyModule_eq_relIndex H hu hV h2 fun W c => Function.update_of_ne c _ _
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F V
    rw [show u V = g' V from Function.update_self _ _ _, columnLattice_relIndex H.F ht (h V hV).1 _ ((h V hV).2 t ht), if_pos (Finset.mem_insert_self _ _)] at h3
    rw [Finset.sum_insert hS, pow_add, ← ih u hu (fun W hW => hT W (Finset.mem_insert_of_mem hW)) h1, ← h3, mul_comm]
    refine (AddSubgroup.relIndex_mul_relIndex (FamilyModule T g').toAddSubgroup (FamilyModule T u).toAddSubgroup (FamilyModule T g).toAddSubgroup (fun v hv W hW => columnLattice_le_iff_isIntegralAtPlace.2 (h1 W hW).1 (hv W hW)) fun v hv W hW => ?_).symm
    by_cases c : W = V
    · subst c; exact h2 (hv W hW)
    · simpa [u, c] using hv W hW

theorem ix_familyModule_eq_card_pow_deg (hg : IsAdelicFamily g) (hg' : IsAdelicFamily g') (e : ∀ V, liesOverSet X T V → g V = g' V) (h : FamilyModule T g' ≤ FamilyModule T g) {d} (hd : IsDeg (g⁻¹ * g') d) :
    0 ≤ d ∧ ix X T (FamilyModule T g') (FamilyModule T g) = Nat.card X.kb ^ d.toNat := by
  obtain ⟨D, rfl, hD⟩ := hd
  have h1 := fun V hV => columnLattice_le_iff_isIntegralAtPlace.1 ((familyModule_le_iff H hg hg').1 h V hV)
  have h2 : ∀ V, liesOverSet X T V → D V = 0 := fun V hV => by
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F V
    rw [← PrincipalDivisorDegreeZero₃.valuation_unif_zpow_eq_zpow_iff ht, ← hD V t ht]; simp [e V hV]
  have h3 : ∀ V, 0 ≤ D V := fun V => by
    by_cases hV : liesOverSet X T V
    · exact (h2 V hV).ge
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ H.F V
    exact det_order_nonneg_of_isIntegralAtPlace (h1 V hV) ht (hD V t ht)
  have h4 : D.deg = (∑ V ∈ D.support, (D V).toNat * V.deg : ℕ) := by
    simp [B.HDiv.deg, Finsupp.sum, h3]
  rw [h4, Int.toNat_natCast]
  refine ⟨Nat.cast_nonneg _, index_familyModule_eq_card_pow_sum H hg' _ D g hg (fun V hV c => Finsupp.mem_support_iff.1 hV (h2 V c)) fun V hV => ⟨h1 V hV, fun t ht => ?_⟩⟩
  rw [show (if V ∈ D.support then D V else 0) = D V by simp; tauto]
  exact hD V t ht
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
